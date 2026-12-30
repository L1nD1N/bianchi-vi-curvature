"""Verify the frozen sources. Run after lake build in Proof.
With --external, also export and check the same named roots with nanoda.
Uses only the pinned Lean installation and Python's standard library.
"""
from pathlib import Path
import sys, os, re, json, hashlib, subprocess, time, tempfile, argparse
base=Path(__file__).resolve().parents[1]
proof=base/'Proof'
log=base/'evidence'
log.mkdir(exist_ok=True)
roots=(base/'audit/roots.txt').read_text(encoding='utf8').split()
if not roots or len(roots)!=len(set(roots)): raise ValueError('bad roots')
toolbin=Path(subprocess.check_output(['elan','which','lean'],cwd=proof,text=True).strip()).parent
def exe(name):return str(toolbin/(name+('.exe' if os.name=='nt' else '')))
def digest(f):
    with open(f,'rb') as h:
        d=hashlib.sha256()
        for b in iter(lambda:h.read(1<<20),b''):d.update(b)
        return d.hexdigest()
manifest=json.loads((proof/'lake-manifest.json').read_bytes())
paths=[proof/'.lake/build/lib/lean']
for pkg in manifest['packages']:
    dep=proof/'.lake/packages'/pkg['name']
    rev=subprocess.check_output(['git','-C',str(dep),'rev-parse','HEAD'],text=True).strip()
    if rev!=pkg['rev']:raise RuntimeError('wrong revision '+pkg['name'])
    paths.append(dep/'.lake/build/lib/lean')
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(p.resolve()) for p in paths),
         LEAN_NUM_THREADS='1', LEAN_ABORT_ON_PANIC='1')
src=[*sorted(proof.glob('*.lean')), *sorted(proof.glob('Bianchi*/*.lean'))]
sources=[*src,proof/'lean-toolchain',proof/'lakefile.toml',proof/'lake-manifest.json',
         *sorted((base/'audit').glob('*.*'))]
def snapshot():
    return {q.relative_to(base).as_posix():digest(q) for q in sources}
def validate():
    for path in src:
        body=path.read_text(encoding='utf8')
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|partial)\b',body):
            raise RuntimeError('unexpected keyword in '+path.name)
        if not (paths[0]/path.relative_to(proof).with_suffix('.olean')).is_file():
            raise RuntimeError('build missing: '+path.name)
def run(name,cmd):
    print(name,flush=True)
    s=time.monotonic()
    with (log/(name+'.log')).open('wb') as out:
        r=subprocess.run(cmd,cwd=proof,env=env,stdout=out,stderr=subprocess.STDOUT)
    stats[name]=dict(exit=r.returncode,seconds=round(time.monotonic()-s,3),sha256=digest(log/(name+'.log')))
    if r.returncode:raise RuntimeError('see '+name+'.log: '+str(r.returncode))
    return (log/(name+'.log')).read_text(encoding='utf8')
def check():
    run('version',[exe('lean'),'--version'])
    out=run('axioms',[exe('lean'),'-s65536','../audit/Axioms.lean'])
    lines=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",out)
    if {n for n,_ in lines}!=set(roots): raise RuntimeError('incomplete axiom coverage')
    for n,uses in lines:
        if set(re.split(r',\s*',uses))-{'propext','Classical.choice','Quot.sound'}:
            raise RuntimeError('invalid axiom: '+n)
    out=run('replay',[exe('lean'),'-j1','-s65536','--run','../audit/Replay.lean',
                      '../audit/roots.txt','../evidence/direct-uses.tsv'])
    if 'PASS: empty kernel accepted and matched' not in out:
        raise RuntimeError('replay missing')
    graph=log/'direct-uses.tsv'
    graph.write_text(''.join(sorted(graph.read_text(encoding='utf8').splitlines(True))),
                     encoding='utf8',newline='\n')
    print(out,flush=True)
def external():
    # Include the primitive declarations expected by the Lean 4.36 checkers.
    extra='''Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
    Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat
    List eagerReduce Nat String String.mk Char optParam autoParam semiOutParam outParam
    Quot Quot.mk Quot.ind Quot.lift propext Classical.choice Quot.sound'''.split()
    with tempfile.TemporaryDirectory(prefix='past-export-') as folder:
        nd=Path(folder)/'closure.ndjson'
        cfg=Path(folder)/'check.json'
        with nd.open('wb') as out:
            subprocess.run([exe('leanexport'),'BianchiPast','--',*roots,*extra],
                           cwd=proof,env=env,stdout=out,check=True)
        stats['export']=dict(bytes=nd.stat().st_size,sha256=digest(nd))
        print(stats['export'],flush=True)
        cfg.write_text(json.dumps(dict(use_stdin=False,export_file_path=str(nd),num_threads=1,
            permitted_axioms=['propext','Classical.choice','Quot.sound'],
            unpermitted_axiom_hard_error=True,nat_extension=True,string_extension=True)),
            encoding='utf8')
        run('nanoda',[exe('nanoda_bin'),str(cfg)])
if __name__=='__main__':
    args=argparse.ArgumentParser()
    args.add_argument('--external',action='store_true')
    args.add_argument('--external-only',action='store_true')
    a=args.parse_args()
    validate()
    initial=snapshot()
    stats={'sources':initial,'roots':roots,'dependency_pins_verified':True}
    if not a.external_only:check()
    if a.external or a.external_only:external()
    if snapshot()!=initial:raise RuntimeError('files changed during audit')
    (log/('external.json' if a.external_only else 'verification.json')).write_text(
        json.dumps(stats,indent=2)+'\n',encoding='utf8',newline='\n')
    print('verification passed',flush=True)
