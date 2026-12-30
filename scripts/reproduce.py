"""Recompute the symbolic identities and reproduce the generated Lean files.
Original proof sources are never rewritten. Use python without -O.
"""
import platform
import subprocess
import sys
import tempfile
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run without -O to retain all assertions")
import sympy
import gen_data


def main():
    print("Python", platform.python_version(), "SymPy", sympy.__version__, flush=True)
    for job in ("certificate.py", "frame4.py"):
        subprocess.run([sys.executable, "-X", "utf8", str(Path(__file__).with_name(job))],
                       check=True)
    source = gen_data.out
    with tempfile.TemporaryDirectory(prefix="bz-regenerate-") as target:
        gen_data.out = Path(target)
        try:
            gen_data.emit(gen_data.gen())
        finally:
            gen_data.out = source
        paths = sorted(Path(target).glob("*.lean"))
        expected = {"Data.lean", "Specialization.lean"} | {f"Images{i}.lean" for i in range(10)}
        if {p.name for p in paths} != expected:
            raise RuntimeError("unexpected set of certificate files")
        for p in paths:
            if p.read_bytes() != (source / p.name).read_bytes():
                raise RuntimeError("generation mismatch in " + p.name)
        print(f"PASS: {len(paths)} Lean certificate files reproduced byte-for-byte.")


if __name__ == "__main__":
    main()
