"""Check consistency of the saved verification records without running Lean.

Use verify.py for a new kernel audit. This cross-check uses only Python's
standard library and can also be run in the extracted repository snapshot.
"""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parents[1]
ev = root / "evidence"


def require(condition, reason):
    if not condition:
        raise SystemExit(reason)


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def read(name):
    return (ev / name).read_text(encoding="utf-8-sig")


def check():
    kernel = json.loads(read("verification.json"))
    independent = json.loads(read("external.json"))
    roots = (root / "audit/roots.txt").read_text(encoding="utf8").split()
    require(kernel["roots"] == independent["roots"] == roots, "root mismatch")
    require(len(roots) == len(set(roots)), "duplicate root")
    require(kernel["dependency_pins_verified"] and independent["dependency_pins_verified"],
            "dependency check missing")
    require(kernel["sources"] == independent["sources"], "different source snapshots")
    for path, sha in kernel["sources"].items():
        require(digest(root / path) == sha, "source changed: " + path)
    proof = root / "Proof"
    actual = [*proof.glob("*.lean"), *proof.glob("Bianchi*/*.lean")]
    expected = {p for p in kernel["sources"] if p.startswith("Proof/") and p.endswith(".lean")}
    require({p.relative_to(root).as_posix() for p in actual} == expected, "source list mismatch")
    for report, runs in [(kernel, ["version", "axioms", "replay"]), (independent, ["nanoda"])]:
        for name in runs:
            r = report[name]
            require(r["exit"] == 0 and digest(ev / (name + ".log")) == r["sha256"],
                    "checker failure or log mismatch: " + name)
    require(independent["export"]["bytes"] > 0, "missing external export")
    ax = dict(re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", read("axioms.log")))
    require(set(ax) == set(roots), "missing axiom reports")
    for name in roots:
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        require(set(re.split(r",\s*", ax[name])) <= allowed, "unexpected axiom in " + name)
    replay = read("replay.log")
    match = re.search(r"roots (\d+), transitive closure (\d+)", replay)
    require(match and int(match.group(1)) == len(roots), "replay roots")
    require("PASS: empty kernel accepted and matched " + match.group(2) + " declarations"
            in replay, "no complete replay")
    require("No curvature certificate or classification theorem." in replay,
            "missing endpoint separation")
    c = json.loads(read("control.json"))
    require(c["standard"]["exit"] == 0 and c["without_choice"]["exit"] != 0
            and c["without_choice"]["choice_in_output"], "negative control mismatch")
    table = [line.split("\t", 2) for line in read("roots.tsv").splitlines()[1:]]
    require([fields[0] for fields in table] == roots, "table order or coverage mismatch")
    require(all(ax[name] == items for name, items, _ in table), "table axioms mismatch")
    print("PASS:", len(actual), "modules,", len(roots), "roots,", match.group(2),
          "declarations. Both checker records match the same files.")


if __name__ == "__main__":
    check()
