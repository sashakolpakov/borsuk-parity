"""Build the main Lean library, check its axiom report and check all three tables."""
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
theorems = {"cover_parity", "borsuk_parity", "borsuk_nine", "borsuk_ten", "borsuk_eleven",
            "middle_gap", "middle_unique"}
allowed = {"propext", "Classical.choice", "Quot.sound"}


def run(*args, capture=False):
    return subprocess.run(
        args, cwd=root, check=True, text=True, stdout=subprocess.PIPE if capture else None
    ).stdout


def main():
    run("lake", "build", "BorsukParity")
    report = run("lake", "env", "lean", "AxiomAudit.lean", capture=True)
    print(report, end="")
    matches = re.findall(
        r"'BorsukParity\.([A-Za-z_]+)' depends on axioms:\s*\[([^\]]*)\]", report
    )
    if set(name for name, _ in matches) != theorems or len(matches) != len(theorems):
        raise SystemExit("Could not identify all seven axiom reports.")
    for name, deps in matches:
        if not {d.strip() for d in deps.split(",")} <= allowed:
            raise SystemExit(f"Unexpected axiom in {name}")
    run(sys.executable, "tools/counts.py")
    run(sys.executable, "tools/verify.py")
    run(sys.executable, "-B", "tools/tetrahedra.py")
    run(sys.executable, "-B", "tools/d4/verify.py")


if __name__ == "__main__":
    main()
