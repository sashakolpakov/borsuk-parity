"""Check the Lean library, its axiom dependencies and the computational certificates."""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def run(*args, capture=False):
    result = subprocess.run(
        args, cwd=root, text=True, stdout=subprocess.PIPE if capture else None
    )
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def check_modules(stage, names, expected):
    actual = set(names)
    if actual != expected or len(names) != len(actual):
        raise SystemExit(
            f"{stage} coverage mismatch. Missing {sorted(expected - actual)}, "
            f"unexpected {sorted(actual - expected)} or duplicate report."
        )


def audit_lean(replay):
    # Replay workers each load a separate imported environment. Limit both
    # the compiler and leanchecker unless the caller chose a thread count.
    os.environ.setdefault("LEAN_NUM_THREADS", "1")
    run("lake", "build", "BorsukParity")
    # Lean enforces the axiom allowlist. Check coverage against the source tree
    # independently, so a forgotten import cannot silently skip a proof file.
    report = run("lake", "env", "lean", "AxiomAudit.lean", capture=True)
    expected = {"BorsukParity"} | {
        ".".join(path.relative_to(root).with_suffix("").parts)
        for path in (root / "BorsukParity").rglob("*.lean")
    }
    rows = re.findall(r"^Audited (\S+) \((\d+) declarations\)$", report, re.MULTILINE)
    check_modules("Axiom audit", [name for name, _ in rows], expected)
    print(f"Checked {sum(int(n) for _, n in rows)} declarations in {len(rows)} modules.",
          flush=True)
    if replay:
        print("Replaying local modules through the kernel.", flush=True)
        report = run("lake", "env", "leanchecker", "--verbose", "BorsukParity", capture=True)
        names = re.findall(r"^replaying (\S+)$", report, re.MULTILINE)
        check_modules("Kernel replay", names, expected)
        print(f"Replayed {len(names)} modules.", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-only", action="store_true", help="skip the Python certificates")
    parser.add_argument("--replay", action="store_true",
                        help="also replay each local module through the Lean kernel")
    args = parser.parse_args()
    audit_lean(args.replay)
    if args.lean_only:
        return
    run(sys.executable, "tools/counts.py")
    run(sys.executable, "tools/verify.py")
    run(sys.executable, "-B", "tools/tetrahedra.py")
    run(sys.executable, "-B", "tools/d4/verify.py")


if __name__ == "__main__":
    main()
