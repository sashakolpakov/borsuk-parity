"""Check the Lean library, its axiom dependencies and the computational certificates."""
import argparse
import os
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]


def run(*args, capture=False, env=None):
    result = subprocess.run(
        args, cwd=root, text=True, env=env, stdout=subprocess.PIPE if capture else None
    )
    if capture:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def audit_lean(replay):
    run("lake", "build", "BorsukParity")
    # Lean enforces the axiom allowlist. Check coverage against the source tree
    # independently, so a forgotten import cannot silently skip a proof file.
    report = run("lake", "env", "lean", "AxiomAudit.lean", capture=True)
    expected = {"BorsukParity"} | {
        ".".join(path.relative_to(root).with_suffix("").parts)
        for path in (root / "BorsukParity").rglob("*.lean")
    }
    rows = re.findall(r"^Audited (\S+) \((\d+) declarations\)$", report, re.MULTILINE)
    checked = {name for name, _ in rows}
    if checked != expected or len(rows) != len(checked):
        raise SystemExit(
            f"Lean module coverage mismatch. Missing {sorted(expected - checked)}, "
            f"unexpected {sorted(checked - expected)} or duplicate report."
        )
    print(f"Checked {sum(int(n) for _, n in rows)} declarations in {len(rows)} modules.",
          flush=True)
    if replay:
        # Each replay worker loads a separate imported environment.
        env = os.environ.copy()
        env.setdefault("LEAN_NUM_THREADS", "2")
        run("lake", "env", "leanchecker", "--verbose", "BorsukParity", env=env)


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
