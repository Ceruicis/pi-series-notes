#!/usr/bin/env python3
"""Run the exact certificates and the independent decimal checks."""

from pathlib import Path
from subprocess import run
import sys

from build import CASES


def main():
    if not __debug__:
        raise SystemExit("Please run Python without -O or -OO. The algebra checks use assertions.")
    folder = Path(__file__).resolve().parent / "checks"
    for case in (*CASES, "values"):
        script = folder / (case + ".py")
        print(f"\nRunning checks/{script.name}", flush=True)
        run([sys.executable, "-B", str(script)], check=True)
    print(f"\nAll {len(CASES)} certificates and numerical cross-checks passed.")


if __name__ == "__main__":
    main()

