"""Run the existing required Core stable-data verification in isolation.

This is an additive reviewed audit command, never a replacement for Core CI.
The selected law audit and protected ordinary build provide its dependencies.
"""
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from verification.verify import check_no_sorry_or_custom_axiom, run_stable_data_checks, stable_data_programs


def main() -> None:
    check_no_sorry_or_custom_axiom(stable_data_programs())
    run_stable_data_checks()


if __name__ == "__main__":
    main()
