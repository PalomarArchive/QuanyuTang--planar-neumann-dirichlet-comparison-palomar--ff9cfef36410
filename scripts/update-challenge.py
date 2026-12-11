#!/usr/bin/env python3
"""Generate the standalone Palomar Challenge from the shared definitions."""

import argparse
from pathlib import Path


THEOREM = """open PlanarEigenvalueComparison

namespace PalomarPlanarComparison

/-- The strict two-place shift for the Neumann and Dirichlet spectra on a
nonempty bounded planar Lipschitz open set, indexed from one with multiplicity. -/
theorem main_result (Ω : Opens Point) (hΩ : IsBoundedLipschitzOpenSet (Ω : Set Point)) (k : ℕ) (hk : 1 ≤ k) :
    neumannEigenvalue Ω (k + 2) < dirichletEigenvalue Ω k := by
  sorry

end PalomarPlanarComparison
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="Verify the checked-in Challenge is current.")
    args = parser.parse_args()

    root = Path(__file__).resolve().parents[1]
    definitions = root / "PlanarEigenvalueComparison/Definitions.lean"
    challenge = root / "Challenge.lean"
    text = (
        "/- Generated from PlanarEigenvalueComparison/Definitions.lean by scripts/update-challenge.py. -/\n"
        + definitions.read_text(encoding="utf-8").rstrip() + "\n\n" + THEOREM
    )
    if args.check:
        if challenge.read_text(encoding="utf-8") != text:
            parser.exit(1, "Challenge.lean is out of date. Run python3 scripts/update-challenge.py.\n")
    else:
        challenge.write_text(text, encoding="utf-8", newline="\n")


if __name__ == "__main__":
    main()
