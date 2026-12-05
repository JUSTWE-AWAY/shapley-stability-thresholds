# Sharp approximation thresholds for Shapley stability in anchored three-way games

Zefei Yan. [Preprint DOI](https://doi.org/10.5281/zenodo.24857293).

Lean source and exact rational checks for anchored three-way cooperative games.

## Quick replay

The exact finite checks use only Python 3.10+ standard library. From the root:

    python -B scripts/exact_round4.py
    python -B scripts/fractional_minuncut_checks.py
    python -B scripts/endpoint_checks.py
    python -B scripts/transitive_csp_checks.py
    python -B scripts/exact_round3.py

For Lean, change to `lean/` and use the pinned toolchain and dependency manifest. Fetch the pinned caches if needed (`lake exe cache get`), then run `lake build`. This package includes all four formalization layers. There are earlier source-bound successful builds and axiom audits; a fresh full clean rebuild was not completed as part of this release. See FORMAL_SCOPE.md.

The mathematical paper distinguishes factor-two witness hardness from conditional factor-two threshold-only hardness. The full external hardness results are not Lean-formalized or independently reproduced by this artifact.

Project-owned software is Apache-2.0; dependencies retain their upstream licenses and are not bundled. The paper is distributed separately under CC BY 4.0.
