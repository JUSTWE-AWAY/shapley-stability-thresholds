# Proof and Lean correspondence

All four project libraries are supplied as source. The Lean version is
4.37.0-rc1 (commit 0b77e12952ad39077d80d8bd6b66d601f225c321),
Mathlib 31ce06eaadf4a200c0e1407c5f10953cf606b8f8;
the full dependency graph is recorded in lean/lake-manifest.json.

| Manuscript result | Proof/code location | Kernel scope |
|---|---|---|
| Shapley unanimity/slack and both anchored orientations (2.1) | ShapleySigned/RandomOrder, Anchor, Threshold; RoundThree/CutTransfer | Finite exact identities and stable/block conditions. |
| Universal certificate and exact cuts (2.2–3.4) | ShapleySigned/Flow, Relaxation; RoundThree/SharpApprox; RoundTwo/ThresholdBoundary, PrincipalClosure; RoundFour/Endpoint | Finite algebra and closure/endpoint implications; no general min-cut implementation or rational bisection complexity formalization. |
| Sparse tractability / exact hardness (3.5–3.7) | RoundThree/IndependentTransfer, SoftIndependent, StarGame, StarHardCore; RoundTwo/ConnectedHardness | Finite energy transfers and restricted certificates; complexity-theoretic classification is a paper proof. |
| Homogeneous cut equivalence and numerical gap (4.2, 7.3) | RoundFour/Bounds, UniformGap, TensorVariance, TensorEnergy, CompleteCounting, ProductGraph, ProductGap, CompletePenalty, ProductActual | Actual finite homogeneous game construction, variance and both gap promises; strict estimator separation in actual_product_numeric_gap. No source 3SAT-to-cut reduction or polynomial-time simulation checked. |
| Matching formula and projection (5.1–5.2) | RoundFour/DoubleCut, SymmetricThreshold | Signed double-cover encoding, clipped threshold and actual low-price decoding in symmetric_threshold and low_price_decode. No oracle doubling complexity checked. |
| Fractional local-global identity (6.1) | RoundFour/FractionalCover | Weighted violated-degree packing and finite fractional-cover lower bound from a full optimum; exact_degree_packing and actual_fractional_cover_lower. The complete theorem statement and closed-simplex maximization are paper arguments. |
| Deterministic rounding, MW oracle, hard unit lifts (6.2–7.2) | Manuscript sections fractional and hardness; candidate exact scripts | Paper algorithms and finite rational checks only. No kernel proof of complexity, derandomization or full composition with MinUncut. |
| Conditional numerical hardness (7.3) | Manuscript and ProductActual | Finite YES/NO promise transfer only; the external Uniform Sparsest Cut gap is not assumed in Lean and not independently established here. |
| Numerical no-PTAS (7.4) | Manuscript hardness and RoundThree exact replay | Paper proof from classical bounded-occurrence PCP gap; not kernel checked end to end. |
| Transitive CSP extension (Appendix A) | Manuscript and transitive_csp_checks.py | Paper proof and finite checks only; no general formalization. |

Representative precise statement boundaries:

- ProductActual.actual_product_numeric_gap takes a finite tensor graph,
  nonnegative weights, positive M and r, finite size at least two and a
  strict scalar gap. It concludes existence of an attained threshold
  and separates any upper estimate satisfying t≤v≤rt under explicit
  all-binary NO / nontrivial-binary YES cut promises. It does not state NP-hardness.
- SignedGraph.symmetric_threshold takes positive vertex measures and
  nonnegative edge weights, M>0; it produces an attained signed ratio,
  exact stable interval, and an actual strictly blocking coalition above
  the threshold.
- Fractional.exact_degree_packing takes an optimal full coloring as an
  explicit hypothesis; Fractional.actual_fractional_cover_lower takes
  a supplied nonnegative cover satisfying all coverage constraints.

Exact replays use Fraction arithmetic and small instances. They are
regressions, not mathematical proofs of universal quantifiers or complexity.
There are no empirical datasets or externally generated figures/tables.
