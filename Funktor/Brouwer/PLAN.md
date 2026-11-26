# Plan M6: Brouwer → Schauder–Tychonoff (Scottish Book 54, `variants.locally_convex`)

Own proof, written from scratch on Mathlib `0df444a3` (Lean v4.33.1). External Lean proofs
(harfe/fixed-point-theorems-lean4, danlyng/Econlib, vltanh/lean4-fixed-point) are used only as
reading material, not as code dependencies.

Route for Brouwer: analytic (Milnor–Rogers), with Lagrange weights instead of polynomial
coefficients. `E n := EuclideanSpace ℝ (Fin n)`, `B := closedBall 0 1`, `U := ball 0 1`.

| Id | Statement (informal) | File | Status |
|---|---|---|---|
| B1 | For distinct nodes `t₀..tₙ` there are weights `w` with `det (1 + A) = ∑ wⱼ det (1 + tⱼ A)` for every `n×n` matrix `A` (and `∑ wⱼ = 1`). | `DetInterpolation.lean` | ✅ |
| B1' | Same for `ContinuousLinearMap.det` on a finite-dimensional space. | `DetInterpolation.lean` | ✅ |
| B2 | If `g` is C¹ near `B`, then `x ↦ x + t g x` is injective on `B` for small `t ≥ 0`, with positive Jacobian. | `NoRetraction.lean` | ✅ `exists_fderiv_bound_lipschitz`, `lipschitzOnWith_of_fderiv_le`, `injOn_add_smul`, `det_id_add_smul_pos` |
| B3 | If moreover `x + t g x ∈ U` for `x ∈ U` and `= x` on the sphere, then `x ↦ x + t g x` maps `U` onto `U` (open + relatively closed + connected). | `NoRetraction.lean` | ✅ `image_ball_eq_ball` |
| B4 | For such `t`: `∫_U det (1 + t Dg) = vol U` (change of variables). | `NoRetraction.lean` | ✅ `integral_det_eq_measure_ball` (any additive Haar measure) |
| B5 | No C¹ retraction `r` of a neighbourhood of `B` onto the sphere with `r = id` on the sphere: take `g = r - id`, use B1 with nodes in `[0, ε)`, get `∫_U det Dr = vol U > 0`, but `det Dr = 0` on `U` because `‖r‖ = 1`. | `NoRetraction.lean` | ✅ `not_exists_C1_retraction` |
| B6 | Smoothing: a continuous fixed-point-free self-map of `B` gives a C^∞ fixed-point-free map `B → B` (Stone–Weierstrass on coordinates). | `Smoothing.lean` | ✅ `exists_contDiff_approx_on_closedBall` (via Mathlib `UniformContinuous.exists_contDiff_dist_le` and B9) |
| B7 | A smooth fixed-point-free self-map of `B` gives a C¹ retraction onto the sphere (ray from `q x` through `x`; discriminant positive). | `Retraction.lean` | ✅ `exists_C1_retraction_of_fixedPointFree` |
| B8 | Brouwer for the closed unit ball of `E n`. | `Ball.lean` | ✅ `exists_fixedPoint_closedBall`, `ballFixedPoint` |
| B9 | Metric projection onto a nonempty closed convex set in a real Hilbert space is 1-Lipschitz. | `Projection.lean` | ✅ |
| B10 | Brouwer for nonempty compact convex sets in `E n` (via B8 on a big ball and B9). | `Convex.lean` | ✅ (unconditional via `ballFixedPoint`) |
| B11 | Brouwer for nonempty compact convex sets in any finite-dimensional real normed space (`toEuclidean`). | `Convex.lean` | ✅ `brouwer_fixed_point` in `Brouwer/Ball.lean` |
| T1 | Schauder–Tychonoff: nonempty compact convex `K` in a Hausdorff locally convex TVS; continuous `f : K → K` has a fixed point (finite partitions of unity subordinate to convex neighbourhoods, B11 on a simplex, finite intersection property). | `Tychonoff.lean` | ✅ `tychonoff_fixed_point` in `Brouwer/Tychonoff.lean` (Schauder projection via gauges + Brouwer on `stdSimplex`) |
| T3 | `ScottishBook36.scottish_book_36.variants.finite_dimensional` (no continuous retraction of the ball onto the sphere; from B8 via `x ↦ -r x`). | `Funktor/ScottishBook36.lean` | ✅ `Funktor.ScottishBook36.scottish_book_36_finite_dimensional` (same type as upstream) |
| T2 | `ScottishBook54.scottish_book_54.variants.locally_convex` (glue: `ContinuousOn` + `MapsTo` ↦ `C(K, K)`). | `Funktor/ScottishBook54.lean` | ✅ `Funktor.ScottishBook54.scottish_book_54_locally_convex` (same type as upstream) |

**Status (2026-11-11): all 15 steps done. M6 complete.**

Rules: no `sorry`, no `axiom`, no `native_decide`; `#print axioms` after each lemma; finished
lemmas are counted by the audit.
