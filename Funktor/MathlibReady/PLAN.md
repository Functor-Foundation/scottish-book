# Plan ML: Brouwer and Schauder–Tychonoff towards Mathlib

Status: plan only (2026-11-12). No pull request has been opened yet.

## State of play (checked 2026-11-12)

- Mathlib `0df444a3` (21.08.2026) has no Brouwer fixed point theorem (`grep -ri brouwer` finds only
  Brouwer algebras in order theory).
- Open Mathlib PR [#36770](https://github.com/leanprover-community/mathlib4/pull/36770)
  "feat: invariance of domain via Brouwer's fixed point theorem" (author `Xmask19`, opened
  2026-03-17, last update 2026-07-01, labels `merge-conflict`, `new-contributor`, +1587 lines):
  it **assumes** Brouwer for the closed unit ball as a hypothesis. Our `exists_fixedPoint_closedBall`
  is exactly that statement, so our proof would discharge their assumption. Their motivation is
  S. Sivek's `TopologicalManifolds` project (needs invariance of domain).
- Zulip #mathlib4 topic "Brouwer's theorem" (Jul–Sep 2024): only a homology route was discussed
  (port of the Lean 3 project Shamrock-Frost/BrouwerFixedPoint, ~10k lines with LTE parts);
  maintainers (J. Commelin, J. Riou) advised a rewrite in idiomatic homological algebra; no PR.
  Our route (Milnor–Rogers style, analytic, via determinants and change of variables) avoids
  homology entirely and fits Mathlib's analysis library.
- Other formalizations exist outside Mathlib (Lean 3: Shamrock-Frost; Lean 4: harfe; Isabelle HOL
  Analysis), so in the paper: "not in Mathlib", never "first".

## Proposed PR series (each small, Mathlib style, minimal imports)

| # | Content (from `Funktor/Brouwer/`) | Target location (proposal) | Notes |
|---|---|---|---|
| 1 | B1, B1': weights `w` with `det (1 + A) = ∑ wⱼ det (1 + tⱼ A)` (Lagrange interpolation of `t ↦ det (1 + t A)`) | `Mathlib/LinearAlgebra/Matrix/Determinant/...` | **draft ready**: `Funktor/MathlibReady/DetInterpolation.lean` (`Matrix.exists_det_one_add_eq_sum_of_le` for any `m ≥ card n` and `m + 1` distinct nodes, and `Matrix.exists_det_one_add_eq_sum`; any field, any finite index type; two precise imports; uses Mathlib's `natDegree_det_X_add_C_le` and `Lagrange.eq_interpolate`) |
| 2 | B9: metric projection onto a nonempty complete convex set in a real inner product space is 1-Lipschitz | `Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean` | **draft ready**: `Funktor/MathlibReady/ConvexProjection.lean` (single import, no definition with choice: `norm_sub_le_norm_sub_of_norm_eq_iInf`, `eq_of_norm_eq_iInf`, `exists_lipschitzWith_nearestPoint`); Mathlib has only the orthogonal projection onto subspaces as 1-Lipschitz (checked 2026-11-12); names to discuss with reviewers |
| 3 | B2–B3: `x ↦ x + t g x` injective and onto the ball for small `t` | `Mathlib/Analysis/Normed/Module/Convex.lean` | **draft ready**: `Funktor/MathlibReady/ImageBall.lean` (`Metric.image_ball_eq_ball_of_isOpen`: continuous on the closed ball, open image, ball into ball, sphere outside the ball ⇒ onto the ball; proper real normed space, any centre and radius). Injectivity is already in Mathlib (`AntilipschitzWith.add_lipschitzWith`, checked 2026-11-12), so it is dropped from the PR |
| 4 | B4: `∫_U det (1 + t Dg) = vol U` (change of variables) | `Mathlib/MeasureTheory/Function/Jacobian.lean` | **draft ready**: `Funktor/MathlibReady/IntegralDetImage.lean` (`integral_abs_det_fderiv_eq_addHaar_image`, `integral_det_fderiv_eq_addHaar_image`: Bochner-integral form of `lintegral_abs_det_fderiv_eq_addHaar_image`, three lines from `integral_image_eq_integral_abs_det_fderiv_smul`; checked 2026-11-12 that the names are free) |
| 5 | B5–B8: no C¹ retraction; smoothing; Brouwer for the closed unit ball | new `Mathlib/Topology/.../Brouwer.lean` or `Mathlib/Analysis/.../Brouwer.lean` | main theorem; would close the hypothesis of #36770 |
| 6 | B10–B11: compact convex sets in finite-dimensional real normed spaces | same file | **draft ready**: `Funktor/MathlibReady/BrouwerConvex.lean` (`exists_fixedPoint_of_isCompact_of_convex` for inner product spaces, `exists_fixedPoint_of_isCompact_of_convex'` for normed spaces, `exists_continuous_retraction_of_convex` from PR 2) |
| 7 | T1: Schauder–Tychonoff in Hausdorff locally convex spaces | `Mathlib/Analysis/LocallyConvex/...` | **draft ready**: `Funktor/MathlibReady/Tychonoff.lean` (`tychonoff_fixed_point`; imports the PR 6 draft and one Mathlib module) |
| 8 | Corollary: no continuous retraction of the closed ball onto the sphere | with #5 | **draft ready**: `not_exists_retraction_closedBall_sphere` in `BrouwerConvex.lean` | |

## Changes needed before any PR

- Names and statements in Mathlib conventions (`Function.IsFixedPt`, `IsCompact`, `Convex ℝ`),
  docstrings everywhere, no `import Mathlib`, line length 100, `#lint` clean.
- Split long proofs; remove the `BallFixedPoint n` indirection used in v1.
- No dependency on `formal-conjectures` (already true for `Funktor/Brouwer/`; the Scottish Book
  wrappers stay in `Funktor/`).

## PR 5 preparation (2026-11-12)

`Funktor/Brouwer/` (6 files, 996 lines, 32 theorems) imports `Mathlib` in two files. Minimal imports
computed with `#min_imports` on a concatenation of the files:

- B1–B5 (`DetInterpolation`, `NoRetraction`): `Mathlib.Algebra.Order.Star.Real`,
  `Mathlib.Analysis.Calculus.ContDiff.RCLike`, `Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv`,
  `Mathlib.Analysis.InnerProductSpace.Calculus`, `Mathlib.Analysis.Normed.Module.Connected`,
  `Mathlib.LinearAlgebra.FreeModule.PID`, `Mathlib.LinearAlgebra.Lagrange`,
  `Mathlib.MeasureTheory.Function.Jacobian`, `Mathlib.Order.CompletePartialOrder`,
  `Mathlib.RingTheory.Flat.TorsionFree`, `Mathlib.RingTheory.SimpleRing.Principal`.
- The whole chain up to Schauder–Tychonoff adds `Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox`
  (smoothing, B7) and no longer needs `ContDiff.RCLike` and `InnerProductSpace.Calculus` separately.

The ring-theoretic imports (`Flat.TorsionFree`, `SimpleRing.Principal`, `FreeModule.PID`) come from the
determinant and `finrank` machinery and should disappear once B1 is replaced by the PR 1 draft
(`Matrix.exists_det_one_add_eq_sum`, two precise imports). Replacements for PR 5: B1 → PR 1,
B9 → PR 2, `image_ball_eq_ball` → PR 3 (`Metric.image_ball_eq_ball_of_isOpen`),
`integral_det_eq_measure_ball` → PR 4 (`integral_det_fderiv_eq_addHaar_image`).

## Next steps (early plan)

PRs 1–4 have drafts. PR 5, first step done (2026-11-12): `Funktor/MathlibReady/NoRetraction.lean`
collects B1–B5 with the eleven precise imports above (builds with 3059 jobs instead of the full
Mathlib). Step 2 done: the Jacobian integral (B4) now uses the PR 4 lemma
`integral_det_fderiv_eq_addHaar_image` (proof shorter by nine lines). Step 3 done: the image of the
ball now follows from the PR 3 lemma `Metric.image_ball_eq_ball_of_isOpen` (the connectedness argument
is gone; file 373 lines instead of 395). Step 4 done: B1 now uses PR 1, generalized to
`Matrix.exists_det_one_add_eq_sum_of_le` (any `m + 1 ≥ card n + 1` distinct nodes); the private matrix
lemmas are gone and so are the ring-theoretic imports: `NoRetraction.lean` now has six imports (three
Mathlib modules and the drafts of PRs 1, 3, 4) and builds with 2675 jobs. Step 5 done:
`Funktor/MathlibReady/Brouwer.lean` has B6–B8 (smoothing via the PR 2 projection, retraction from a
fixed-point-free map, `exists_fixedPoint_closedBall`) without the `BallFixedPoint` indirection; the
whole chain to Brouwer's theorem for the closed unit ball builds on the drafts of PRs 1–4 only (2733
jobs). PRs 6 and 8 done the same day (`BrouwerConvex.lean`, 2734 jobs), PR 7 too (`Tychonoff.lean`,
2736 jobs). All eight PRs now have drafts that build without `import Mathlib` and without
`formal-conjectures`. Done 2026-11-12: fixed-point statements use `Function.IsFixedPt`
(`exists_fixedPoint_closedBall`, `exists_fixedPoint_of_isCompact_of_convex(')`, `tychonoff_fixed_point`).
Done 2026-11-12: long proofs split (`norm_add_smul_rayExit`, `sum_smul_sub_mem_of_convex`,
`exists_nodes`); no proof in the drafts is longer than 72 lines; `#lint` clean. Next: Mathlib namespaces.

## Proposed Mathlib namespaces (2026-11-12, proposal only; final names are for the PR reviewers)

The drafts use the namespace `Funktor.MathlibReady.Brouwer` so that they never clash with Mathlib. At PR time:

| Draft | Declarations | Proposed home |
|---|---|---|
| `DetInterpolation.lean` | `Matrix.det_one_add_smul_eq_eval`, `Matrix.exists_det_one_add_eq_sum(_of_le)` | keep `Matrix` |
| `ConvexProjection.lean` | `norm_sub_le_norm_sub_of_norm_eq_iInf`, `eq_of_norm_eq_iInf`, `exists_lipschitzWith_nearestPoint` | root, next to `exists_norm_eq_iInf_of_complete_convex` |
| `ImageBall.lean` | `Metric.image_ball_eq_ball_of_isOpen` | keep `Metric` |
| `IntegralDetImage.lean` | `integral_(abs_)det_fderiv_eq_addHaar_image` | `MeasureTheory`, next to `integral_image_eq_integral_abs_det_fderiv_smul` |
| `NoRetraction.lean` | `not_exists_C1_retraction`, `integral_det_eq_measure_ball`, `image_ball_eq_ball` | root (main theorem); B-steps as `private` or in a section |
| `Brouwer.lean`, `BrouwerConvex.lean` | `exists_fixedPoint_closedBall`, `exists_fixedPoint_of_isCompact_of_convex(')`, `not_exists_retraction_closedBall_sphere` | root; consider `exists_isFixedPt_…` names to match `Function.IsFixedPt` |
| `Tychonoff.lean` | `tychonoff_fixed_point`, `exists_approx_fixedPoint` | root (main theorem), approximation lemma `private` |

Thin wrappers that should become `private` or be inlined (checked against the pinned Mathlib):
`lipschitzOnWith_of_fderiv_le` (a specialisation of `Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le`
to the closed unit ball), `gauge_lt_one_iff_mem` (pointwise form of
`setOfPred_gauge_lt_one_eq_self_of_isOpen`; compare `gauge_lt_one_iff_mem_interior`),
`injective_id_add_smul`, `det_id_add_smul_ne_zero`, `det_id_add_smul_pos`, `injOn_add_smul`,
`norm_add_smul_rayExit`, `exists_nodes`, `sum_smul_sub_mem_of_convex`.

## Where the drafts live now (2026-11-13, track L)

The eight drafts were moved into the library `FormalConjecturesForMathlib/` (as `module` files with
`@[expose] public section`), and the old duplicate chain `Funktor/Brouwer/` was deleted; Problems 36
and 54 now use the library versions. Namespace `Funktor.MathlibReady.Brouwer` became `Brouwer`.

| Draft | Library file |
|---|---|
| `DetInterpolation.lean` | `FormalConjecturesForMathlib/LinearAlgebra/Matrix/DetInterpolation.lean` |
| `ConvexProjection.lean` | `FormalConjecturesForMathlib/Analysis/InnerProductSpace/ConvexProjection.lean` |
| `ImageBall.lean` | `FormalConjecturesForMathlib/Topology/MetricSpace/ImageBall.lean` |
| `IntegralDetImage.lean` | `FormalConjecturesForMathlib/MeasureTheory/Function/IntegralDetImage.lean` |
| `NoRetraction.lean` | `FormalConjecturesForMathlib/Topology/FixedPoint/NoRetraction.lean` |
| `Brouwer.lean` | `FormalConjecturesForMathlib/Topology/FixedPoint/Brouwer.lean` |
| `BrouwerConvex.lean` | `FormalConjecturesForMathlib/Topology/FixedPoint/BrouwerConvex.lean` |
| `Tychonoff.lean` | `FormalConjecturesForMathlib/Topology/FixedPoint/Tychonoff.lean` |

The namespace proposals above still apply when the PRs are prepared.

## Tucker's lemma and the Borsuk–Ulam theorem (2026-11-14, not yet drafted for Mathlib)

Library modules `FormalConjecturesForMathlib/Combinatorics/Tucker/{Kuhn,Labels,Lemma}` and
`FormalConjecturesForMathlib/Topology/BorsukUlam` (about 1800 lines, Mathlib imports only, `#lint` clean):
Kuhn simplices as chains of spread one, the pseudomanifold lemma for integer boxes, Tucker's lemma by the
graph of happy simplices and the handshake lemma, Borsuk–Ulam for the cube and for `Sⁿ → ℝⁿ`. Proposed PR
series: (1) Kuhn simplices and the pseudomanifold lemma (`Mathlib/Combinatorics/Kuhn`?), (2) Tucker's lemma,
(3) Borsuk–Ulam (`Mathlib/Topology/BorsukUlam`), (4) the ham sandwich theorem. To do before a PR: Mathlib
names (`Tucker.IsKSimplex` → `Kuhn.IsSimplex`?), splitting long proofs (`degree_eq`, `card_cofacets`),
a general finite-dimensional sphere form.

## Further candidates from track E4 (2026-11-14, not yet drafted for Mathlib)

All are library modules with Mathlib imports only and a clean `#lint`; sizes and the longest
declarations (Mathlib prefers proofs split into lemmas of a few dozen lines):

| Module | Lines | Longest proofs | Mathlib today | Notes for a PR |
|---|---|---|---|---|
| `Analysis/Normed/DvoretzkyRogers` | 471 | `exists_stretch` 56 (after the split; was `exists_unit` 129, `exists_summable_not_summable_norm` 94) | no Dvoretzky–Rogers, no John ellipsoid | drafted as PR 10 below |
| `Analysis/Normed/Steinitz`, `Analysis/Normed/LevySteinitz` | 449 + 475 | `Steinitz`: `linearIndependent_of_mem_extremePoints` 66 (after the split; was `exists_drop` 185); `exists_perm_of_approx` 113 | no Steinitz lemma, no Riemann rearrangement theorem | `Steinitz` drafted as PR 11 below; `LevySteinitz` not yet split; a PR would want the full Lévy–Steinitz statement (the sum set is an affine subspace) |
| `MeasureTheory/Integral/PhragmenMikusinski` | 266 | `abs_integral_mul_testFun_le` 75 | no Titchmarsh convolution theorem; uniqueness via the complex MGF exists (`Measure.ext_of_complexMGF_eq`) | natural first step towards Titchmarsh's theorem (Mikusiński's proof) |
| `Analysis/SpecialFunctions/Log/AlgebraicIndependence` | 236 | `not_eventually_logEval_eq_zero` 62 | no algebraic independence results for concrete transcendental functions | could be phrased with `AlgebraicIndependent` over germs; the domination lemma is reusable |
| `RingTheory/MvPolynomial/EvalRelation` | 101 | `exists_relation` 56 | ingredients exist (`trdeg_add_eq`, `IsLocalization.liftAlgHom`) | small; maybe a lemma in `RingTheory/AlgebraicIndependent` |

Proposed order if PRs are sent: Dvoretzky–Rogers (self-contained, classical), then
Steinitz, then Tucker/Borsuk–Ulam (largest). Nothing has been sent.

## PR 9: separable duals and reflexive normed spaces (2026-11-21, drafted, not sent)

Library modules `FormalConjecturesForMathlib/Analysis/Normed/Module/SeparableDual.lean` (about 130 lines) and
`.../Reflexive.lean` (about 340 lines), Mathlib imports only (`#min_imports` checked: `SeparableDual` needs
`Analysis.Normed.Group.Quotient`, `Analysis.Normed.Module.HahnBanach`, `Analysis.RCLike.Lemmas`; `Reflexive` needs
`Analysis.Normed.Lp.lpSpace`, `Analysis.Normed.Module.DoubleDual` and `SeparableDual`), `#lint` clean. Checked
on 2026-11-21 against Mathlib master (GitHub code and PR search): there is no notion of a reflexive *normed* space
(only the algebraic `Module.IsReflexive`), no "separable dual implies separable", no separability of `lp`.
Used by Problem 49 (i) and (iii) of the Scottish Book (Szlenk index), so every lemma has a real client.

Proposed split, smallest first:

| PR | Mathlib file | Declarations | Notes |
|---|---|---|---|
| 9a | `Mathlib/Analysis/Normed/Lp/lpSpace.lean` (end of file) | `lp.separableSpace_of_ne_top`, `instance lp.separableSpace` | no scalars: span over `ℤ` of the `lp.single` ranges, density by `lp.hasSum_single`; the instance takes `[Fact (p ≠ ∞)]`, following `MeasureTheory.Lp.SecondCountableTopology` |
| 9b | new `Mathlib/Analysis/Normed/Module/SeparableDual.lean` | `NormedSpace.exists_strongDual_norm_eq_one_of_notMem`, `NormedSpace.separableSpace_of_separableSpace_strongDual`, `NormedSpace.closure_span_eq_univ_of_forall_tsum`, `NormedSpace.separableSpace_strongDual_of_forall_tsum` | over `RCLike 𝕜`; the Hahn–Banach step goes through the normed quotient `X ⧸ Y` and `exists_dual_vector`, so no real-scalar restriction is needed; `𝕜` is explicit in the main theorem because only the instance argument mentions it |
| 9c | new `Mathlib/Analysis/Normed/Module/Reflexive.lean` | `NormedSpace.IsReflexive`, `.of_equiv`, `.prod`, `isReflexive_of_finiteDimensional`, `IsReflexive.separableSpace_strongDual`, `isReflexive_lp` with `hasSum_comp_single_comp_lpEval`, `sum_sq_norm_comp_single_le` | definition, `of_equiv`, `prod` over any nontrivially normed field; the rest over `RCLike 𝕜`; the `ℓ²` part uses `ContinuousLinearMap.exists_lt_re_apply_of_lt_opNorm` (a phase rotation, also a candidate for `Mathlib/Analysis/Normed/Module/RCLike`) |

Questions for reviewers (not decided here): should `NormedSpace.IsReflexive` be a `class` like
`Module.IsReflexive` (then `isReflexive_of_finiteDimensional` becomes an instance)? Should it be stated with
`inclusionInDoubleDualLi` being a `LinearIsometryEquiv` (bundled `NormedSpace.toBidual`)? Is
`exists_strongDual_norm_eq_one_of_notMem` already covered by a `SeparatingDual` lemma for quotients?

Still to do before 9c: reflexivity of `ℓᵖ` for `1 < p < ∞` (needs the duality `(ℓᵖ)* ≃ ℓ^q`, which
Mathlib does not have; `lp.dualPairing` in `Mathlib/Analysis/Normed/Lp/lpHolder.lean` gives one direction).

## PR 10: the Dvoretzky–Rogers lemma and theorem (2026-11-21, drafted, not sent)

Library module `FormalConjecturesForMathlib/Analysis/Normed/DvoretzkyRogers.lean` (471 lines, 20 declarations),
imports `Mathlib.Analysis.InnerProductSpace.PiL2` and `Mathlib.Analysis.PSeries` only (`#min_imports`), `#lint`
clean, standard axioms. Checked on 2026-11-21 against Mathlib master (GitHub code and PR search for "Dvoretzky"):
nothing; `docs/1000.yaml` lists the John ellipsoid as missing. Client: Problem 122 of the Scottish Book
(`Funktor/ScottishBook122.lean`, the qualitative theorem). The two long proofs were split; the
longest proof is now 56 lines.

Structure of the module:

| Part | Declarations | Generality |
|---|---|---|
| Euclidean ingredients | `inv_sqrt_two_mul_add_le`, `norm_inv_sqrt_two_smul_add_le`, `prod_gt_one`, `exists_stretch` | any real inner product space (`exists_stretch`: finite-dimensional); the stretching map is `Matrix.toLin` of a diagonal matrix in an orthonormal basis extending `u`, so its determinant is `Matrix.det_diagonal` |
| Families on sigma types | `summable_sigma_of_norm_sum_le`, `not_summable_norm_sigma` | any normed group, any index type with finite fibres; not tied to Dvoretzky–Rogers (candidates for `Mathlib/Analysis/Normed/Group/InfiniteSum.lean`) |
| The lemma | `ident`, `vol`, `continuous_vol`, `exists_max`, `vol_comp`, `exists_unit`, `norm_sum_smul_of_orthonormal`, `exists_vectors` | finite-dimensional real normed space |
| The theorem | `norm_sum_inv_smul_le`, `one_half_le_sum_norm_inv_smul`, `exists_submodule`, `exists_vectors_of_not_finiteDimensional`, `exists_summable_not_summable_norm`, `finiteDimensional_iff_summable_norm` | real Banach space |

Proposed split if sent: 10a the two sigma-type summability lemmas (small, independent); 10b the lemma
(`exists_vectors`, new file `Mathlib/Analysis/Normed/Module/DvoretzkyRogers.lean`); 10c the theorem and the
characterization `finiteDimensional_iff_summable_norm` (same file, or next to `summable_norm_iff`).

Questions for reviewers (not decided here):
- Names: `DvoretzkyRogers.exists_vectors` is a placeholder; Mathlib would probably want
  `exists_dvoretzkyRogers_vectors` or a statement in terms of an operator `EuclideanSpace ℝ (Fin m) →L[ℝ] V` of
  norm at most one with `‖T eᵢ‖ > 1/2`. The theorem could be `NormedSpace.exists_summable_not_summable_norm` with the
  hypothesis `¬ FiniteDimensional ℝ E` or `[Infinite (Basis …)]`; `finiteDimensional_iff_summable_norm` fits next to
  `summable_norm_iff`.
- `ident` and `vol` are auxiliary (a fixed linear identification and `|det|` through it); they could be `private`,
  or replaced by `LinearMap.det` of `T` composed with any fixed equivalence (the maximizer does not depend on it).
- `exists_submodule` (finite-dimensional subspaces of every dimension in an infinite-dimensional space) may already
  exist in another form (`Module.rank`, `exists_linearIndependent`); worth asking.
- `prod_gt_one`, `inv_sqrt_two_mul_add_le` are too specific for Mathlib as stated; inline them or make them `private`.
- The quantitative form (prescribed norms `‖xₙ‖ = cₙ` for any square-summable `(cₙ)`) and the constant from [DR50]
  are not proved; the PR would state the qualitative theorem only.

## PR 11: the Steinitz lemma (2026-11-22, drafted, not sent)

Library module `FormalConjecturesForMathlib/Analysis/Normed/Steinitz.lean` (about 450 lines, 17 declarations),
imports `Mathlib.Analysis.Convex.KreinMilman` and `Mathlib.Analysis.LocallyConvex.WithSeminorms` only
(`#min_imports`; one `positivity` call replaced by an explicit term, because the positivity extension for
finite sums is not imported), `#lint` clean, standard axioms. Checked on 2026-11-22 against Mathlib master
(GitHub code and PR search for "Steinitz", "Riemann rearrangement", "Riemann series", "Lévy–Steinitz"): the only
Steinitz results are the primitive element theorem and the exchange lemma; there is no Steinitz lemma on
rearranging vectors and no Riemann rearrangement theorem. Clients: `LevySteinitz` (through
`exists_list_finset`), hence Problem 106 of the Scottish Book (`Funktor/ScottishBook106FiniteDim.lean`, the
finite-dimensional variant).

Statement: vectors `v i` (`i` in a finite type) of norm at most one with sum zero in a real normed space of
dimension `d` can be listed so that every partial sum has norm at most `d` (Grinberg–Sevast'yanov 1980; Steinitz
1913 with a worse constant). The three long proofs were split; the longest proof is now 66 lines.

Structure of the module:

| Part | Declarations | Generality |
|---|---|---|
| The weight polytope | `weightPolytope`, `isCompact_weightPolytope`, `weightPolytope_nonempty`, `add_mem_weightPolytope` | any real normed space, any index type; `weightPolytope v S c` = weights in `[0, 1]` supported on `S` with `∑ μ = c`, `∑ μᵢ vᵢ = 0` |
| Extreme points | `linearIndependent_of_mem_extremePoints`, `exists_eq_zero_of_card_filter_le`, `exists_eq_zero_of_mem_extremePoints` | the first is the general fact "fractional coordinates of an extreme point carry linearly independent columns" for this polytope; the second is pure counting on `Finset` |
| The reduction and the lemma | `exists_drop`, `norm_list_sum_le`, `toFinset_append_singleton`, `norm_sum_le_of_weights`, `exists_list_aux`, `exists_list` | finite-dimensional real normed space |
| Variants | `exists_list_of_norm_le` (norm at most `c`, bound `d * c`), `list_sum_map_sub`, `exists_list_finset` (a finite set of vectors with arbitrary sum: partial sums within `d (δ + ‖S‖ / #A)` of `(k / #A) S`) | as above |

Proposed split if sent: 11a `toFinset_append_singleton` and `list_sum_map_sub` (tiny list lemmas; they may already
exist under other names, e.g. via `List.sum_map_sub` or `Finset.insert_erase`); 11b the Steinitz lemma
(`exists_list`, `exists_list_of_norm_le`), new file `Mathlib/Analysis/Normed/Module/Steinitz.lean`; 11c
`exists_list_finset`, which is what the Lévy–Steinitz theorem uses (a later PR, after `LevySteinitz` is split).

Questions for reviewers (not decided here):
- Statement shape: Mathlib would probably prefer an `Equiv.Perm (Fin n)` or `Fin n ≃ ι` to a `List ι` with `Nodup`
  and `toFinset = univ`; the list form came from the induction (indices are appended at the end).
- Names: `Steinitz.exists_list` is a placeholder (`exists_equiv_norm_partialSum_le`?).
- `weightPolytope` and the extreme-point lemmas could be `private`; the general statement behind
  `linearIndependent_of_mem_extremePoints` (an extreme point of `{μ ∈ [0, 1]^S | A μ = b}` has linearly independent
  columns on its fractional support) would be a better public lemma, in `Mathlib/Analysis/Convex/`.
- Only the bound `d` (valid for every norm) is proved; sharper bounds for particular norms, such as the conjectured
  `O(√d)` for the Euclidean norm, are not addressed.

## PR 11, continued: the Lévy–Steinitz construction (2026-11-22, drafted, not sent)

Library module `FormalConjecturesForMathlib/Analysis/Normed/LevySteinitz.lean` (about 440 lines, 22 declarations),
imports only the library modules `Analysis/Normed/Steinitz` (PR 11) and `Logic/Equiv/PrefixChain` (`#min_imports`;
the three Mathlib imports it had were redundant), `#lint` clean, standard axioms. Client: Problem 106 of the
Scottish Book (`Funktor/ScottishBook106FiniteDim.lean`). The three long proofs were split; the
longest proof is now 46 lines (was 113).

What the module proves: if a series `∑ x n` in a finite-dimensional real normed space has sums `a` and `b` along
two rearrangements, then every point of the ray `a + c (b - a)`, `c ≥ 0`, is the sum of some rearrangement
(`exists_approx` and `exists_perm_of_approx`). This is the core step of the Lévy–Steinitz theorem; the full
statement (the set of sums is an affine subspace) is not formalised.

| Part | Declarations | Generality |
|---|---|---|
| Rearrangements | `seg`, `sum_seg`, `seg_mono`, `exists_seg_superset`, `tendsto_terms`, `finite_large` | any normed group |
| Small terms in Steinitz order | `norm_sum_div_card_le`, `exists_list_finset_of_norm_le`, `norm_floor_div_sub_smul_le`, `norm_le_of_norm_sub_smul_le` | the first and the last two in any real normed space; `exists_list_finset_of_norm_le` is `Steinitz.exists_list_finset` with the average bound absorbed (any index type) |
| Blocks and approximation | `exists_block`, `exists_frac`, `exists_mult`, `exists_approx` | finite dimension only where the Steinitz lemma is used |
| The recursion | `nodup_append_of_toFinset_eq_sdiff`, `mem_append_iff_of_toFinset_eq_sdiff` (lists), `exists_step`, `iter`, `iter_prefix` | the list lemmas for any type with decidable equality |
| Assembly | `exists_le_lt_succ` (a monotone unbounded `f : ℕ → ℕ`: `N ≥ f n₀` lies in some `[f n, f (n + 1))`, `n ≥ n₀`), `tendsto_of_prefix_chain` (convergence of the series rearranged along a chain of lists, given bounds on the partial sums of each extension that tend to zero), `exists_perm_of_approx` | the first two are general |

Proposed split if sent (after PR 11 a–b): 11c `exists_list_finset` and `exists_list_finset_of_norm_le` together with
the rounding lemma; 11d the chain-of-lists permutation (`Logic/Equiv/PrefixChain`) with `exists_le_lt_succ` and
`tendsto_of_prefix_chain`; 11e the Lévy–Steinitz construction itself, ideally finished to the full theorem first.

Questions for reviewers (not decided here):
- `exists_le_lt_succ` and the two list lemmas are small general facts that may exist under other names (we did not
  find them; `Nat.find` gives the first directly); they belong in `Mathlib/Order/` and `Mathlib/Data/List/`.
- `iter` (iterating a list-extending step with an invariant) is a dependent recursion on subtypes; Mathlib may prefer
  `Nat.rec` on a sigma type or a `Classical.choose` sequence.
- Names `exists_block`, `exists_frac`, `exists_mult`, `exists_step` are local placeholders; in Mathlib they would be
  private or renamed after the full theorem is in place.

## PR 12: a lemma of Phragmén–Mikusiński type (2026-11-22, drafted, not sent)

Library module `FormalConjecturesForMathlib/MeasureTheory/Integral/PhragmenMikusinski.lean` (about 280 lines,
20 declarations), imports `Mathlib.Analysis.SpecialFunctions.Exponential`,
`Mathlib.MeasureTheory.Integral.DominatedConvergence` and
`Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm` only (`#min_imports`; five imports,
among them three tactic files, were redundant), `#lint` clean, standard axioms. Checked on 2026-11-22 against
Mathlib master (GitHub code and PR search for "Mikusinski", "Phragmen Mikusinski", "exponential moments",
"ae_eq_zero_of_forall_intervalIntegral", "ae_eq_zero_of_forall_integral_Ioc", "Titchmarsh convolution"): nothing;
Mathlib has uniqueness of a measure from its complex moment generating function (`Measure.ext_of_complexMGF_eq`),
but no real-variable criterion with integer exponential moments and no Titchmarsh convolution theorem. Client:
Problem 124 of the Scottish Book (`Funktor/ScottishBook124.lean`, main statement, type checked by `rfl`).

Statement: if `ψ` is integrable on `[0, T]`, `0 < T`, and `|∫₀ᵀ e^{m(T - t)} ψ(t) dt| ≤ M m` for all large natural
`m`, then `ψ = 0` almost everywhere on `[0, T]`. This is the standard real-variable step in Mikusiński's proof of
the Titchmarsh convolution theorem and in the uniqueness of the Laplace transform.

| Part | Declarations | Generality |
|---|---|---|
| Vanishing primitives | `ae_eq_zero_of_forall_intervalIntegral_eq_zero` | any complete real normed space; `a ≤ b`, `f` interval integrable, `∫ₐˣ f = 0` for `x ∈ (a, b)` gives `f = 0` a.e. on `[a, b]` |
| Exponential series | `hasSum_exp`, `hasSum_exp_sub_one`, `coeff`, `hasSum_coeff`, `abs_coeff` | real numbers; `hasSum_exp` is `NormedSpace.expSeries_div_hasSum_exp` read through `Real.exp_eq_exp_ℝ` |
| Test functions | `testFun`, `testFun_nonneg`, `testFun_le_one`, `exp_pow_eq`, `tendsto_integral_mul_testFun` | real-valued `ψ` |
| Term-by-term estimate | `term`, `hasSum_term`, `integrableOn_term`, `integral_norm_term_le`, `norm_integral_term_le`, `abs_integral_mul_testFun_le` | as above |
| The lemma | `tendsto_bound`, `integral_indicator_eq_zero`, `ae_eq_zero_of_moments` | as above |

The 75-line proof of `abs_integral_mul_testFun_le` was split (pointwise expansion `hasSum_term`,
the `L¹` bound `integral_norm_term_le`, the bound from the moment hypothesis `norm_integral_term_le`; assembly 13
lines), the final Lebesgue-differentiation step became the general `ae_eq_zero_of_forall_intervalIntegral_eq_zero`,
and `hasSum_exp` now comes from Mathlib. Longest proof 30 lines (`tendsto_integral_mul_testFun`).

Proposed split if sent: 12a `ae_eq_zero_of_forall_intervalIntegral_eq_zero`, next to
`IntervalIntegrable.ae_hasDerivAt_integral` in `Mathlib/MeasureTheory/Integral/IntervalIntegral/LebesgueDifferentiationThm.lean`
(useful on its own); 12b the lemma, new file `Mathlib/MeasureTheory/Integral/PhragmenMikusinski.lean` (or under
`Mathlib/Analysis/SpecialFunctions/`).

Questions for reviewers (not decided here):
- Generality: `ψ` real-valued and `[0, T]`; complex or Banach-valued `ψ` and a general interval cost little (the
  expansion is linear in `ψ`); the hypothesis `O(m)` could be weakened to `O(m^k)` or to `o(e^{m ε})` for every
  `ε > 0`, as in the classical statements.
- `coeff`, `term`, `testFun` and the three bounds are proof internals and would be `private` in Mathlib;
  `hasSum_exp_sub_one` and `hasSum_coeff` may exist in another form.
- Name of the main theorem: `ae_eq_zero_of_moments` is a placeholder (`ae_eq_zero_of_isBigO_expMoment`?).

## PR 13: Polish spaces have no Kuratowski partition (2026-11-22, drafted, not sent)

Library modules `FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartition.lean` (571 lines, 14 theorems) and
`KuratowskiPartitionContinuum.lean` (451 lines, 8 theorems). Imports of the first: our `SeparableRange` (Borel maps
with separable range are continuous on a comeagre set; the perfect set theorem for Borel maps),
`Mathlib.SetTheory.Cardinal.Continuum`, `Mathlib.Topology.Baire.CompleteMetrizable`. `#lint` clean, standard
axioms. Checked on 2026-11-22 against Mathlib master (GitHub code and PR search for "Kuratowski partition",
"exists_nat_bool_injective_comp"): nothing; Mathlib has `BaireMeasurableSet`, `IsMeagre` and
`MeasurableSpace.cardinal_measurableSet_le_continuum`, but no Kuratowski partitions and no continuity of maps with
the Baire property into non-separable spaces. Clients: Problem 45 (`Funktor/Open/P45/Baire.lean`, loop O, through
`Topology/Algebra/Group/BaireProduct.lean`).

Statements: (1) if `A i` are pairwise disjoint meagre subsets of a Polish space and every union of a subfamily has
the Baire property, then `⋃ i, A i` is meagre (Emeryk–Frankiewicz–Kulpa 1979 in the Čech-complete case);
(2) the same for complete metric spaces with at most continuum many points; (3) a map from a Polish space to any
pseudometric space with the Baire property is continuous on a comeagre set.

| Part | Declarations | Generality |
|---|---|---|
| Injective choice | `Cardinal.exists_injective_forall_mem` | any family of sets each as large as the index type |
| Perfect set and counting | `Cardinal.continuum_le_mk_image_of_isGδ`, `Cardinal.mk_setOf_isGδ_le_continuum` | Polish domain, second-countable Hausdorff target; second-countable space |
| Baire category | `exists_isGδ_subset_of_mem_residual`, `BaireMeasurableSet.exists_isGδ_subset_not_isMeagre`, `not_isMeagre_inter_of_mem_residual`, `isMeagre_inter_preimage_singleton` | any topological space |
| Piece-choice map | `exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint` | any topological space |
| Combinatorial core | `isMeagre_iUnion_of_exists_mem_subset` | any topological space; no disjointness needed |
| The theorems | `isMeagre_iUnion_of_pairwise_disjoint`, `exists_countable_isMeagre_iUnion_of_pairwise_disjoint`, `exists_mem_residual_continuousOn_of_polishSpace`, `isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum` | Polish; complete metric with `#X ≤ 𝔠` |
| Stone-type cover | `Metric.exists_sigma_disjoint_cover` | pseudometric spaces |

The 194-line proof of `isMeagre_iUnion_of_pairwise_disjoint` was split: the 156-line proof of the
`#X ≤ 𝔠` version repeated most of it, so the piece-choice map and the combinatorial core (choose two distinct values
`y B, w B` on every test set `B`, split the pieces by "value is some `y B`") became separate theorems used by both,
and the perfect set and counting lemmas, which already existed in the second file, replaced the inlined copies.
Main proofs now 30 and 38 lines; the two files 1179 → 1022 lines. Longest remaining proofs: 
`exists_isGδ_isSeparable_continuum_le_mk_image` (about 100 lines, second file),
`exists_countable_isMeagre_iUnion_of_pairwise_disjoint` (about 65 lines).

Proposed split if sent: 13a the Baire-category lemmas next to `IsMeagre` (`Mathlib/Topology/GDelta/Basic.lean`,
`Mathlib/Topology/Baire/BaireMeasurable.lean`); 13b `Cardinal.exists_injective_forall_mem` (set theory, alone);
13c the perfect set theorem for Borel maps (needs `SeparableRange`, a PR of its own before this one); 13d the
Kuratowski partition theorem and the continuity theorem, new file `Mathlib/Topology/Baire/KuratowskiPartition.lean`;
13e the `#X ≤ 𝔠` version.

Questions for reviewers (not decided here):
- `exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint` and `isMeagre_iUnion_of_exists_mem_subset` are
  proof internals and might be `private`; the core is stated without disjointness and might be useful elsewhere.
- Universe: the core and `Cardinal.exists_injective_forall_mem` keep the index type and the target in one universe
  `u`; a universe-polymorphic version needs `Cardinal.lift`.

## PR 14: few isometric subspaces in a finite-dimensional space (2026-11-22, drafted, not sent)

Library module `FormalConjecturesForMathlib/Analysis/Normed/Module/SeparatedFamily.lean` (409 lines, 10 theorems),
imports `Mathlib.Topology.MetricSpace.HausdorffDimension` and `Mathlib.LinearAlgebra.FreeModule.Finite.Matrix`
only (`#min_imports` on a copy without `module`; it reported only the first, the second is needed for
`Module.finrank_linearMap` under the module system; five imports were redundant). `#lint` clean, standard axioms.
Checked on 2026-11-22 against Mathlib master (GitHub code and PR search for "linearIsometry_of_separated",
"Banach-Mazur compactum", "exists_isCompl_span_image_basis", "AntilipschitzOnWith", "dimH_le_finrank"): nothing;
Mathlib has `AntilipschitzWith.le_dimH_image` (global antilipschitz maps), `Submodule.projection` with
`projection_apply_of_mem_left/right`, and `Real.dimH_univ_eq_finrank`, but no graph description of complements and
no dimension count for families of subspaces. Client: Problem 41 of the Scottish Book (`Funktor/ScottishBook41.lean`,
main statement and the variants `finite_dimensional`, `k_dimensional`; Grünbaum 1958, Bessaga 1958).

Statement: let `F t`, for `t` in a set `S ⊆ ℝᵈ` with nonempty interior, be `k`-dimensional real normed spaces such
that every linear map `T : F s → F t` with `‖x‖ ≤ ‖T x‖ ≤ μ ‖x‖` has `c · dist s t ≤ μ − 1`. If
`d > k · (dim E − k)`, then `E` does not contain isometric copies of all `F t`.

| Part | Declarations | Generality |
|---|---|---|
| Complements from a basis | `Submodule.exists_isCompl_span_image_basis` | any module over a division ring |
| Graph charts | `Submodule.projection_apply_eq_add_of_mem`, `Submodule.projection_apply_sub_self_of_mem` | any module over a ring; `V`, `V'`, `U` complements of `W` |
| Almost isometries | `LinearIsometry.exists_linearMap_bounds_of_norm_sub_le`, `NormedSpace.le_mul_of_forall_le_sub_one` | real seminormed spaces (target of the isometry normed) |
| Hausdorff dimension | `dimH_le_dimH_image_of_dist_le_mul` | metric spaces; `dist a b ≤ K · dist (f a) (f b)` on `s` only |
| The theorems | `NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt`, `NormedSpace.not_forall_nonempty_linearIsometry_of_separated` | finite-dimensional real normed `E` |
| Unused | `Submodule.exists_hyperplane_chart` | hyperplanes of `ℝⁿ⁺¹` as graphs with coefficients `|a j| ≤ 1`; no client in the repository |

The 204-line proof of `not_forall_nonempty_linearIsometry_of_separated_of_lt` was split: the graph
description of a complement (`P u = u + A u` on `U`) and the transfer identity `P' v − v = A' (π v) − A (π v)` are
statements about `Submodule.projection` alone; the construction of a `(1 ± ε)`-isomorphism from two isometries and
a nearby projection, the real inequality `(1 + ε)/(1 − ε) − 1 ≤ 4ε` packaged with the separation hypothesis, and
the inverse-Lipschitz bound on Hausdorff dimension are separate theorems. Main proof now about 95 lines (charts,
pieces, union); the file 383 → 409 lines with five new statements.

Proposed split if sent: 14a the graph lemmas next to `Submodule.projection` (`Mathlib/LinearAlgebra/Projection.lean`)
and `exists_isCompl_span_image_basis` (`Mathlib/LinearAlgebra/Basis/...`); 14b `dimH_le_dimH_image_of_dist_le_mul`
(`Mathlib/Topology/MetricSpace/HausdorffDimension.lean`, perhaps as an `AntilipschitzOnWith`-style statement);
14c the almost-isometry lemmas and the theorems, new file `Mathlib/Analysis/Normed/Module/SeparatedFamily.lean`.

Questions for reviewers (not decided here):
- `exists_hyperplane_chart` has no client after the general `_of_lt` version replaced the hyperplane argument; drop
  it or send it with 14a.
- `NormedSpace.le_mul_of_forall_le_sub_one` is a proof internal with the constant `4 / c + 4` fixed; it might be
  `private`.
- `dimH_le_dimH_image_of_dist_le_mul` could take `K : ℝ` with `0 ≤ K`, or be phrased through a new
  `AntilipschitzOnWith`.

## PR 15: invariant finitely additive extensions of outer measures (2026-11-22, drafted, not sent)

Library module `FormalConjecturesForMathlib/MeasureTheory/OuterMeasure/InvariantExtension.lean` (425 lines, 16
theorems and 2 definitions; was 316 lines, 1 theorem), imports `FormalConjecturesForMathlib.GroupTheory.InvariantMean`
and `Mathlib.MeasureTheory.Integral.Bochner.Set`. `#lint` clean (113 errors in the library, all older), standard
axioms (also for the clients). Checked on 2026-11-22 against Mathlib master (GitHub code search for
"LeftInvariantMean", "Banach measure", "invariant mean amenable", "finitely additive measure"): Mathlib has no
invariant means and no amenability; `Counterexamples/Phillips.lean` has bounded finitely additive measures on `ℕ`
(`BoundedAdditiveMeasure`), not extensions of a measure. Hahn–Banach in the needed form is
`exists_extension_of_le_sublinear`. Client: Problem 169 of the Scottish Book (`Funktor/ScottishBook169.lean`, main
statement and the variant `hausdorff`; Banach 1923, von Neumann 1929).

Statement: a group `G` with a left-invariant mean acts on `X` by permutations preserving an outer measure `μ`. Then
some `G`-invariant, finitely additive `ν : Set X → ℝ≥0∞` agrees with `μ` on the Carathéodory-measurable sets.
No σ-finiteness.

| Part | Declarations | Generality |
|---|---|---|
| Action and Carathéodory sets | `OuterMeasure.isCaratheodory_preimage_of_forall_image_eq`, `OuterMeasure.apply_symm_image_of_forall_image_eq`, `OuterMeasure.measurePreserving_toMeasure` | any outer measure; any `σ : Equiv.Perm X`, resp. `σ : X ≃ᵐ X` and any `m ≤ μ.caratheodory` |
| Function space | `boundedFiniteSupport` (submodule), `exists_le_indicator_of_mem_boundedFiniteSupport`, `comp_mem_boundedFiniteSupport`, `indicator_one_mem_boundedFiniteSupport`, `integrable_indicator_const` | any measure |
| Upper integral | `upperIntegral`, `upperIntegral_le`, `le_upperIntegral`, `upperIntegral_add_le`, `upperIntegral_smul_le`, `upperIntegral_smul` | any measure; lemmas on `boundedFiniteSupport ν` |
| Hahn–Banach step | `exists_linearMap_boundedFiniteSupport`, `abs_apply_le_of_forall_le_integral` | any measure |
| Averaging step | `exists_invariant_addMonoidHom_boundedFiniteSupport` | any group with a left-invariant mean acting by measure-preserving permutations |
| The theorem | `OuterMeasure.exists_invariant_additive_extension` | as above |

The 272-line proof was split along Banach's argument: the function space and the upper integral
became a submodule and a definition with their own lemmas (they were local `let`s with `have`s inside the proof), the
Hahn–Banach extension and the averaging are separate theorems stated for an arbitrary measure (the averaging returns
an additive, positive, invariant `M : boundedFiniteSupport ν →+ ℝ` that agrees with the integral), and the main proof
keeps only the passage from the outer measure to `μ.toMeasure` and from `M` to set functions (87 lines, the averaging
theorem 65). The invariance in the averaging theorem is stated as `f'.1 = f.1 ∘ ρ g → M f' = M f`, so no membership
proofs appear in the statement.

Proposed split if sent (needs invariant means first; `LeftInvariantMean` is our own structure in
`FormalConjecturesForMathlib/GroupTheory/InvariantMean.lean`, which would be its own PR): 15a the three lemmas about
permutations preserving an outer measure (`Mathlib/MeasureTheory/OuterMeasure/Caratheodory.lean`); 15b `boundedFiniteSupport` and `upperIntegral` with the Hahn–Banach
step (new file `Mathlib/MeasureTheory/Integral/UpperIntegral.lean`); 15c the averaging step and the theorem.

Questions for reviewers (not decided here):
- names: `boundedFiniteSupport` might be `Measure.boundedFinSuppFun` or a `Submodule` in the `MeasureTheory.Lp`
  style; `upperIntegral` is real-valued and defined through majorants, unlike the `ℝ≥0∞`-valued `lintegral`, so a name
  such as `upperIntegralReal` may be clearer;
- `integrable_indicator_const` duplicates the content of `integrable_indicator_iff` + `integrableOn_const` and may be
  better inlined;
- the averaging step could return a linear map rather than `→+` (the mean is also `ℝ`-homogeneous), at the cost of a
  `map_smul'` proof.

## PR 16 (preparation): one step of the Oxtoby–Ulam type construction (2026-11-22, not sent)

Library module `FormalConjecturesForMathlib/MeasureTheory/Measure/OxtobyUlam/Step.lean` (481 lines, 21 theorems;
was 449 lines, 15 theorems), part of the 12-file development `OxtobyUlam/` (about 3300 lines) that ends in
`exists_homeomorph_absolutelyContinuous_cube` and its version on `ℝⁿ` in `Euclid.lean` (a homeomorphism making a
finite atomless measure of full support mutually absolutely continuous with Lebesgue measure; weaker than the
Oxtoby–Ulam theorem, see the module docstring of `Euclid.lean`). Clients: Problems 139 and 170 of the Scottish Book
(`Funktor/ScottishBook139Main.lean`, `Funktor/ScottishBook170Main.lean`). Checked on 2026-11-22 against Mathlib
master (GitHub code search for "Oxtoby Ulam", "OxtobyUlam", "homeomorphic measures cube"; PR search "Oxtoby"):
nothing. `#lint` clean (113 errors in the library, all older), standard axioms for every new theorem, for
`Inv.step` and for both clients.

The 256-line proof of `Inv.step` was split into six theorems; the proof of `Inv.step` is now about
140 lines and keeps only the bookkeeping of the invariant (masses `A`, `Bv`, the target share `α`, the glued map and
the five fields of `Inv` at level `K + 1`):

| Declaration | Content | Generality |
|---|---|---|
| `Valid.exists_succ_null_walls` | cuts of level `K` in the middle third with walls null for `ρ` seen through `χ`; lower cuts unchanged | any finite measure, any homeomorphism |
| `measureReal_image_box_cons_add` | the two children of a box with a null wall share its mass | any finite measure |
| `measureReal_inter_le_add_inter_ge` | a closed set `B` is split by `f ≤ g` and `g ≤ f`; if `f = g` is null on `B`, the parts share the mass | any topological measurable space with `OpensMeasurableSpace`, any finite measure, continuous `f g : X → ℝ` |
| `exists_splitData_box` | `exists_cut` restated for the box of a word | atomless finite measure null on the boundary of the box |
| `glue_preimage_box_cons` | the glued map pulls the two children and the wall back to the two sides of the local graph and to the graph | any family `g` fixing the complements of the open boxes |
| `ratio_step_children` | the arithmetic of one step for both children (from `ratio_step`) | real numbers |

Only `measureReal_inter_le_add_inter_ge` is a candidate for Mathlib on its own (next to `measureReal_union_add_inter₀`
in `Mathlib/MeasureTheory/Measure/Real.lean`); the rest is specific to the construction. The whole development would
be a series of its own (boxes and cuts, the approximate cut `Cut.lean`, gluing, the limit), and only after the
remaining long proofs (`exists_cut`, 232 lines, next) are split.

### PR 16 (preparation, continued): the approximate cut `Cut.lean` (2026-11-22, not sent)

`FormalConjecturesForMathlib/MeasureTheory/Measure/OxtobyUlam/Cut.lean`: 680 lines (was 581), 15 new theorems and
two definitions. The 232-line proof of `exists_cut` is now about 115 lines; its type is unchanged. What it keeps is the
choice of the constants (`z`, `ε₀`, `η`, the generic direction `v`), the distribution function `F` of the core
`{κ = 1}` and its values at the two ends of the sweep, and the intermediate value step.

| Declaration | Content | Generality |
|---|---|---|
| `abs_dotProduct_le_of_forall_ne` | `v i = 0`, `|v j| ≤ r`, `x` in the slab off `i` give `|v ⬝ᵥ x| ≤ r * ∑ j, (|lo j| + |hi j|)` | any `n` |
| `measureReal_inter_kappa_lt_one_le` | the collar `B ∩ {κ < 1}` has at most the mass of the `2n` strips of width `δ` along the faces | any set `B`, any finite measure |
| `exists_mem_measure_eq_zero_of_pairwise_disjoint` | among pairwise disjoint measurable sets `G t`, `t ∈ ℝ`, every nonempty open set of indices contains a `t` with `G t` null | any s-finite measure on any measurable space |
| `exists_mem_Ioo_measure_eq_zero_of_pairwise_disjoint` | the same in `(a, b)` near `t₀ ∈ [a, b]`, with `F t` within `ε` of `F t₀` for `F` continuous at `t₀` | as above |
| `cutFun` (definition) and `continuous_cutFun`, `cutFun_update`, `cutFun_of_kappa_eq_zero`, `cutFun_of_kappa_eq_one`, `cutFun_mem_Ioo` | the graph `c + κ x * (t - v ⬝ᵥ x - c)` | specific |
| `measurableSet_cutGraph`, `pairwise_disjoint_cutGraph`, `inter_eq_cutFun_subset` | the graphs over the support of `κ` are measurable and disjoint in `t`; off the support the graph lies outside the open box | specific |
| `measureReal_le_measureReal_le_cutFun`, `measureReal_le_cutFun_le` | the region below the graph contains the half-space on `{κ = 1}` and exceeds it at most by the collar | specific |
| `cutData` (definition), `cutData_homeo_eq_self` | the `SplitData` of a cut and the identity off the open box | specific |

`exists_good_cut` in `Step.lean` now uses `exists_mem_measure_eq_zero_of_pairwise_disjoint` (its own five-line copy of
the argument is gone). Checked on 2026-11-22 against Mathlib master (GitHub code search for
`countable_meas_pos_of_disjoint_iUnion`, `dense_compl ℝ`, `exists_mem_measure_eq_zero`): the same argument appears
inline in `exists_null_frontier_thickening` (`Mathlib/MeasureTheory/Measure/Portmanteau.lean`, through the volume of
`Ioo a b` instead of density of the complement), and Mathlib has no general statement. So
`exists_mem_measure_eq_zero_of_pairwise_disjoint` is a small standalone candidate for
`Mathlib/MeasureTheory/Measure/Typeclasses/SFinite.lean`, next to `countable_meas_pos_of_disjoint_iUnion`, and
`exists_null_frontier_thickening` could then be a two-line corollary. The other declarations are specific to the
construction. Build `--wfail` of `Cut`, `Step` and the clients 139 (`Main`, `Sequence`, `CompactGroup`) and 170, standard
axioms for every new theorem, `exists_cut`, `exists_good_cut` and both clients, `#lint` 113 older errors only.
Remaining long proofs in `OxtobyUlam/`: the next one to split is the longest one left after `Cut`.

## PR 17 (preparation): Kuhn simplices and the pseudomanifold lemma (2026-11-22, not sent)

First part of the Tucker / Borsuk–Ulam series (see "Tucker's lemma and the Borsuk–Ulam theorem" above):
`FormalConjecturesForMathlib/Combinatorics/Tucker/Kuhn.lean`, 815 lines (was 737), 40 lemmas (was 23). Clients:
`Tucker/Labels`, `Tucker/Lemma`, `Topology/BorsukUlam`, `MeasureTheory/Measure/HamSandwich` and Problem 123 of the
Scottish Book (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`). Checked on 2026-11-22 against
Mathlib master (GitHub code search and PR search for "Tucker", "Borsuk Ulam", "Freudenthal triangulation",
"Kuhn simplex"): no Tucker lemma, no Borsuk–Ulam theorem, no Kuhn or Freudenthal triangulation (the "Tucker" hits
are unrelated files).

The two longest proofs of the file were split; statements are unchanged except that `cofacets_flat`
lost its unused hypothesis `j ∈ I`.

| Declaration | Content | Generality |
|---|---|---|
| `card_filter_lt_eq_sz_sub` | for `u ≤ w ≤ u + 1` the number of coordinates with `u i < w i` is `S w - S u`; now also proves `sz_hi_eq` | any `u w : Fin n → ℤ` |
| `le_add_single`, `add_single_le`, `add_single_injective` | `u ≤ u + eᵢ`; `u + eᵢ ≤ w` when `u ≤ w`, `u i < w i`; `i ↦ u + eᵢ` is injective | any `u w` |
| `exists_eq_add_single` | a point between `u` and `w ≤ u + 1` of size `S u + 1` is `u + eᵢ` with `u i < w i` | any `u p w` |
| `IsKSimplex.exists_missing_sz` | a simplex with as many points as spread coordinates misses exactly one size strictly between its ends | any Kuhn simplex |
| `IsKSimplex.lo_le_of_insert`, `IsKSimplex.le_hi_of_insert` | a new point agreeing with the simplex on its constant coordinates lies between `lo` and `hi` | any Kuhn simplex |
| `IsKSimplex.sz_eq_of_insert` | such a point has the missing size | any Kuhn simplex |
| `IsKSimplex.isKSimplex_insert_add_single` | `u + eᵢ` extends the simplex when `u`, `w` have the sizes around the missing one and `u i < w i` | any Kuhn simplex |
| `IsKSimplex.lo_sub_single_notMem`, `IsKSimplex.hi_add_single_notMem` | `lo - eⱼ`, `hi + eⱼ` are not in the simplex | any Kuhn simplex |
| `IsKSimplex.isKSimplex_insert_lo_sub_single`, `IsKSimplex.isKSimplex_insert_hi_add_single` | `lo - eⱼ` and `hi + eⱼ` extend the simplex when `j` is a constant coordinate | any Kuhn simplex |
| `IsKSimplex.eq_lo_sub_single_of_insert`, `IsKSimplex.eq_hi_add_single_of_insert` | a new point below `lo` (above `hi`) agreeing with the simplex on its other constant coordinates is `lo - eⱼ` (`hi + eⱼ`) | any Kuhn simplex |
| `IsKSimplex.mem_of_insert_of_le_of_le` | a simplex with `d + 1` points contains every point between its ends that extends it | any Kuhn simplex |

Proof lengths: `card_cofacets_full` 179 → about 60 lines, `cofacets_flat` 134 → about 30 lines (both now only
bookkeeping: the box gives the agreement on constant coordinates, the lemmas above give the rest). Build `--wfail` of
`Kuhn`, `Lemma`, `BorsukUlam`, `HamSandwich` and both files of Problem 123; standard axioms for every new lemma, for
`card_cofacets` and for `scottish_book_123`; `#lint in Tucker` clean; no line over 100 characters. Still to split before a PR: `card_cofacets` (120 lines; the box membership of `lo - eⱼ`
and `hi + eⱼ` and the facet condition can become general lemmas about `box`) and `degree_eq` in `Lemma.lean`
(171 lines). Names (`IsKSimplex` → `IsKuhnSimplex`?) and namespaces as in the earlier internal review.

## PR 17 (preparation, continued): pseudomanifold lemma and degrees in the Tucker graph (2026-11-22, not sent)

The two remaining long proofs of the Tucker series were split; statements are unchanged.

`Tucker/Kuhn.lean` (815 → 848 lines, 40 → 48 lemmas): `card_cofacets` 120 → 14 lines.

| Declaration | Content | Generality |
|---|---|---|
| `sub_single_mem_box_iff`, `add_single_mem_box_iff` | for `x` in the box and a box direction `j`: `x - eⱼ` (`x + eⱼ`) is in the box iff `a j < x j` (`x j < b j`) | any box point |
| `IsKSimplex.forall_apply_eq_iff` | a coordinate is constant `c` on the simplex iff `lo i = c` and `hi i = c` | any Kuhn simplex |
| `IsKSimplex.spread_subset` | the spread coordinates of a simplex in a box are box directions | any Kuhn simplex |
| `IsKSimplex.not_exists_const_of_spread_eq` | if every box direction is spread, the simplex lies in no facet | any Kuhn simplex |
| `IsKSimplex.exists_flat_of_card` | if all box directions but one are spread, the remaining one is constant | any Kuhn simplex |
| `IsKSimplex.exists_const_iff_of_flat` | in the flat case, lying in a facet means the constant direction is at an end | any Kuhn simplex |
| `IsKSimplex.card_cofacets_flat` | flat case counted: `1` at an end of `[a j, b j]`, `2` otherwise | any Kuhn simplex |

`Tucker/Lemma.lean` (541 → 568 lines, 21 → 29 lemmas): `degree_eq` 171 → 67 lines.

| Declaration | Content | Generality |
|---|---|---|
| `card_adj` | the degree of a simplex is the number of up-, down- and antipodal neighbours (the three sets are disjoint by cardinality) | any labelling |
| `consistent_image_lab` | without complementary labels, the labels of a happy simplex form a consistent set | any labelling |
| `IsKSimplex.one_le_card_sgnSet` | a Kuhn simplex other than `{0}` has a nonempty sign set | any Kuhn simplex |
| `forall_notMem_of_consistent` | a label of a consistent `L ⊇ S` outside `S` has neither sign in `S` | any `S ⊆ L` |
| `Finset.image_erase_of_injOn` | `f '' (s.erase v) = (f '' s).erase (f v)` for `f` injective on `s` (Mathlib's `Finset.image_erase` needs global injectivity) | any `f`, `s` |
| `Finset.filter_erase_image_superset_eq_empty` | if `#s ≤ #A`, no point of `s` can be dropped keeping `A ⊆ f '' (s.erase v)` | any `f`, `s`, `A` |
| `Finset.filter_erase_image_superset_eq_of_injOn` | for `f` injective on `s`, `A ⊆ f '' s`, `#s ≥ 2`: the droppable points are those with `f v ∉ A` | any `f`, `s`, `A` |
| `Finset.filter_erase_image_superset_eq_of_image_eq` | when `f '' s = A`: the droppable points are those sharing their value with another point | any `f`, `s`, `A` |

The `Finset` lemmas are small independent candidates (with `Finset.card_filter_notMem_eq_one` and
`Finset.card_filter_exists_ne_eq_eq_two` from `Labels.lean`). Build `--wfail` of `Kuhn`, `Labels`, `Lemma`,
`BorsukUlam`, `HamSandwich` and both files of Problem 123; standard axioms for all 16 new lemmas, `card_cofacets`,
`degree_eq`, `tucker`, `scottish_book_123` and `scottish_book_123.variants.three`; `#lint in Tucker` and
`#lint in Finset` clean; no new line over 100 characters. With this, no proof in
`Combinatorics/Tucker/` is longer than about 70 lines; the longest proof of the series is now
`exists_zero_of_odd_on_boundary` in `Topology/BorsukUlam.lean` (about 95 lines). Still open before a PR: names (`IsKSimplex` → `IsKuhnSimplex`?) and
namespaces as in the earlier internal review.

**Correction.** `#lint in Tucker` and `#lint in Finset` above checked 0 declarations: `#lint in X`
takes a *module* prefix, not a namespace. Rerun as `#lint in FormalConjecturesForMathlib.Combinatorics.Tucker`:
0 errors in 113 declarations.

## PR 18 (preparation): packing boxes into cubes (2026-11-22, not sent)

Client: Problem 10.1 (`Funktor/ScottishBook10_1.lean`). `Geometry/BoxPacking/Cubes.lean` (352 → 390 lines):
`cubePacking_succ` 171 → about 80 lines; statements of `cubePacking_succ`, `exists_cubePacking` and `exists_cube`
are unchanged.

| Declaration | Content | Generality |
|---|---|---|
| `ENNReal.tsum_tsum_ite_eq` | `∑' j, ∑' n, (if c n = j then f n else 0) = ∑' n, f n` | any `f : α → ℝ≥0∞`, `c : α → β` |
| `prod_tail_le` | a box in `ℝᵏ⁺¹` with first side `> s 2⁻⁽ʲ⁺¹⁾` has cross section of volume `≤ (2ʲ⁺¹/s) ·` its volume | any box with nonnegative sides |
| `tsum_ofReal_ite_unpair` | pieces `Nat.pair j b`, `b < N j`, of size `h j` have total size `∑ N j · h j` | any `N`, `h` |
| `tsum_layers_le` | `N j ≤ A (2ʲ⁺¹/s) W j + B + 1`, `∑ W ≤ V` ⇒ `∑ N j · s 2⁻ʲ ≤ 2AV + 2(B+1)s` | any sequences |
| `disjoint_box_cons` | boxes in `ℝᵏ⁺¹` are disjoint if their first sides or their cross sections are | any boxes |
| `crossSection`, `crossSection_of_pos`, `crossSection_mem_Icc` | cross sections of the boxes in dyadic class `j` of the first side | any family of boxes |
| `exists_tsum_crossSection_le` | class volumes `W j` with `∑ W ≤ V` and cross sections of class `j` of volume `≤ (2ʲ⁺¹/s) W j` | any family of boxes |

Mathlib master has `ENNReal.tsum_fiberwise` (fibres as subtypes) and, since 2026-10, a general `tsum_fiberwise` in
`Topology/Algebra/InfiniteSum/Order.lean`; `ENNReal.tsum_tsum_ite_eq` is the `if`-form and could be derived from
it in a PR. No box or cube packing in Mathlib (`gh search prs "box packing"`: nothing). Build `--wfail` of
`Cubes` and `Funktor.ScottishBook10_1`; standard axioms for all new declarations, `cubePacking_succ`,
`exists_cube`; `#lint in FormalConjecturesForMathlib.Geometry.BoxPacking`: 0 errors in 35 declarations. Longest proof of the file now: `cubePacking_succ` (about 80 lines, mostly the final assembly).

## PR 19 (preparation): nonlinear interpolation of Marcinkiewicz type (2026-11-22, not sent)

Client: Problem 87 (`Funktor/ScottishBook87.lean`). `MeasureTheory/Function/NonlinearInterpolation/Basic.lean`
(255 → 318 lines): `exists_eLpNorm_le_of_lipschitz_uniform` 135 → about 25 lines; statements of
`exists_eLpNorm_le_of_lipschitz_uniform` and `exists_eLpNorm_le_of_lipschitz` are unchanged. The long proof had
four local blocks (`hpt` with `h2'` and `h3`, `hint1`/`hint2`, `key`, `heq`), now separate declarations:

| Declaration | Content | Generality |
|---|---|---|
| `MeasureTheory.eLpNorm_eq_lintegral_ofReal_abs_rpow` | `‖f‖_p = (∫ ofReal (|f| ^ p)) ^ (1/p)` for real `f` | any measure, `0 < p < ∞` |
| `lintegral_ofReal_abs_rpow_eq_mul` | `∫ |u| ^ g = c ^ g ∫ (‖u‖ / c) ^ g` | any measure, `c > 0`, any `g` |
| `interpConst`, `interpConst_ne_top` | the explicit constant `D` (before the `γ`-th root) | no hypotheses |
| `meas_large_mul_le` | large part of the distribution bound, weighted by `t ^ (g-1)`, as `L^β ∫ F₁` | finite measure |
| `meas_small_mul_le` | small part, as `∫ F₂`, zero for `α = ∞` | finite measure |
| `meas_lt_div_mul_le` | distribution bound of `‖U x‖ / (M_α + 2)` at every height `t > 0` | finite measure |
| `lintegral_large_add_small_eq` | both bounds integrated over `t > 0` (Tonelli, `lintegral_F₁`, `lintegral_F₂`) | s-finite measure |
| `lintegral_rpow_le` | `∫ |U x| ^ γ ≤ D ∫ |x| ^ γ` | finite measure |

Mathlib master has no Marcinkiewicz theorem (`docs/1000.yaml` points to `Carleson/RealInterpolation.lean` of the
Carleson project, which treats subadditive operators, not Lipschitz nonlinear ones; `gh search prs Marcinkiewicz`:
only a closed Marcinkiewicz–Zygmund WIP). For a PR, `eLpNorm_eq_lintegral_ofReal_abs_rpow` is the only
self-contained general lemma; the rest is a candidate only together with the whole nonlinear theorem (a separate
discussion with the Carleson authors about overlap with `RealInterpolation` would come first). Build `--wfail` of
`Basic`, `Lipschitz`, `Funktor.ScottishBook87`; standard axioms for all new declarations and both theorems;
`#lint in FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation`: 0 errors in 35 declarations. Longest proof of the file now: `lintegral_rpow_le` (about 40 lines, a three-step `calc`).

## PR 20 (preparation): the square does not have covering dimension ≤ 1 (2026-11-22, not sent)

No client in `Funktor/` (library result, imported only by `FormalConjecturesForMathlib.lean`; background for the
dimension-theory cluster in `blueprint/TEORIE.md`). `Topology/LebesgueCoveringDimensionSquare.lean` (256 → 295 lines):
`not_hasLebesgueCoveringDimensionLE_square_one` 131 → about 30 lines; statements of the main theorem,
`exists_eq_zero_of_square` (Poincaré–Miranda) and `no_cancel` unchanged.

| Declaration | Content |
|---|---|
| `unitInterval.abs_fst_sub_le_dist`, `abs_snd_sub_le_dist` | coordinates of `I × I` are 1-Lipschitz |
| `CoveringDimensionSquare.compl_nonempty`, `not_left_right`, `not_bottom_top` | a set of diameter `< 2/5` is not the square; two such intersecting sets do not meet both the left and the right side; one does not meet the bottom and the top |
| `vecFst`, `vecSnd` (+ `_mem`, `_of_left`, `_of_right`, `_of_bottom`, `_of_top`, `exists_left_of_vecFst_eq_neg_one`, `exists_right_of_vecFst_eq_one`) | the vector `(a V, b V)` attached to a set, and its values |
| `coverMap`, `continuous_coverMap`, `infDist_compl_mul_nonpos`, `infDist_compl_mul_nonneg` | `p ↦ ∑ V, infDist p Vᶜ • (a V, b V)` |
| `exists_coverMap_eq_zero` | Poincaré–Miranda conditions, hence a zero |
| `coverMap_ne_zero` | no zero at a point in one or two open sets of diameter `< 2/5` |

Mathlib master has neither Lebesgue covering dimension nor the Poincaré–Miranda theorem; the auxiliary namespace is
specific to this proof, so for a PR only the main theorem with `exists_eq_zero_of_square` is a candidate, after
Brouwer (PR 5). Build `--wfail` of the module; standard axioms for the main theorem and the new lemmas;
`#lint in FormalConjecturesForMathlib.Topology.LebesgueCoveringDimensionSquare`: 0 errors in 24 declarations. Longest proof of the file now: `exists_eq_zero_of_square` (about 60 lines).

## PR 21 (preparation): a weak local Mankiewicz theorem (2026-11-22, not sent)

Client: `Funktor/ScottishBook155Separable.lean` (Problem 155, Mori's theorem). In
`Analysis/Normed/Affine/LocalIsometry.lean` (559 → 604 lines) `exists_linearIsometryEquiv_of_isometricOn_ball`
128 → about 45 lines; its statement and that of `isometry_of_surjective_of_isometricOn` unchanged.

| Declaration | Content |
|---|---|
| `map_half_smul_of_map_midpoint`, `map_add_of_map_midpoint` | a map with `φ 0 = 0` preserving midpoints on `ball 0 ρ` halves vectors there and is additive when `u`, `v`, `u + v` lie in the ball |
| `exists_lt_two_pow_mul`, `norm_inv_two_pow_smul_lt` | `t < 2ⁿ ρ` for some `n`; then `‖2⁻ⁿ • v‖ < ρ` |
| `doublingExtension` (def) | `v ↦ 2ⁿ • φ (2⁻ⁿ • v)` for the least `n` with `‖v‖ < 2ⁿ ρ` |
| `two_pow_succ_smul_map_eq`, `two_pow_smul_map_eq_of_le`, `doublingExtension_eq`, `doublingExtension_of_norm_lt` | the value does not depend on `n`; it is `φ v` on the ball |
| `norm_doublingExtension`, `doublingExtension_add` | norm-preserving and additive on all of `E` |
| `exists_linearIsometry_eq_of_norm_lt` | **extension theorem**: additive, norm-preserving and halving on `ball 0 ρ` ⇒ agrees there with some `E →ₗᵢ[ℝ] F` |
| `surjective_of_ball_subset_range` | a real linear map whose range contains a ball around `0` is surjective |

Mathlib master: Mazur–Ulam (`IsometryEquiv.toRealLinearIsometryEquiv`) only for global surjective isometries;
`gh search code`/`prs` „Mankiewicz” give nothing. Candidates: the extension theorem (general, self-contained) and
`surjective_of_ball_subset_range` (Mathlib has the topological-module form `Submodule.eq_top_of_nonempty_interior'`;
a reviewer may prefer deriving it from there). Build `--wfail` of the module and of `Funktor.ScottishBook155Separable`;
standard axioms; `#lint in FormalConjecturesForMathlib.Analysis.Normed.Affine.LocalIsometry`: 0 errors in 39
declarations. Longest proof of the file now: `isometry_of_surjective_of_isometricOn`
(about 110 lines, two steps: Baire and connectedness; next split candidate).

**Mori's theorem split** (`b586d925`). `isometry_of_surjective_of_isometricOn` about 110 → about 10
lines, statement unchanged, via two theorems:

| Declaration | Content |
|---|---|
| `exists_isometricOn_ball_image_eq_ball` | in the `Metric` section, for complete metric spaces (`X` separable and nonempty): a surjection isometric on a ball around every point maps some ball isometrically onto the ball of the same radius around the image (Lindelöf and Baire) |
| `eq_affine_of_eqOn_ball` | real normed spaces: a map isometric on a ball around every point that agrees with `x ↦ U x₁ + L (x - x₁)` (`L : E ≃ₗᵢ[ℝ] F`) on one ball agrees with it everywhere (the agreement set is clopen) |

The first is a general candidate (no linear structure). Build `--wfail` of the module and of
`Funktor.ScottishBook155Separable`; standard axioms; `#lint`: 0 errors in 41 declarations.
Longest proof of the file now: `exists_isometricOn_ball_image_eq_ball` (about 60 lines).

## PR 22 (preparation): Arzelà–Ascoli for curves with prescribed image (2026-11-22, not sent)

Client: `Funktor/ScottishBook93.lean` (Problem 93, via `LipschitzCurve` and `ShortestCurve`). The two proofs repeated
the same Arzelà–Ascoli argument (about 45 lines each); now it is one theorem in a new module
`Topology/MetricSpace/LipschitzCurveLimit.lean` (120 lines, any metric space):

| Declaration | Content |
|---|---|
| `exists_subseq_tendsto_lipschitzWith_image_Icc_eq` | `K`-Lipschitz curves `p m` on `[0, 1]` inside a compact `S`, `ε m`-close to a closed `R` and passing `δ m`-close to every point of `R`, `ε m, δ m → 0` ⇒ a subsequence converges pointwise on `[0, 1]` to a `K`-Lipschitz `q` with `q '' [0, 1] = R` |

`BoundedVariationOn.exists_lipschitzWith_image_Icc_eq` 111 → about 20 lines (`S` = a closed thickening of `R`, proper
since `E` is finite-dimensional); `exists_continuousOn_image_Icc_eq_eVariationOn_le` 107 → about 60 lines (`S = R`,
`ε = δ = 0`; the pointwise convergence feeds lower semicontinuity of the variation). Statements unchanged;
`LipschitzCurve.lean` 571 → 483, `ShortestCurve.lean` 271 → 229 lines (with the new module: 842 → 832). Mathlib has
Arzelà–Ascoli for bounded continuous maps (`BoundedContinuousFunction.arzela_ascoli`), not this curve form; a
reviewer may ask for a `ContinuousMap`/`C(I, E)` statement instead of `ℝ → E` on `Icc 0 1`. Build `--wfail` of the
three modules and `Funktor.ScottishBook93`; standard axioms; `#lint`: 0 errors in each module.

## PR 23 (preparation): the separable test sets for the Kuratowski partition, cardinality ≤ continuum (2026-11-22, not sent)

Continuation of PR 13. Client: `Funktor/Open/P45/Baire.lean` (Problem 45) through
`isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum`. In `Topology/Baire/KuratowskiPartitionContinuum.lean`
`exists_isGδ_isSeparable_continuum_le_mk_image` 109 → about 55 lines (`732739a9`); statement unchanged.

| Declaration | Content |
|---|---|
| `Set.exists_countable_mem_forall_mem` | a point and an operation `f : α → ℕ → α` generate a countable set closed under `f` (the closure is the range of `List.foldr`) |
| `exists_mem_dist_lt_ne_of_isMeagre` | in a Baire pseudometric space, `u` open, `t` comeagre, fibres of `h` meagre on `u ∩ t`: arbitrarily close to every point of `u` lies a point of `u ∩ t` with a different value of `h` |
| `isNowhereDense_inter_preimage_singleton` | `S ⊆ B` dense, `h` continuous on `B` (values in a `T1Space`), every point of `S` has arbitrarily close points of `S` with a different value: the fibres of `h` on `B` are nowhere dense |

Mathlib's `not_isMeagre_of_isGδ_of_dense` replaces seven local lines. The first lemma is general (a reviewer may prefer
a statement about `Set.Countable` closures under countably many operations). Build `--wfail` of the module and of
`Funktor.Open.P45.Baire`, `ThreeHomomorphisms`, `NilpotentByCountable`; standard axioms; `#lint`: 0 errors in 11
declarations.

## PR 24 (preparation): Kulesza's space, the step from cones to `Ind E3 > 0` (2026-11-22, not sent)

Client: `Funktor/P127/Kulesza.lean` (Problem 127). In `Topology/MetricSpace/KuleszaSpace.lean`
`KuleszaSpace.not_clopenSeparated` 105 → about 40 lines (`ba1340fb`); statement unchanged.

| Declaration | Content |
|---|---|
| `List.exists_seq_forall_map_range` | from `P [a]` and `∀ q, P q → ∃ x, P (q ++ [x])`, a sequence `σ` with `σ 0 = a` all of whose initial segments satisfy `P` (dependent choice for lists) |
| `KuleszaSpace.isClosed_setOf_apply_zero_eq_apply_one_mem` | the sequences of `E3` starting with `a` and then a point of a closed set form a closed set |
| `KuleszaSpace.uncountablyFull_singletons`, `KuleszaSpace.coneIn_singletons` | the base of the induction: one-point lists of `S \ B` form an uncountably full set whose cone over `[a]` lies in any `W` containing the sequences `a, s, …` with `s ∈ S` |
| `KuleszaSpace.not_forall_coneIn` | the contradiction: if `E3` is the union of two disjoint open sets, no sequence outside `B` has cones over all its initial segments inside both |

`List.exists_seq_forall_map_range` is the general candidate. Build `--wfail` of the module and of
`Funktor.P127.Kulesza`; standard axioms; `#lint`: 0 errors in 59 declarations.

## PR 25 (preparation): the Banach–Mazur game for player I, shrinking II's moves (2026-11-22, not sent)

Client: `Funktor/ScottishBook43.lean` (Problem 43). In `Topology/Baire/BanachMazurGameOne.lean`
`BanachMazur.isMeagre_inter_of_isWinningOne` 105 → about 70 lines; statement unchanged. The four local
`have`s about the shrinking map (`sh_sub`, `sh_open`, `sh_ne`, `sh_dist`) and the inline argument that
two points of every shrunk move coincide are now a definition and five theorems.

| Declaration | Content |
|---|---|
| `BanachMazur.shrink k W` | the part of a nonempty `W` in the ball of radius `1 / (k + 1)` around a chosen point of `W`; `W` itself if `W` is empty |
| `BanachMazur.shrink_subset`, `BanachMazur.isOpen_shrink`, `BanachMazur.nonempty_shrink` | `shrink k W ⊆ W`, it is open if `W` is, nonempty if `W` is |
| `BanachMazur.dist_lt_of_mem_shrink` | two points of `shrink k W` are at distance `< 2 / (k + 1)` |
| `BanachMazur.eq_of_forall_mem_shrink` | two points lying in `shrink k (W k)` for every `k` coincide |

Build `--wfail` of the module and of `Funktor.ScottishBook43`; standard axioms; `#lint`: 0 errors in
13 declarations.

## PR 26 (preparation): absolutely continuous on lines implies a weak derivative, Fubini along a coordinate (2026-11-22, not sent)

Client: `Funktor/P14/Average.lean` (Problem 14). In
`MeasureTheory/Function/AbsolutelyContinuousOnLines/WeakDeriv.lean`
`MeasureTheory.AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg_succ` 105 → about 50 lines;
statement unchanged.

| Declaration | Content |
|---|---|
| `MeasureTheory.integral_eq_integral_integral_insertNth` | for integrable `F` on `ℝⁿ⁺¹`, `∫ x, F x = ∫ y, ∫ t, F (i.insertNth t y)` (Fubini along the `i`-th axis) |
| `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_neg_of_tsupport_subset` | `g` absolutely continuous on `[c, d]`, `ψ` of class `C¹` with `tsupport ψ ⊆ (c, d)`: `∫ g ψ' = -∫ g' ψ` over the whole line |
| `MeasureTheory.AbsolutelyContinuousOnLines.ae_absolutelyContinuousOnInterval_insertNth` | absolutely continuous on lines in `[0, 1]ⁿ⁺¹` gives absolute continuity on almost every line parallel to the `i`-th axis, on every `[c, d] ⊆ (0, 1)` |

The first two are general candidates (the local Mathlib, 21.08.2026, has neither; Mathlib's own
Fubini-along-a-coordinate argument is inlined in `TorusIntegral` and `DivergenceTheorem`). Build
`--wfail` of the module, `Funktor.P14.Average` and `Funktor.ScottishBook14`; standard axioms;
`#lint`: 0 errors in 8 declarations.

## PR 27 (preparation): countable sets of reals embed in preperfect sets, the limit step (2026-11-22, not sent)

Client: `Funktor/Open/P58/NotScattered.lean` (Problem 58). In `Topology/MetricSpace/CountableEmbedding.lean`
`Real.CountableEmbedding.exists_isEmbedding_of_cuts` 104 → about 55 lines; statement unchanged.

| Declaration | Content |
|---|---|
| `Real.CountableEmbedding.exists_not_iff_of_ne` | two different reals lie on different sides of some term of a dense sequence |
| `Real.CountableEmbedding.isOpen_setOf_agree` | if no cut point lies in `X`, the points of `X` agreeing with `x` to level `n` form an open set |
| `Real.CountableEmbedding.exists_setOf_agree_subset` | for dense cut points, the classes of `x` form a basis of its neighbourhoods |
| `Real.CountableEmbedding.exists_rad_lt`, `Real.CountableEmbedding.exists_forall_ge_apx_eq` | the radii tend to `0`; the approximating maps are eventually constant at every point |

## PR 28 (preparation): Kac's lacunary central limit theorem, the characteristic functions (2026-11-22, not sent)

Client: `Probability/Lacunary/Law.lean` (Problem 161, `Funktor/ScottishBook161.lean`). In
`Probability/Lacunary/CharFun.lean` `Lacunary.tendsto_integral_exp` 104 → about 30 lines; statement unchanged.

| Declaration | Content |
|---|---|
| `Lacunary.norm_integral_exp_sub_le` | the quantitative estimate for one `n`: `‖∫₀¹ exp (i t S_n / √n) - e^{-t²/4}‖ ≤ (|t| m + 2|t|³)/√n + e^{t²/2} t² √n / (4n) + t² m / (4n)` for `m ≤ n`, `|t| ≤ √n` |
| `Lacunary.norm_integral_P_mul_sub_le` | the Riesz product against `e^{-Q/2} - e^{-t² |Ico m n| / (4n)}` has integral of norm `≤ e^{t²/2} t² √n / (4n)` |
| `Lacunary.abs_exp_card_sub_exp_le` | `|e^{-t² (n - m) / (4n)} - e^{-t²/4}| ≤ t² m / (4n)` |

For both: build `--wfail` of the modules and all clients (`Funktor.Open.P58.*`, `Lacunary.Law`,
`Funktor.ScottishBook161`, `FormalConjectures.ScottishBook.«58»`); standard axioms; `#lint`: 0 errors in 46
and 17 declarations.

## PR 29 (preparation): Fisher's three-generator construction for order automorphisms (2026-11-22, not sent)

Client: `Order/Hom/RealSchreier.lean` and `Topology/Order/UnitIntervalSchreier.lean` (Problem 111,
`Funktor/ScottishBook111.lean`). In `Order/Hom/FisherTrick.lean` `OrderIso.exists_forall_mem_closure`
102 → about 25 lines; statement unchanged. The cells and pieces of the construction became definitions
with their own API, so the proof is the algebra of the split plus one closure lemma.

| Declaration | Content |
|---|---|
| `OrderIso.fisherCell`, `OrderIso.fisherCell_subset`, `OrderIso.pairwise_disjoint_fisherCell` | the cells `T ^ i '' (S ^ j '' Z)`, contained in `T ^ i '' N` and pairwise disjoint |
| `OrderIso.fisherPiece` (`_of_mem`, `_of_notMem`), `OrderIso.supportedOn_fisherPiece` | the conjugates `T ^ i * (S ^ j * a i * S⁻ʲ) * T⁻ⁱ`, with the rows `i ∈ s` replaced by `1` |
| `OrderIso.fisherAut` (`_apply_of_mem`, `_apply_of_forall_notMem`), `OrderIso.supportedOn_fisherAut` | the glued automorphism without the rows `s`, supported on the other rows |
| `OrderIso.commute_fisherAut_singleton` | without the row `n` it commutes with `T ^ n * S * (T ^ n)⁻¹` |
| `OrderIso.conj_telescope_apply_of_mem_row`, `OrderIso.fisherAut_eq_conj_telescope_mul` | `fisherAut ∅ = T ^ n * telescope (a n) * (T ^ n)⁻¹ * fisherAut {n}` |
| `Subgroup.conj_pow_commutator_mem_closure` | in any group, `⁅T⁻ⁿ A Tⁿ, S⁆ ∈ closure {T, S, A}` |

Build `--wfail` of the module, `RealSchreier`, `UnitIntervalSchreier` and `Funktor.ScottishBook111`; standard
axioms; `#lint`: 0 errors in 24 declarations.

## PR 30 (preparation): compositum and descent in the Bertini argument (2026-11-22, not sent)

Client: `RingTheory/MvPolynomial/Bertini/` (`Pencil`, `Upper`, `Real`) and Problem 20.1
(`Funktor/Open/P20_1/Main.lean`, `RealMain.lean`). In `RingTheory/MvPolynomial/Bertini/Absolute.lean`
`Bertini.exists_compositum` 101 → about 45 lines and `Bertini.irreducible_map_of_algClosedIn_functionField`
103 → about 55 lines; statements unchanged.

| Declaration | Content |
|---|---|
| `IntermediateField.finrank_adjoin_simple_le_natDegree` | `[F⟮x⟯ : F] ≤ deg p` for any nonzero `p` over `F` with `p(x) = 0` |
| `IntermediateField.natDegree_minpoly_le_of_coeff_mem` | `deg minpoly_K x ≤ deg P` for nonzero `P` over `L` with coefficients in `K` and `P(x) = 0` |
| `Module.finrank_le_finrank_of_finrank_le_finrank` | towers `F ⊆ K₁ ⊆ L`, `F ⊆ K₂ ⊆ L`: `[K₂ : F] ≤ [L : K₁]` implies `[K₁ : F] ≤ [L : K₂]` |
| `AdjoinRoot.adjoin_root_adjoin_algebraMap_eq_top` | `M[X]/(f) = Q(root f)(η)` when `M = Q(η)` |
| `PowerBasis.lift_mem_adjoin_simple` | a power-basis lift sending the generator to `θ` lands in `Q(θ)` |
| `Bertini.lifts_map_of_coeff_mem` | a polynomial over `Ω[x']` with all coefficients in `K` comes from `K[x']` |
| `Bertini.exists_finiteDimensional_monic_factors` | a monic factorization over `Ω[x']` (`Ω / k` algebraic) is defined over `E[x']`, `E / k` finite |

The membership of `ψ c` in the subfield generated by `Q` and `E` now uses Mathlib's
`MvPolynomial.eval₂_mem` instead of an induction. Build `--wfail` of the module, `Bertini.Real`,
`Bertini.Upper`, `Funktor.Open.P20_1.Main` and `RealMain`; standard axioms (also for `P20_1.main`, `real`);
`#lint`: 0 errors in 11 declarations. None of the five general lemmas is in the
local Mathlib (`0df444a3`).

## PR 31 (preparation): the logistic conjugation in the Oxtoby–Ulam argument on `ℝⁿ` (2026-11-22, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Generic.lean` and Problems 139 and 170
(`Funktor/ScottishBook139Sequence.lean`, `ScottishBook139CompactGroup.lean`, `ScottishBook170Main.lean`).
In `MeasureTheory/Measure/OxtobyUlam/Euclid.lean` `OxtobyUlam.exists_homeomorph_equiv_volume_of_neZero`
100 → about 22 lines; statement unchanged. The duplicated block in
`exists_homeomorph_equiv_volume_of_homeomorph` is written once.

| Declaration | Content |
|---|---|
| `OxtobyUlam.conjCube` | `fromCube ∘ H₀ ∘ toCube` as a homeomorphism of `ℝⁿ`, for `H₀` fixing the complement of the open cube |
| `OxtobyUlam.preimage_conjCube`, `map_conjCube_apply` | preimages and push-forwards under the conjugate in terms of `H₀` and the logistic image |
| `OxtobyUlam.map_toCube_apply`, instance `NullSingletonClass (μ.map toCube)` | the logistic image of a measure |
| `OxtobyUlam.map_toCube_eq_zero_of_disjoint`, `map_toCube_Icc`, `posOnCube_map_toCube` | it lives on the open cube, has total mass `μ univ`, and is positive on open subsets of the cube |
| `OxtobyUlam.smul_volume_Icc_apply`, `isFiniteMeasure_smul_volume_Icc`, instance `NullSingletonClass` | `c • volume.restrict (Icc 0 1)` |
| `OxtobyUlam.posOnCube_smul_volume_Icc`, `smul_volume_Icc_eq_zero_of_disjoint`, `smul_volume_Icc_eq_zero_iff` | its positivity, vanishing off the open cube, and null sets |
| `OxtobyUlam.volume_Icc_zero_one_pi`, `volume_cubeIoo`, `volume_Icc_diff_cubeIoo`, `cubeIoo_subset_Icc` | the boundary of the unit cube is Lebesgue null |

Build `--wfail` of the module, `OxtobyUlam.Generic`, `Funktor.ScottishBook139Sequence`,
`ScottishBook139CompactGroup` and `ScottishBook170Main`; standard axioms (also for 139 `sequence` and 170);
`#lint`: 0 errors in 48 declarations.

## PR 32 (preparation): the matching extension step for `P(ℕ)/fin` (2026-11-22, not sent)

Client: `Funktor/P13/Rudin.lean` (Problem 13 under CH, `Funktor.ScottishBook13.scottish_book_13_automorphisms_CH`).
In `Order/BooleanAlgebra/PowersetNatModFinite.lean` `PowersetNatModFinite.match_insert` 99 → about 17 lines;
statement unchanged.

| Declaration | Content |
|---|---|
| `PowersetNatModFinite.idx`, `apply_idx`, `idx_lt_sum_add_one` | the least index of a pair in an enumeration `f`, and a bound for the indices of a list |
| `PowersetNatModFinite.Compat` | a level-`N` pattern gives each entry of a signed list lying in `range f` its sign |
| `PowersetNatModFinite.atomOff`, `atomOff_eq` | the part of a signed atom coming from entries outside `S`, all replaced by one set `z`, is `∅`, `z`, `zᶜ` or `univ` |
| `PowersetNatModFinite.finite_inter_atomOff_iff` | finiteness of `A ∩ x`, `A \ x`, `A` matching that of `B ∩ y`, `B \ y`, `B` transfers to `A ∩ atomOff S l x` and `B ∩ atomOff S l y` |
| `PowersetNatModFinite.setOf_forall_mem_eq_biUnion` | a signed atom of `insert (x, y) (range f)`, through either component, is a finite union over compatible patterns |

Build `--wfail` of the module, `Funktor.P13.Rudin` and `Funktor.ScottishBook13CH`; standard axioms (also for
`scottish_book_13_automorphisms_CH`); `#lint` by module: 0 errors in 68 declarations.

## PR 33 (preparation): the labelling step of the Borsuk–Ulam theorem (2026-11-22, not sent)

Clients: `MeasureTheory/Measure/HamSandwich.lean`, `Funktor/ScottishBook123General.lean`, `Funktor/ScottishBook123.lean`.
In `Topology/BorsukUlam.lean` `BorsukUlam.exists_zero_of_odd_on_boundary` 98 → about 27 lines; statement unchanged.
Builds on PR 17 (Tucker's lemma). Mathlib has neither Tucker's lemma nor the Borsuk–Ulam theorem.

| Declaration | Content |
|---|---|
| `BorsukUlam.signLabel` | the Tucker label of `v : Fin n → ℝ`: first coordinate of largest absolute value, with its sign |
| `BorsukUlam.apply_maxIdx_ne_zero`, `signLabel_neg` | the label is antipodal on nonzero vectors |
| `BorsukUlam.two_mul_le_dist_of_signLabel_eq_flipL` | two vectors of sup norm `≥ ε` with opposite labels are at sup distance `≥ 2ε` |
| `BorsukUlam.dist_scale_le` | points of `ℤⁿ` at sup distance `≤ 1` scale to points at sup distance `≤ 1 / m` |
| `BorsukUlam.abs_scale_eq_one` | boundary grid points scale to boundary points of the cube |

Build `--wfail` of the module, `HamSandwich`, `Funktor.ScottishBook123General` and `Funktor.ScottishBook123`;
standard axioms; `#lint` by module: 0 errors in 27 declarations.

## PR 34 (preparation): equidistribution on sets with null frontier (2026-11-22, not sent)

Client: `Funktor/ScottishBook152.lean` (twice, through `TorusWeyl.tendsto_freq`).
In `Analysis/Fourier/WeylTorus.lean` `TorusWeyl.tendsto_freq` 98 → 2 lines; statement unchanged. The Urysohn
sandwich is now proved once, for any normal space with a finite weakly regular measure, instead of for the
2-torus only. Mathlib has `IsOpen.measure_eq_biSup_integral_continuous` (compactly supported functions, locally
compact spaces) and `measure_interior_of_null_frontier`, `measure_closure_of_null_frontier` (now used here), but
not the sandwich below a measurable bound for normal spaces nor the equidistribution corollary.

| Declaration | Content |
|---|---|
| `MeasureTheory.card_filter_div_eq_inv_mul_sum_indicator` | visit frequency = Cesàro average of the indicator |
| `MeasureTheory.integrable_of_forall_mem_Icc_zero_one` | a continuous function with values in `[0, 1]` is integrable for a finite measure |
| `MeasureTheory.exists_continuous_le_indicator_lt_integral` | below `S.indicator 1`, a continuous function with integral `> r` for any `r < μ.real (interior S)` |
| `MeasureTheory.exists_continuous_indicator_le_integral_lt` | above `S.indicator 1`, a continuous function with integral `< r` for any `r > μ.real (closure S)` |
| `MeasureTheory.tendsto_card_filter_div_of_tendsto_avg` | averages of continuous functions converge to integrals ⇒ visit frequencies of sets with null frontier converge to their measure |
| `TorusWeyl.instWeaklyRegular…` | `μ2` is weakly regular (was a local `have`) |

Build `--wfail` of the module and `Funktor.ScottishBook152`; standard axioms (also for `scottish_book_152`);
`#lint` by module: 0 errors in 32 declarations.

## PR 35 (preparation): Zariski's lemma in the Bertini argument, generation and descent steps (2026-11-22, not sent)

Clients: `Bertini/Zariski.lean` (`finite_bad`), then `Bertini/Pencil.lean`, `Funktor.Open.P20_1.Main`, `RealMain`.
In `RingTheory/MvPolynomial/Bertini/Zariski.lean` `Bertini.key_step` 96 → ~14 lines; statement unchanged.
The proof had three parts written inline: membership of `w` in `F(z, u')`, transfer of algebraic independence,
and the descent from `K(z, u')` to `K(u')`. The first and last are now separate theorems; the descent step no
longer mentions `s₁, s₂, c` and holds for any `(z, v)` algebraically independent over an infinite field.

| Declaration | Content |
|---|---|
| `Bertini.mem_range_of_isAlgebraic_of_isAlgClosed` | over an algebraically closed `K`, an algebraic element of a field extension is in the image of `algebraMap` (Mathlib has only the whole-algebra form via `Algebra.IsIntegral`) |
| `Bertini.mem_of_add_smul_mem_right`, `mem_of_add_smul_mem_left` | a subfield containing `K`, `s₁ + c s₂` and `s₁ + c' s₂` (`c ≠ c'`) contains `s₂` and `s₁` |
| `Bertini.adjoin_range_fam_le` | such a subfield also containing `z` contains `K(z, s₂, s₁)` |
| `Bertini.mem_adjoin_algebraicClosure` | generation step: `Q` together with the elements algebraic over `K(u)` lies in `F(z, u')`, `F` the algebraic closure of any `E ⊇ K(u)` |
| `Bertini.mem_adjoin_simple_of_isAlgebraic` | descent step: `(z, v)` algebraically independent over infinite `K`, `w ∈ K(z, v)` algebraic over `K(v)` ⇒ `w ∈ K(v)` |

Build `--wfail` of the module, `Bertini.Pencil`, `Funktor.Open.P20_1.Main`, `RealMain`; standard axioms (also for
`Funktor.Open.P20_1.main`, `bounded`, `real`); `#lint` by module: 0 errors in 14 declarations.

## PR 36 (preparation): fragmentation in the simplicity of the circle homeomorphism group (2026-11-23, not sent)

Clients: `Circle/Main.lean` (`MainL.main`), then `Circle/Simple.lean` (`mem_closure_conj`) and
`Funktor.ScottishBook29Circle`. In `Topology/Homeomorph/Circle/Main.lean` `Frag.frag` 94 → ~25 lines; statement
unchanged. The proof checked by hand, inside one block, that the periodic extension of the cutoff fixes the
integers, is supported in a short window, and agrees with `h` up to the cutoff point, and then that `h * B⁻¹`
fixes `[0, h z₀] + ℤ`. Each of these is now a separate statement for an arbitrary window `(α, β)`, resp.
`(α, α + 1)`; the last one only needs two lifts that agree on `[α, z]` and no longer mentions the cutoff.

| Declaration | Content |
|---|---|
| `Frag.extFun_of_sub_kk_eq` | the periodic extension fixes every `x` with `x - kk α x = α` (the points `α + ℤ`) |
| `Frag.suppIn_ext_of_forall_le` | if `σ` fixes `(α, β)` from `S` on, its periodic extension is supported in `(α, S) + ℤ` |
| `Frag.ext_eq_of_le` | if `τ` agrees with `restr f` up to `z`, its periodic extension agrees with `f` on `[α, z]` |
| `Frag.suppIn_mul_inv_of_eqOn` | lifts `f`, `B` with `f α = α` and `B = f` on `[α, z]` ⇒ `f * B⁻¹` is supported in `(f z, α + 1) + ℤ` |

Build `--wfail` of the module, `Circle.Simple`, `Funktor.ScottishBook29Circle`; standard axioms (also for
`MainL.main`, `mem_closure_conj`, `scottish_book_29_circle`); `#lint` by module: 0 errors in 11 declarations.

## PR 37 (preparation): the two-vector step for orthogonal sequences adapted to a functional (2026-11-23, not sent)

Clients: `AdaptedOrthogonal.isAdaptedPair_adaptedPair`, hence `exists_orthogonal_seq` and Problem 154
(`Funktor.ScottishBook154`, both parts). In `Analysis/InnerProductSpace/AdaptedOrthogonal.lean`
`exists_isAdaptedPair` 94 → ~25 lines; statement unchanged. The proof chose the first vector `x` by cases inside the
main proof and then did the whole plane computation (coefficients of `r` and `s`, orthogonality, `x ∈ span {r, s}`)
in one block. The plane computation is now a statement about two orthogonal vectors only, without `V`, `W` or
density; the span argument is a separate statement about arbitrary coefficients.

| Declaration | Content |
|---|---|
| `Submodule.mem_sup_span_singleton_sub_starProjection` | `p ∈ W ⊔ span {p - W.starProjection p}` for any `p` |
| `AdaptedOrthogonal.exists_mem_orthogonal_mem_sup_span` | a nonzero `x ∈ V ∩ Wᗮ` with `p ∈ W ⊔ span {x}` |
| `AdaptedOrthogonal.mem_span_pair_of_inner_eq_zero` | `r = a₁x + b₁y ⟂ s = a₂x + b₂y`, `s ≠ 0`, `b₁ ≠ 0` ⇒ `x ∈ span {r, s}` |
| `AdaptedOrthogonal.exists_pair_of_quadratic` | the plane step: orthogonal nonzero `r, s ∈ span {x, y}`, `⟪f, r⟫ = 0`, `ℓ s = 0`, `x ∈ span {r, s}` |

Build `--wfail` of the module and `Funktor.ScottishBook154`; standard axioms (also for `exists_orthogonal_seq`,
`scottish_book_154_a`, `scottish_book_154_b`); `#lint` by module: 0 errors in 28 declarations.

## PR 38 (preparation): unicoherence from lifting to the circle (2026-11-23, not sent)

Clients: Problem 46 (`Funktor.ScottishBook46.scottish_book_46`, the unit sphere of a Banach space of dimension
at least three is unicoherent) and Problem 135 (`Funktor.ScottishBook135.unicoherent_of_lifts`). In
`Topology/Homotopy/SphereLift.lean` `isConnected_inter_of_lifts` 91 → ~23 lines. The hypothesis
`[MetricSpace Y]` is weakened to `[TopologicalSpace Y] [NormalSpace Y]`: the hand-made separating function
`infDist x C / (infDist x C + infDist x D)` (with its positivity and boundary-value lemmas) is replaced by
Mathlib's Urysohn lemma `exists_continuous_zero_one_of_isClosed`. The nonemptiness of `A ∩ B` comes from
Mathlib's `isPreconnected_closed_iff`, and the lifting argument is a separate statement.

| Declaration | Content |
|---|---|
| `SphereLift.continuous_ite_mem_of_eqOn_inter` | `A`, `B` closed, `A ∪ B = univ`, `φ = y` on `A ∩ B` ⇒ `x ↦ if x ∈ A then φ x else y` continuous |
| `SphereLift.nonempty_inter_of_union_eq_univ` | in a preconnected space two nonempty closed sets covering the space meet |
| `SphereLift.eq_of_lifts_of_exp_eq_one` | all maps to the circle lift, `A`, `B` closed preconnected covering ⇒ a continuous `ρ` with `exp (i ρ) = 1` on `A ∩ B` is constant there |

Build `--wfail` of the module and `Funktor.ScottishBook46`, `Funktor.ScottishBook123`, `Funktor.ScottishBook135`;
standard axioms (also for `scottish_book_46`, `unicoherent_of_lifts`); `#lint` by module: 0 errors in 37
declarations. For Mathlib the natural home is `Mathlib/Topology/Connected/` with the
lifting hypothesis phrased through `IsCoveringMap.liftPath`-style statements; to be discussed with reviewers.

## PR 39 (preparation): continuity of translation in measure on the real line (2026-11-23, not sent)

Client: Problem 24 (`Funktor.ScottishBook24.scottish_book_24`, through
`tendsto_volume_setOf_le_abs_sub_comp_add`). In `MeasureTheory/Function/TranslationInMeasure.lean` the main
proof 85 → ~40 lines. The general measure-theoretic step (large values have small measure) is now stated for
any a.e.-measurable function with values in a normed group on a null-measurable set of finite measure, indexed
by a real threshold; the covering argument works for an arbitrary map `σ : X → X`, not only translations.
Mathlib has no lemma of the form `μ {x ∈ s | M < ‖f x‖} → 0` (searched `Mathlib/MeasureTheory`,
`Mathlib/Probability` for `tendsto_measure_*atTop`); the nearest are Markov-type bounds that need integrability.

| Declaration | Content |
|---|---|
| `MeasureTheory.tendsto_measure_setOf_lt_norm_atTop` | `f` a.e.-measurable, `μ s < ∞` ⇒ `μ {x ∈ s | M < ‖f x‖} → 0` as `M → ∞` (`M : ℝ`) |
| `MeasureTheory.exists_lt_mem_Ico_add_mul_of_mem_Icc` | `x ∈ [a, b]`, `δ > 0` ⇒ `x ∈ [a + kδ, a + (k+1)δ)` for some `k < ⌈(b - a)/δ⌉₊ + 1` |
| `MeasureTheory.setOf_le_abs_sub_comp_subset` | `σ` maps `S` into `C`, `δ ≤ ε` ⇒ `{t ∈ S | ε ≤ |g (σ t) - g t|}` is covered by the large values of `g` at `t`, at `σ t`, and by `σ ⁻¹' A k ∆ A k` for the cell preimages `A k` |

Build `--wfail` of the module and `Funktor.ScottishBook24`; standard axioms (also for `scottish_book_24`);
`#lint` by module: 0 errors in 6 declarations. For Mathlib the first lemma belongs
next to `tendsto_measure_iInter_atTop` (`Mathlib/MeasureTheory/Measure/MeasureSpace.lean`) or in
`Mathlib/MeasureTheory/Function/ConvergenceInMeasure.lean`; the main theorem is a special case of continuity
of translation in measure on locally compact groups, which reviewers may prefer in that generality.

## PR 40 (preparation): limsup and liminf along a.e.-generic sequences (2026-11-23, not sent)

Client: Problem 162 (`Funktor.ScottishBook162.scottish_book_162_banach` and `_banach_lebesgue`, through
`Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf`). In `Dynamics/Ergodic/NatMulPeriodic.lean` the
main proof 84 → ~25 lines. The passage from two statements about sets of values to limsup and liminf no longer
mentions `n x`: it is stated for any measure `μ` (where the essential bounds are taken), any measure `ν` (where
"almost every `x`" is taken), any filter `l` and any family of sequences `u : γ → ι → α`. Hypotheses: every
measurable `S ⊆ ℝ` with `μ (g ⁻¹' S) = 0` is eventually avoided by `g (u x ·)` for `ν`-a.e. `x`, and every
measurable `S` with `μ (g ⁻¹' S) ≠ 0` is visited frequently. No measurability of `g` is needed in the general
lemmas. The Banach theorem is then the instance `μ = volume|[0,1]`, `ν = volume`, `u x n = n x`.
Mathlib has no lemma relating `limsup` along a sequence to `essSup` (searched `Mathlib/MeasureTheory` for
theorems mentioning both).

| Declaration | Content |
|---|---|
| `MeasureTheory.ae_limsup_le_essSup_of_eventually_notMem` | null value sets eventually avoided ⇒ a.e. `limsup g (u x i) ≤ ess sup g` |
| `MeasureTheory.ae_essInf_le_liminf_of_eventually_notMem` | dual: a.e. `ess inf g ≤ liminf g (u x i)` |
| `MeasureTheory.ae_essSup_le_limsup_of_frequently_mem` | positive value sets visited frequently ⇒ a.e. `ess sup g ≤ limsup` (rationals `q`, sets `Ioi q`) |
| `MeasureTheory.ae_liminf_le_essInf_of_frequently_mem` | dual, sets `Iio q` |
| `MeasureTheory.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_forall_measurableSet` | the four combined |

Build `--wfail` of the module and `Funktor.ScottishBook162`; standard axioms (also for `scottish_book_162_banach`,
`_banach_lebesgue`); `#lint` by module: 0 errors in 12 declarations. Lesson: the
combined lemma applied with only `(u := …)` timed out in `whnf` (unifying `g (u x i)` with `f (↑n * x)`);
passing `ν`, `μ`, `g`, `l` explicitly makes the proof elaborate in about a second. For Mathlib the general
lemmas could be stated for any complete linear order with a countable order-dense subset instead of
`ℝ → EReal`; reviewers will likely ask for that.

## PR 41 (preparation): gliding hump in `c = C(ℕ ∪ {∞}, ℝ)` (2026-11-23, not sent)

Client: Problem 48 (`Funktor.ScottishBook48.scottish_book_48`, through
`ContinuousMap.exists_strictMono_cesaro_tendsto_zero`, the weak Banach–Saks property of `c`). In
`Topology/ContinuousMap/OnePointNatCesaro.lean` the main proof 83 → ~27 lines. The local step condition, the
"earlier index decides" case split and the uniform bound on partial sums are now separate theorems. The gliding
hump estimate is stated for any linearly ordered index type and any tolerances `δ i` (nonnegativity follows from
`|f i ∞| ≤ δ i`), and for any finite set of indices instead of `Finset.range k`. The final Cesàro step uses
Mathlib's `Filter.Tendsto.zero_smul_isBoundedUnder_le` instead of a manual squeeze.

| Declaration | Content |
|---|---|
| `ContinuousMap.exists_lt_abs_le_of_tendsto` | pointwise null sequence: for finite `s`, `ε > 0`, `a` some `n > a` is `ε`-small at `∞` and on `s` |
| `ContinuousMap.abs_le_two_mul_or_of_gliding_hump` | if later `f j` are `δ j`-small where `f i` oscillates by more than `δ i`, then of two distinct indices one has `|f i p| ≤ 2 δ i` |
| `ContinuousMap.norm_sum_le_of_gliding_hump` | under the same hypotheses and `‖f i‖ ≤ M`: `‖∑ i ∈ s, f i‖ ≤ M + 2 ∑ i ∈ s, δ i` |

Build `--wfail` of the module and `Funktor.ScottishBook48`; standard axioms (also for `scottish_book_48`);
`#lint` by module: 0 errors in 7 declarations. Lesson: the implicit `ε` of
`finite_setOf_lt_abs_sub_infty` and `exists_lt_abs_le_of_tendsto` is only determined by later unification, so
`positivity` fails unless `(ε := …)` is given.

## PR 42 (preparation): the ultrafilter of an unsplittable set in Mazur's theorem (2026-11-23, not sent)

Client: Problem 10 (`Funktor.ScottishBook10.scottish_book_10` and
`Funktor.ScottishBook10General.scottish_book_10.variants.iff_ulam_nonmeasurable`, through
`LinearMap.exists_ultrafilter_of_unsplittable`). In `Topology/Algebra/Module/SeqContinuousPi.lean` the proof
83 → 3 lines (a term). The ultrafilter `{C | g (1_{A ∩ C}) = g (1_A)}` is now a definition
`LinearMap.unsplittableUltrafilter` with a membership lemma (by `Iff.rfl`), a `CountableInterFilter` instance and
the "no singletons" lemma; the local facts of the old proof are separate theorems in a section
`Unsplittable`. Only the countable union/intersection lemmas use sequential continuity; the two-value, closure and
complement lemmas need only the unsplittability hypotheses.

| Declaration | Content |
|---|---|
| `LinearMap.apply_indicator_inter_add_inter_compl` | `g (1_{A ∩ C}) + g (1_{A ∩ Cᶜ}) = g (1_A)` for any linear `g` |
| `LinearMap.apply_indicator_eq_zero_or_eq_of_unsplittable` | on subsets of an unsplittable `A`, `g (1_B) ∈ {0, g (1_A)}` |
| `LinearMap.apply_indicator_eq_of_subset_of_unsplittable` | subsets with value `g (1_A)` are upward closed inside `A` |
| `LinearMap.apply_indicator_eq_zero_of_subset_of_unsplittable` | subsets with value `0` are downward closed |
| `LinearMap.apply_indicator_iUnion_eq_zero_of_unsplittable` | countable union of null subsets of `A` is null (via `disjointed`) |
| `LinearMap.apply_indicator_inter_sInter_of_unsplittable` | `{C \| g (1_{A ∩ C}) = g (1_A)}` is closed under countable intersections |
| `LinearMap.apply_indicator_inter_compl_ne_iff_of_unsplittable` | exactly one of `C`, `Cᶜ` lies in that family |
| `LinearMap.unsplittableUltrafilter` (+ `mem_…`, `countableInterFilter_…`, `singleton_notMem_…`) | the ultrafilter and its API |

Build `--wfail` of the module and both clients; standard axioms (also for `scottish_book_10` and
`iff_ulam_nonmeasurable`); `#lint` by full module name: 0 errors in 33 declarations.
Lessons: `Or.imp id` fails when `LinearMap.id` is in scope (`open LinearMap` via the namespace), use
`fun h ↦ h`; `Set.diff_self_inter` and `Set.diff_eq` are deprecated in this Mathlib (`Set.sdiff_…`).

## PR 43 (preparation): the bounding box of a convex body (2026-11-23, not sent)

Client: Problem 10.1 (`Funktor.ScottishBook10_1.scottish_book_10_1`, through `Convex.exists_boundingBox`). In
`Analysis/Convex/BoundingBox.lean` the proof 83 → about 19 lines: the main proof now only builds the greedy sequence
of the translated body and composes the lemmas below. `inner_gramSchmidtOrthonormalBasis_self` lost its hypothesis
`gramSchmidt ℝ f j ≠ 0` (both sides vanish otherwise), which makes the volume formula unconditional.

| Declaration | Content |
|---|---|
| `BoundingBox.norm_gramSchmidt_le` | `‖gramSchmidt ℝ f j‖ ≤ ‖f j‖` (no basis needed; Mathlib lacks it) |
| `BoundingBox.inner_gramSchmidtOrthonormalBasis_self` | `⟪bⱼ, f j⟫ = ‖gramSchmidt ℝ f j‖`, now without a nonvanishing hypothesis |
| `BoundingBox.volume_parallelepiped_smul` | `vol (parallelepiped (c • f)) = ofReal (\|c\|ᵏ ∏ ‖gramSchmidt ℝ f j‖)` |
| `BoundingBox.image_fin_Iio` | `(u ∘ Fin.val) '' Iio j = u '' Iio j` (via Mathlib's `Fin.image_val_Iio`) |
| `BoundingBox.finrank_span_image_Iio_le` | `finrank (span (u '' Iio j)) ≤ j` for any module |
| `BoundingBox.subset_span_of_greedy` | if the farthest point lies in the (finite-dimensional) span, so does the whole set |
| `BoundingBox.gramSchmidt_ne_zero_of_greedy` | nonempty interior in dimension `k` ⇒ first `k` Gram–Schmidt vectors of a greedy sequence are nonzero (no `FiniteDimensional` hypothesis) |
| `BoundingBox.abs_inner_le_norm_gramSchmidt_of_greedy` | coordinates of points not farther than `u j` are bounded by `‖gramSchmidt ℝ u j‖` |
| `BoundingBox.vadd_parallelepiped_subset` | a convex set contains `v₀ +` the parallelepiped of `k⁻¹ (wᵢ - v₀)` |
| `ENNReal.ofReal_eq_natCast_pow_mul_ofReal` | `ofReal p = cⁿ · ofReal (c⁻ⁿ p)` for a natural `c ≠ 0` |

Build `--wfail` of the module and the client; standard axioms (also for `scottish_book_10_1`); `#lint` by full
module name: 0 errors in 19 declarations. Lessons: `continuous_id.sub continuous_const`
makes `IsCompact.image` produce the set `(id - fun _ ↦ v₀) '' K`, so give the set explicitly
(`(K := (· - v₀) '' K)`, continuity `by fun_prop`); `grw [← hP]` closes `… ≤ μ K` from `hP : S ⊆ K` with the
measure monotonicity.

## PR 44 (preparation): coefficient bounds for polynomials bounded on the rationals of [0, 1] (2026-11-23, not sent)

Client: Problem 56 (open-problem loop; `Funktor.Open.P56.weak_all`, through `Real.exists_abs_coeff_le_of_abs_sum_le`).
In `Algebra/Polynomial/CoeffBound.lean` the proof 83 → about 20 lines: the induction step now only chooses the
constant and composes the lemmas below; the statement is unchanged. The file still imports only Mathlib.

| Declaration | Content |
|---|---|
| `Real.reducedCoeff` | the coefficients `(2^(m+1) - 2^(i+1)) aᵢ / 2^(i+1)` of `2^(m+1) q(t/2) - q(t)` |
| `Real.reducedCoeff_self` (`simp`) | the top reduced coefficient vanishes |
| `Real.sum_reducedCoeff_mul_pow` | `∑_{i<m} a'ᵢ t^(i+1) = 2^(m+1) q(t/2) - q(t)` for every real `t` |
| `Real.abs_sum_reducedCoeff_mul_pow_le` | a bound `B` for `q` on `ℚ ∩ [0, 1]` gives the bound `(2^(m+1) + 1) B` for the reduced polynomial |
| `Real.abs_le_abs_reducedCoeff` | `\|aᵢ\| ≤ \|a'ᵢ\|` for `i < m` |
| `Real.abs_le_add_mul_of_abs_sum_le` | `\|∑_{k≤n} aₖ\| ≤ B` and `\|aₖ\| ≤ C` for `k < n` give `\|aₙ\| ≤ B + n C` |

Build `--wfail` of the module and the client; standard axioms (also for `weak_all`); `#lint` by full module name:
0 errors in 7 declarations. The only coefficient bound found in Mathlib
(`0df444a3`, search for `coeff` with `le`) is Parseval on the circle, `Polynomial.sum_sq_norm_coeff_eq_circleAverage`;
nothing bounds coefficients by values on `[0, 1]`, so the lemma is a candidate on its own, possibly in a more
general form (bounded on any infinite subset of `[0, 1]`).

## PR 45 (preparation): independence of binary digits under Lebesgue measure (2026-11-23, not sent)

Client: Problem 191, separable case (`Funktor.ScottishBook191Separable`, through
`Real.volume_biInter_binaryDigitSet`). In `MeasureTheory/Measure/Lebesgue/BinaryDigits.lean` the proof 82 → about
18 lines: induction on a bound for `S`, where each step only rewrites with the three results below; the statement is
unchanged.

| Declaration | Content |
|---|---|
| `Finset.card_eq_card_preimage_succ_add` | `#S = #(S.preimage succ) + [0 ∈ S]` for a finite set of naturals |
| `Real.biInter_binaryDigitSet_inter_Ico` | on `[0, 1)`: the first digit is `t ≥ 1/2`, the others are the digits of `doublingMap t` |
| `Real.volume_setOf_doublingMap_mem` | `vol {t ∈ [0, 1) : (p → t ≥ 1/2) ∧ D t ∈ E} = (if p then 1/2 else 1) · vol (E ∩ [0, 1))` |

Build `--wfail` of the module and the client; standard axioms (also for both theorems of `ScottishBook191Separable`);
`#lint` by full module name: 0 errors in 15 declarations. Mathlib (`0df444a3`) has
`Real.digits` and `Real.ofDigits` (`Analysis/Real/OfDigits.lean`) but no measure-theoretic statement about digits
(nothing in `Probability/`, `MeasureTheory/`, `Dynamics/`) and no doubling map, so independence of binary digits
(possibly in base `b`, as `iIndepSet` under `volume.restrict (Ico 0 1)`) is a candidate on its own.

## PR 46 (preparation): a short walk through a δ-connected finite set (2026-11-23, not sent)

Client: Problem 93 (`Funktor.ScottishBook93`, through `LipschitzCurve.exists_walk` and `exists_approx_curve`).
In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `exists_walk` 81 → about 25 lines: the induction on
the number of visited points now only calls the step lemma; the statement is unchanged.

| Declaration | Content |
|---|---|
| `LipschitzCurve.insertDetour` | the walk `w 0, …, w j, v, w j, w (j + 1), …` (no metric needed) |
| `insertDetour_of_le`, `insertDetour_succ` (`simp`), `insertDetour_add_two` | its values before, at and after the detour |
| `LipschitzCurve.image_range_insertDetour` | the detour visits `v` and every point of the old walk |
| `LipschitzCurve.dist_insertDetour_lt` | steps stay `< δ` when `dist (w j) v < δ` |
| `LipschitzCurve.insertDetour_mem` | the detour stays in `W` when `v ∈ W` |
| `LipschitzCurve.exists_walk_step` | a walk in `W` missing part of `W` extends by two steps to one more point |

Build `--wfail` of the module and the client; standard axioms (also for the three theorems of
`ScottishBook93`); `#lint` by full module name: 0 errors in 18 declarations. An overlong
line of the module docstring wrapped. Mathlib (`0df444a3`) has walks in `SimpleGraph` and Hamiltonian walks, but no
statement that a connected graph on `k` vertices has a walk through all vertices with at most `2 (k - 1)` steps; a
`SimpleGraph` version (`Connected` ⇒ such a walk) would be the natural Mathlib form of this lemma.

## PR 47 (preparation): Cantor schemes with disjoint images (2026-11-23, not sent)

Clients: Problem 45 (through `Measurable.isSeparable_range_of_polishSpace`, used in
`Topology/Baire/KuratowskiPartition` and `Topology/Algebra/Group/BorelProduct`). In
`MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of
`Continuous.exists_nat_bool_injective_comp` 80 → about 47 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `CantorScheme.Disjoint.injective_comp_map` | a Cantor scheme whose children have pairwise disjoint images under `h` induces a map `φ` with `h ∘ φ` injective |
| `CantorScheme.vanishingDiam_of_ediam_cons_le` | diameters at depth `n + 1` bounded by `u (n + 1)` with `u → 0` give vanishing diameter |

Build `--wfail` of the module and all its clients (`KuratowskiPartition`, `KuratowskiPartitionContinuum`,
`BorelProduct`, `BaireProduct`, `NilpotentByCountable`, `ThreeHomomorphisms`, `Funktor/Open/P45/*`,
`FormalConjectures.ScottishBook.«45»`); standard axioms (also for `Funktor.Open.P45.main`, `baire_property`,
`n_eq_one`); `#lint` by full module name: 0 errors in 11 declarations. Mathlib (`0df444a3`)
has `CantorScheme.Disjoint.map_injective`, which is exactly the case `h = id` of the first lemma; the natural Mathlib
form is to state the `h`-version next to it and derive the old one. The second lemma is a convenient criterion for
`CantorScheme.VanishingDiam` that Mathlib does not state. Possible follow-up: the scheme built from `splitting` as a
separate definition.

## PR 48 (preparation): saturations in the automatic continuity lemma (2026-11-23, not sent)

Clients: Problem 45 (`Funktor.Open.P45.main`, through `Topology/Algebra/Group/PolishOpenMapping` and `PermNat`),
Problem 96 (`Funktor/P96/Kallman`, `LocallyCompact`). In `Topology/Algebra/Group/AutomaticContinuity.lean` the proof
of `AutomaticContinuity.preimage_mem_nhds` 79 → about 18 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `AutomaticContinuity.Rel.inv_mul_mul` | `k₁, k₂` related to `1` ⇒ `k₁⁻¹ * x * k₂` related to `x` |
| `AutomaticContinuity.saturation` | `{h | ∃ k, Rel μ k 1 ∧ h * k⁻¹ ∈ W}` |
| `subset_saturation`, `isOpen_saturation`, `sat_saturation` | it contains `W`, is open for open `W`, and is saturated |
| `AutomaticContinuity.inv_mul_mem_of_mem_saturation` | the algebraic step: if `c⁻¹ * x`, `c⁻¹ * y` lie in the saturation of `W`, `W⁻¹ * W ⊆ V` and `V` is saturated, then `x⁻¹ * y ∈ V` |
| `AutomaticContinuity.exists_isOpen_inv_mul_mem` | an open `W ∋ 1` with `W⁻¹ * W ⊆ V` (from Mathlib's `exists_open_nhds_one_split` and `W ∩ W⁻¹`) |
| `AutomaticContinuity.exists_not_isMeagre_preimage_inv_mul_mem` | for any map `f` from a Baire group into a separable group and open `W ∋ 1`, some `f ⁻¹' (c • W)` is not meagre |

Build `--wfail` of the module and its clients (`PolishOpenMapping`, `PermNat`, `Funktor/Open/P45/Main`,
`Funktor/P96/Kallman`, `LocallyCompact`, `FormalConjectures.ScottishBook.«45»`); standard axioms (also for
`Funktor.Open.P45.main`, `baire_property`, `n_eq_one` and `scottish_book_96_variants_kallman`); `#lint` by full module
name: 0 errors in 18 declarations. Mathlib (`0df444a3`) has no automatic continuity theorem
(Pettis-type: a Baire measurable homomorphism between Polish groups is continuous); the last lemma above is the
covering step of every such proof and is a natural standalone candidate next to `exists_open_nhds_one_split`.

## PR 49 (preparation): a function with vanishing primitive vanishes a.e. (2026-11-23, not sent)

Client: Problem 86 (`Funktor/P86/Walsh`, `Funktor.ScottishBook86.scottish_book_86`, `Funktor/P86/Kazarian`). In
`MeasureTheory/Integral/IntervalIntegral/DyadicCells.lean` the proof of
`intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero` 77 → 5 lines (a term); the statement is unchanged.

| Declaration | Content |
|---|---|
| `Real.natFloor_mul_div_mem_Icc`, `Real.tendsto_natFloor_mul_div`, `Real.natFloor_mul_div_le_two_pow` | dyadic approximations `⌊2ᵏ t / b⌋ b / 2ᵏ` of `t ∈ [0, b]` from below |
| `Real.eq_zero_of_continuousOn_of_dyadic` | a function continuous on `[0, b]` and zero at every dyadic point `j b / 2ᵏ` is zero on `[0, b]` |
| `intervalIntegral.ae_eq_zero_of_integral_eq_zero` | for `g` interval integrable with values in any complete normed space and any `a, b`: if `∫ x in a..t, g x = 0` for all `t ∈ (a, b)`, then `g = 0` a.e. on `(a, b)` |
| `intervalIntegral.integral_dyadic_eq_zero_of_cells` | vanishing integrals over dyadic cells give a vanishing primitive at dyadic points |

Build `--wfail` of the module and its clients (`Funktor.P86.Walsh`, `Funktor.ScottishBook86`, `Funktor.P86.Kazarian`,
`FormalConjectures.ScottishBook.«86»`); standard axioms (also for `scottish_book_86`); `#lint` by full module name:
0 errors in 8 declarations. Mathlib (`0df444a3`) has
`ae_eq_zero_of_forall_setIntegral_eq_of_sigmaFinite` (all measurable sets) and `IntervalIntegrable.ae_hasDerivAt_integral`
(Lebesgue differentiation), but no statement in terms of the primitive on an interval; the general lemma above is a
three-line consequence of the latter and a natural addition to `Mathlib/MeasureTheory/Integral/IntervalIntegral/`.

## PR 50 (preparation): separated multiples of an irrational number (2026-11-23, not sent)

Client: Problem 56 of loop O (`Funktor/Open/P56/Strong.lean`, `Funktor.Open.P56.exists_separated_sequence`,
`strong_of_dependence`; the client file is unchanged). In `NumberTheory/DiophantineApproximation/Separated.lean` the
proof of `Irrational.exists_nat_half_le_abs_sub_mul_le` 76 → about 35 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Irrational.exists_int_int_abs_mul_sub_pos_le` | Dirichlet with a nonzero error: for irrational `r` and any `δ > 0` there are integers `j`, `k` with `0 < |k r - j| ≤ δ` |
| `exists_nat_div_le_and_half_le_mul_le` | for `0 < γ ≤ ε / 2` some multiple `J γ` with `J ≥ ε / (2 γ)` lies in `[ε / 2, ε]` |

The final step uses `lift` instead of `Int.toNat`; "Main statements" in the module docstring completed. Build `--wfail`
of the module and its client; standard axioms (also for both P56 theorems); `#lint` by full module name: 0 errors in 3
declarations. Mathlib (`0df444a3`) has `Real.exists_int_int_abs_mul_sub_le` (Dirichlet, error
possibly zero for rational `ξ`) but no positive-error form for irrationals.

## PR 51 (preparation): Schauder projections in the Schauder–Tychonoff theorem (2026-11-23, not sent)

Clients: Problems 42 and 54 (`Funktor/ScottishBook42.lean`, `Funktor/ScottishBook54.lean`) through
`Brouwer.tychonoff_fixed_point`. Part of PR 7 (Tychonoff) above. In `Topology/FixedPoint/Tychonoff.lean` the proof of
`Brouwer.exists_approx_fixedPoint` 75 → about 27 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Brouwer.schauderWeight W x i z` | `max 0 (1 - gauge W (z - x i))`, the weight of the centre `x i` at `z` |
| `schauderWeight_nonneg`, `schauderWeight_pos_iff`, `continuous_schauderWeight` | nonnegative, positive iff `z - x i ∈ W` (convex open `W ∋ 0`), continuous |
| `Brouwer.schauderCoeff W x z` | the normalised weights |
| `sum_schauderWeight_pos`, `schauderCoeff_mem_stdSimplex` | if `z - x i ∈ W` for some `i`, the weights at `z` have positive sum; a positive sum puts the coefficients in the standard simplex |
| `sub_mem_of_schauderCoeff_pos`, `continuousOn_schauderCoeff` | a positive coefficient forces `z - x i ∈ W`; the coefficients are continuous on any set where the weight sum is positive |
| `sum_smul_sub_mem_of_convex` | generalised from `Fin m` to any `Fintype` index |

The index is a general `Fintype ι` (the proof takes `ι = ↥t` for the finite net `t`, without `equivFin`). Build
`--wfail` of the module and its clients; standard axioms (also for `tychonoff_fixed_point`, `scottish_book_42`,
`scottish_book_42_mazur`, `scottish_book_54_locally_convex`); `#lint` by full module name: 0 errors in 13 declarations. Mathlib (`0df444a3`) has no Schauder projection and no Schauder–Tichonov theorem
(`Schauder` in Mathlib refers only to Schauder bases).

## PR 52 (preparation): Lipschitz bounds from approximations in `eLpNorm` (2026-11-23, not sent)

Client: Problem 87 (`Funktor/ScottishBook87.lean`, `scottish_book_87`, `scottish_book_87_lipschitz`). In
`MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of `MeasureTheory.exists_lipschitz_eLpNorm_le`
78 → 32 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `MeasureTheory.eLpNorm_sub_le_of_forall_approx` | triangle inequality through approximations: if for every `δ > 0` there are `w`, `u` with `‖y - w‖_γ ≤ δ`, `‖f - u‖_γ ≤ K ‖x - w‖_γ`, `‖g - u‖_γ ≤ K ‖y - w‖_γ`, then `‖f - g‖_γ ≤ K ‖x - y‖_γ` (for `1 ≤ γ`, `K < ∞`); any normed groups `E`, `F`, no finiteness of the measure |
| `MeasureTheory.eLpNorm_eq_zero_of_eLpNorm_eq_zero` | `‖f‖_β = 0` with `β ≠ 0` gives `‖f‖_γ = 0` (one line via Mathlib's `eLpNorm_eq_zero_of_ae_zero`) |

Build `--wfail` of the module and its client; standard axioms (also for both 87 theorems); `#lint` by full module name:
0 errors in 4 declarations.

## PR 53 (preparation): continuity of the distribution function in the Oxtoby–Ulam cut (2026-11-23, not sent)

Clients: Problems 139 and 170 through `OxtobyUlam.exists_cut` (`Funktor/ScottishBook139Main.lean`,
`Funktor/ScottishBook170Main.lean`; the client files are unchanged). Continues PR 16 above. In
`MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.continuous_measureReal_le` 78 → 11 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `OxtobyUlam.continuousWithinAt_measureReal_le_Ici` | for any finite measure `ρ` and measurable `L : X → ℝ`, the distribution function `t ↦ ρ.real {L ≤ t}` is right continuous at every `t` (from Mathlib's `tendsto_measure_biInter_gt`) |
| `OxtobyUlam.measureReal_le_eq_sub_measureReal_neg_le` | if `ρ {L = t} = 0`, then `ρ.real {L ≤ t} = ρ.real univ - ρ.real {-L ≤ -t}` |

Left continuity is right continuity for `-L` composed with negation, so the two sequences `t ± 1 / (k + 1)` of the old
proof are gone. Build `--wfail` of the module and of all `OxtobyUlam` modules and their clients (9221 jobs); standard
axioms (also for `exists_cut`, `scottish_book_139`, `scottish_book_170`); `#lint` by full module name: 0 errors in 43
declarations. Mathlib (`0df444a3`) has right continuity only for `ProbabilityTheory.cdf` of
a probability measure on `ℝ` (a Stieltjes function), not for the distribution function of a real map under an arbitrary
finite measure; the first lemma is a natural addition next to `tendsto_measure_biInter_gt`.

## PR 54 (preparation): Borel maps out of Polish spaces have separable range (2026-11-23, not sent)

Clients: Problem 45 of loop O (`Funktor/Open/P45/Borel.lean`, `Funktor/Open/P45/Baire.lean`, `Funktor.Open.P45.main`,
`FormalConjectures.ScottishBook.«45»`) through `KuratowskiPartition` and `BorelProduct`; continues PR 47 above. In
`MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of `Measurable.isSeparable_range_of_polishSpace`
73 → 27 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `measurableSet_preimage_of_forall_subset` | a map constant off a set `D`, all of whose subsets are measurable, has measurable preimages of *all* sets |
| `not_injective_comp_of_forall_measurableSet_preimage` | if every preimage under `F` is measurable, `F` is not injective on any continuous image of the Cantor space (which has a non-Borel subset) |

The right inverse is now `D.piecewise (invFun f) …`, and uncountability of the image no longer needs injectivity
(`D ⊆ f '' range (c ∘ f)`); module docstring completed. Build `--wfail` of the module and its clients (with
`OxtobyUlam`, `ApproximationProperty` below: 9236 jobs); standard axioms (also for `Funktor.Open.P45.main`); `#lint` on
a copy of the file: 0 errors in 13 declarations. Mathlib (`0df444a3`) has
`StronglyMeasurable.isSeparable_range`, but nothing for merely measurable maps out of a Polish space into a metric space.

## PR 55 (preparation): comparing measures on open sets from comparison on cells (2026-11-23, not sent)

Clients: Problems 139 and 170 through `OxtobyUlam.exists_homeomorph_absolutelyContinuous_cube` and `Euclid`
(`Funktor/ScottishBook139Main.lean`, `Funktor/ScottishBook170Main.lean`; client files unchanged). Continues PR 16 and
PR 53 above. In `MeasureTheory/Measure/OxtobyUlam/Compare.lean` the proof of `OxtobyUlam.le_two_mul_of_isOpen`
72 → 20 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `OxtobyUlam.le_mul_of_isOpen_of_cells` | in any pseudometric space, for any `c : ℝ≥0∞`: if closed cells `T s` (words `s`) are each the union of their two children, cover `K` on every level and are uniformly small on deep levels, `μ` vanishes off `K`, cells of one level overlap in `μ`- and `ν`-null sets and `μ (T s) ≤ c * ν (T s)`, then `μ U ≤ c * ν U` for every open `U` |

The cube-specific proof now only checks the hypotheses for the limit cells. Build `--wfail` as for PR 54; standard
axioms (also for `exists_homeomorph_absolutelyContinuous_cube`, `scottish_book_139`, `scottish_book_170`); `#lint` on a
copy of the file: 0 errors in 23 declarations.

## PR 56 (preparation): the trace obstruction to the approximation property (2026-11-23, not sent)

Client: the crown, Problem 153 (`Funktor/Goose/NoAP.lean`, `Funktor.Goose.exists_separable_banach_not_approximationProperty`,
`Funktor.ScottishBook153.scottish_book_153`; client files unchanged). In
`Analysis/Normed/Module/ApproximationProperty.lean` the proof of `ApproximationProperty.not_of_trace` 73 → 43 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `ApproximationProperty.summable_apply_of_norm_le` | `∑ₚ yₚ(uₚ)` converges absolutely when `‖uₚ‖ ≤ C` and `∑ ‖yₚ‖ < ∞` |
| `ApproximationProperty.norm_tsum_apply_le_of_finiteDimensional` | if `∑ₚ yₚ(x) wₚ = 0` for every `x` and a finite-rank operator `T` moves every `wₚ` by at most `ε`, then `‖∑ₚ yₚ(wₚ)‖ ≤ (∑ₚ aₚ) ε` for summable bounds `‖yₚ‖ ≤ aₚ` |
| `ApproximationProperty.tsum_apply_smul_eq_zero_of_mem_closure` | if `∑ₚ xₚ(v_b) vₚ = 0` for every `b`, the same holds for every `z` in the closed linear span of the `vₚ` (continuity of the nuclear operator `∑ₚ xₚ ⊗ vₚ`) |

Build `--wfail` as for PR 54; standard axioms (also for `exists_c0_subspace_not_of_trace`, Enflo's theorem
`exists_separable_banach_not_approximationProperty` and `scottish_book_153`); `#lint` on a copy of the file: 0 errors in
18 declarations. Mathlib (`0df444a3`) has no approximation property and no nuclear operators.

## PR 57 (preparation): descent of rational functions in the Bertini argument (2026-11-23, not sent)

Clients: Problem 20.1 of loop O through `Bertini/Real` and `Bertini/Zariski` (`Funktor/Open/P20_1/Main.lean`,
`Funktor/Open/P20_1/RealMain.lean`, `FormalConjectures.ScottishBook.«20_1»`; client files unchanged). Continues PR 30
and PR 35 above. In `RingTheory/MvPolynomial/Bertini/Transcendental.lean` the proof of `Bertini.exists_descent`
73 → 49 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Bertini.isAlgebraic_div_of_sum_coeff_mul_pow_eq_zero` | homogenised root: if `Q ≠ 0`, `B ≠ 0` has degree at most `D` and `∑_{j ≤ D} b_j P^j Q^(D - j) = 0`, then `P / Q` is algebraic over `k` (a root of `B`) |
| `MvPolynomial.eq_zero_of_forall_eval_algebraMap_eq_zero` | over an infinite subfield `k ⊆ F`, a polynomial over `F` vanishing on all of `k^ι` is zero (from Mathlib's `funext_set`) |

An over-long line (111 characters, older than the change) is broken. Build `--wfail` of the module and its clients
(with PR 58 and PR 59 below: 9234 jobs, 0 warnings); standard axioms (also for
`Funktor.Open.P20_1.main` and `Funktor.Open.P20_1.real`); `#lint` on a copy of the file:
0 errors in 12 declarations.

## PR 58 (preparation): transfinite selection of pairs for Bernstein sets (2026-11-23, not sent)

Clients: `KuleszaSpace` and through it Problems 127 and 133 (`Funktor/P127/Kulesza.lean`; client files unchanged). In
`Topology/MetricSpace/Bernstein.lean` the proof of `exists_isBernsteinSet` 70 → 22 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Cardinal.two_le_mk_diff` | if `κ` is infinite, `κ ≤ #s` and `#t < κ`, then `s \ t` has at least two points |
| `exists_pairs_of_two_le_mk_diff` | for any well-ordered `I` whose initial segments have cardinality `< κ` and sets `K α` that keep two points after removing any set of cardinality `< κ`, there are `f α, g α ∈ K α` with `f α ≠ g β` for all `α, β` (no topology needed) |

"Main results" in the module docstring completed. Build `--wfail` as for PR 57; standard axioms (also for
`Funktor.P127.scottish_book_127` and `scottish_book_133`); `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 59 (preparation): countably many disjoint non-meagre sets in a Polish space (2026-11-23, not sent)

Clients: Problem 45 of loop O (`Funktor/Open/P45/Baire.lean`, `Funktor.Open.P45.main`,
`FormalConjectures.ScottishBook.«45»`) and `BaireProduct`, `KuratowskiPartitionContinuum`; continues PR 13 and PR 54
above. In `Topology/Baire/KuratowskiPartition.lean` the proof of
`exists_countable_isMeagre_iUnion_of_pairwise_disjoint` 70 → 10 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `countable_setOf_not_isMeagre_of_pairwise_disjoint` | pairwise disjoint non-meagre sets with the Baire property in a Polish space are countably many (the open sets they are residually equal to are pairwise disjoint and nonempty) |

The main proof applies `isMeagre_iUnion_of_pairwise_disjoint` to the subtype `{i // IsMeagre (A i)}` instead of an
auxiliary family defined with `if`. Build `--wfail` as for PR 57; standard axioms (also for `Funktor.Open.P45.main`);
`#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 60 (preparation): Arzelà–Ascoli for Lipschitz maps and closure from vanishing distances (2026-11-23, not sent)

Clients: `BoundedVariation/LipschitzCurve` and `BoundedVariation/ShortestCurve`, and through them Problem 93
(`Funktor/ScottishBook93.lean`; client files unchanged). Continues PR 22 above. In
`Topology/MetricSpace/LipschitzCurveLimit.lean` the proof of `exists_subseq_tendsto_lipschitzWith_image_Icc_eq`
74 → 42 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Metric.mem_closure_of_infDist_le_of_tendsto` | if `infDist x s ≤ a i` eventually along a nontrivial filter and `a i → 0`, then `x ∈ closure s` |
| `Metric.mem_closure_of_tendsto_of_exists_dist_le` | if `u i → y` and each `u i` is within `ε i` of a point of `s`, with `ε i → 0`, then `y ∈ closure s` |
| `BoundedContinuousFunction.exists_subseq_tendsto_lipschitzWith` | Arzelà–Ascoli: `K`-Lipschitz bounded continuous maps from a compact metric space into a compact set have a uniformly convergent subsequence, and the limit is `K`-Lipschitz |

"Main results" added to the module docstring. Build `--wfail` of the module and its clients (with PR 61 and PR 62
below: 9224 jobs, 0 warnings); standard axioms (also for `scottish_book_93` and its variant
`attained`); `#lint` on a copy of the file: 0 errors in 4 declarations. Mathlib (`0df444a3`) has Arzelà–Ascoli for equicontinuous families
(`BoundedContinuousFunction.arzela_ascoli`) but not the Lipschitz form with the Lipschitz limit.

## PR 61 (preparation): Kulesza's example in the plane from planar Bernstein lemmas (2026-11-23, not sent)

Clients: Problems 127 and 133 (`Funktor/P127/Kulesza.lean`, `Funktor/P127/ClopenSeparation.lean`,
`Funktor/ScottishBook127.lean`; client files unchanged). Continues PR 24 and PR 58 above. In
`Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.exists_not_clopenSeparated_plane` 72 → 36 lines;
the statement is unchanged.

| Declaration | Content |
|---|---|
| `KuleszaSpace.isClosed_and_not_countable_image_Icc` | a vertical segment `{x} × [a, b]`, `a < b`, is closed and uncountable |
| `IsBernsteinSet.inter_nonempty_of_isOpen_plane` | a Bernstein set in the plane meets every nonempty open set (used for the complement too) |
| `IsBernsteinSet.exists_fst_eq_notMem_plane` | the complement of a Bernstein set in the plane meets every vertical line |
| `KuleszaSpace.exists_forall_not_countable_preimage_singleton` | if `#V = 𝔠`, there is `φ : ℝ → V` all of whose fibres are uncountable |

The labelling is now built with `Function.extend` instead of `choose`. The planar facts are listed under "Main
results" in the module docstring. Build `--wfail` as for PR 60; standard axioms (also for
`Funktor.P127.scottish_book_127` and `scottish_book_133`); `#lint` on a copy of the file: 0 errors in 63 declarations.

## PR 62 (preparation): product of Taylor approximations in Kac's theorem (2026-11-23, not sent)

Clients: `Probability/Lacunary/Law` and through it Problem 161 (`Funktor/ScottishBook161.lean`; client files
unchanged). Continues PR 28 above. In `Probability/Lacunary/CharFun.lean` the proof of `Lacunary.norm_exp_sub_P_le`
70 → 42 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Lacunary.abs_sum_range_sin_le` | a sum of `m` sines has absolute value at most `m` |
| `Lacunary.norm_exp_sum_mul_I_sub_prod_le` | for any finite set `s`, if `|u k| ≤ c ≤ 1` on `s`, then `‖e^{i ∑ u_k} − ∏ (1 + i u_k) e^{−u_k²/2}‖ ≤ #s · 2c³` |

Build `--wfail` as for PR 60; standard axioms (also for `scottish_book_161` and its variant `kac`); `#lint` on a copy
of the file: 0 errors in 19 declarations.

## PR 63 (preparation): normalising approximate solutions for adapted orthogonal sequences (2026-11-23, not sent)

Clients: Problem 154 (`Funktor/ScottishBook154.lean`, through `AdaptedOrthogonal.exists_orthogonal_seq`; client
file unchanged). Continues PR 37 above. In `Analysis/InnerProductSpace/AdaptedOrthogonal.lean` the proof of
`AdaptedOrthogonal.exists_small` 70 → 34 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `AdaptedOrthogonal.mul_lt_of_lt_div_abs_add_one` | `0 ≤ x < a / (|C| + 1)` implies `C * x < a` |
| `AdaptedOrthogonal.exists_mem_eq_one_norm_lt_of_approx` | in any real normed space: if a linear functional `ℓ` equals `1` at points of `V` of arbitrarily small norm, and `T` maps `V` into a submodule `S`, changing `ℓ` by at most `C ‖q‖` and norms by at most the factor `D`, then `ℓ` equals `1` at points of `S` of arbitrarily small norm |

The bound `‖q − P_W q‖ ≤ ‖q‖` now comes from Mathlib's `starProjection_orthogonal_val` (constants differ from the
old proof). Build `--wfail` of the module and its clients (with PR 64 and PR 65 below: 9231 jobs, 0 warnings); standard axioms (also for `scottish_book_154_a` and `scottish_book_154_b`); `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 64 (preparation): stabilising stages in Mazur's power series construction (2026-11-23, not sent)

Clients: Problem 159 (`Funktor/ScottishBook159.lean`, variants `mazur` and `mazur_necessary`; client file
unchanged). In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of
`exists_powerSeries_partialSums_near` 69 → 55 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Finset.sum_range_mul_zero_pow` | `∑_{k < m} b k * 0 ^ k = b 0` for `0 < m` |
| `Nat.eq_of_le_of_stable_below` | stages `b j` of a construction in which stage `j + 1` changes no entry below the length `L j` (monotone) agree below `L i` from stage `i` on |
| `Nat.diag_eq_of_stable_below` | the diagonal `k ↦ b (k + 1) k` agrees with every stage `b i` below `L i`, if `k < L (k + 1)` |

Build `--wfail` and axioms as for PR 63 (also for `scottish_book_159` and its variants); `#lint` on a copy of the
file: 0 errors in 9 declarations. The two `Nat` lemmas are generic and could go to
`Mathlib/Order/` or next to `Nat.rec` constructions; reviewers will decide the place.

## PR 65 (preparation): summability lemmas in the trace obstruction for `c₀` (2026-11-23, not sent)

Clients: the crown, Problem 153 (`Funktor/Goose/NoAP.lean`, `exists_separable_banach_not_approximationProperty`,
and `Funktor/ScottishBook153.lean`, `scottish_book_153`; client files unchanged). Continues PR 56 above. In
`Analysis/Normed/Module/ApproximationProperty.lean` the proof of
`ApproximationProperty.exists_c0_subspace_not_of_trace` 68 → 55 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `tendsto_zero_of_forall_eventually_norm_le` | if `‖f i‖ ≤ ε` eventually for every `ε > 0`, then `f → 0` (any seminormed group, any filter) |
| `summable_mul_of_norm_le` | an absolutely summable family times a bounded family is summable (complete normed ring) |

Build `--wfail` and axioms as for PR 63 (also for `scottish_book_153` and Enflo's theorem); `#lint` on a copy of the
file: 0 errors in 20 declarations.

## PR 66 (preparation): Frink's lemma for Kulesza's space through label lemmas (2026-11-23, not sent)

Clients: Problems 127 and 133 (`Funktor/P127/Kulesza.lean`, `Funktor/ScottishBook127.lean`,
`Funktor/ScottishBook133.lean`; client files unchanged). Continues PR 24 and PR 61 above. In
`Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.frink` 71 → 42 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `KuleszaSpace.apply_eq_of_mem_V` | in `ρ ∈ V m σ`, an index `j < m` at which `σ` avoids `B` carries the value `σ j` |
| `KuleszaSpace.dist_lt_of_mem_V` | in `ρ ∈ V m σ`, an index `j < m` at which `σ` hits `B` carries a value `(m + 1)⁻¹`-close to `σ j` |
| `KuleszaSpace.apply_eq_of_apply_succ_eq` | two sequences of `E3` hitting `B` at `i` and agreeing at `i + 1` agree at `i` |
| `KuleszaSpace.apply_add_two_ne` | sequences of `E3` hitting `B` at `i` and at `i + 1` disagree at `i + 2` |
| `KuleszaSpace.label_snd_eq_of_apply_succ_eq` | a sequence agreeing at `i + 1` with `τ ∈ E3` (which hits `B` at `i`) has there a value whose label names `τ i` |
| `exists_nat_inv_lt_dist` | in a metric space, `x ≠ y` gives `m` with `(m + 1)⁻¹ < dist x y` |

`exists_nat_inv_lt_dist` is generic (Mathlib has `exists_nat_one_div_lt`, not the form with `dist`). Build
`--wfail` of the module and its clients (with PR 67–71 below: 9230 jobs, 0 warnings);
standard axioms (also for `scottish_book_127_separable`, `scottish_book_133_separable`);
`#lint` on a copy of the file: 0 errors in 69 declarations.

## PR 67 (preparation): a winning strategy of player I gives a winning strategy of player II (2026-11-23, not sent)

Client: Problem 43 (`Funktor/ScottishBook43.lean`, `scottish_book_43` and variant `complete_metric`; client file
unchanged). Continues PR 25 above. In `Topology/Baire/BanachMazurGameOne.lean` the proof of
`BanachMazur.isMeagre_inter_of_isWinningOne` 70 → 6 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `BanachMazur.head?_history_succ` | the first move heads every nonempty history |
| `BanachMazur.shrinkMove` | II's `k`-th move shrunk to a small ball (at `k = 0` also cut down to `U₀`), with `shrinkMove_zero`, `shrinkMove_succ`, `shrinkMove_subset` |
| `BanachMazur.strategyOfOne` | a strategy `τ` of player I read as a strategy of player II (answer as `τ` to shrunk moves; otherwise repeat) |
| `BanachMazur.isStrategy_strategyOfOne` | `strategyOfOne τ` is a legal strategy of II |
| `BanachMazur.strategyOfOne_history_succ` | along a play whose first move meets `τ []`, `strategyOfOne τ` answers as `τ` to the shrunk moves |
| `BanachMazur.isPlayOne_shrinkMove` | the shrunk moves of such a play form a play against `τ` |
| `BanachMazur.isWinning_strategyOfOne` | a winning `τ` for target `A` gives a winning strategy of II for `Aᶜ ∪ (τ [])ᶜ` |

Build and axioms as for PR 66; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 68 (preparation): constant-speed reparametrisation is Lipschitz (2026-11-23, not sent)

Client: Problem 93 (`Funktor/ScottishBook93.lean`, `scottish_book_93` and variants; client file unchanged).
Continues PR 22 and PR 60 above. In `Analysis/BoundedVariation/ShortestCurve.lean` the proof of
`BoundedVariationOn.exists_lipschitzWith_image_Icc_eq_of_continuousOn` 70 → about 29 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `HasConstantSpeedOnWith.lipschitzOnWith` | a map of constant speed `l` on a set `s` is `l`-Lipschitz on `s` |
| `BoundedVariationOn.image_variationOnFromTo_Icc` | for `γ` continuous and of bounded variation on `[a, b]`, the variation function maps `[a, b]` onto `[0, V]` |
| `exists_lipschitzWith_mapsTo_image_Icc` | for `K ≥ 0`, `u ↦ K * projIcc 0 1 u` is `K`-Lipschitz and maps `[0, 1]` onto `[0, K]` |

Mathlib has `HasConstantSpeedOnWith` and `variationOnFromTo`, but not the Lipschitz consequence; this is a natural
first PR of the group. Build and axioms as for PR 66; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 69 (preparation): a walk read at times `k / n` is Lipschitz (2026-11-23, not sent)

Client: Problem 93 (as for PR 68). Continues PR 46 above. In `Analysis/BoundedVariation/LipschitzCurve.lean` the
proof of `LipschitzCurve.exists_lipschitz_of_walk` 68 → about 24 lines; the statement is unchanged, and the main
proof no longer needs a separate case `n = 0`.

| Declaration | Content |
|---|---|
| `Nat.floor_natCast_div_mul_natCast` | `⌊(k / n) * n⌋₊ = k` for `k ≤ n` (also for `n = 0`) |
| `LipschitzCurve.lipschitzOnWith_walk` | a walk with `n` steps shorter than `δ`, read as `t ↦ w ⌊t n⌋₊`, is `δ n`-Lipschitz on the times `k / n` (any metric space) |
| `LipschitzCurve.exists_le_dist_div_mul_le_one` | every `t ∈ [0, 1]` has `k ≤ n` with `dist t (k / n) * n ≤ 1` |

Build and axioms as for PR 66; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 70 (preparation): one step of Kulesza's construction from a connectedness lemma (2026-11-23, not sent)

Clients: Problems 127 and 133 (as for PR 66). In `Topology/MetricSpace/KuleszaSpace.lean` the proof of
`KuleszaSpace.exists_step` 68 → about 31 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `IsPreconnected.exists_eq_empty_of_not_nonempty_inter` | two open sets indexed by `Bool` with preconnected union and empty intersection: one of them is empty |
| `KuleszaSpace.exists_isOpen_coneIn` | first half of Kulesza's Lemma 1.3.2: open sets `Wj j` covering `B` (unions of small balls around the points of `B`) such that extensions by points of `Wj j` carry cones inside `U j` |

The connectedness lemma is generic (Mathlib's `isPreconnected_iff_subset_of_disjoint` states it for two sets
without the `Bool` indexing). Build `--wfail` of the module and of `P127.Kulesza`, `ScottishBook127`,
`ScottishBook133` after PR 66 (9221 jobs, 0 warnings); standard axioms; `#lint` on a
copy of the file: 0 errors in 71 declarations.

## PR 71 (preparation): the ray exit point in the no-retraction step of Brouwer's theorem (2026-11-23, not sent)

Clients: the whole Brouwer chain (`BrouwerConvex`, `Kakutani`, `Tychonoff`, `LebesgueCoveringDimensionSquare`) and
Problems 36, 42, 54 (client files unchanged). Continues PR 5 above. In `Topology/FixedPoint/Brouwer.lean` the proof
of B7 `Brouwer.exists_C1_retraction_of_fixedPointFree` 67 → about 25 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Brouwer.rayDisc` | the discriminant `⟪x, v⟫² + ‖v‖² (1 − ‖x‖²)` of `‖x + t • v‖ = 1` in `t` |
| `Brouwer.rayExit` | the point where the ray `t ↦ x + t • v`, `t ≥ 0`, leaves the closed unit ball |
| `Brouwer.norm_rayExit` | `‖rayExit x v‖ = 1` when `v ≠ 0` and the discriminant is nonnegative |
| `Brouwer.rayExit_eq_self` | on the sphere, with `⟪x, v⟫ ≥ 0`, the ray leaves at `x` |
| `Brouwer.rayDisc_pos` | the discriminant is positive inside the ball for `v ≠ 0`, and on the sphere when `⟪x, v⟫ > 0` |
| `Brouwer.real_inner_sub_pos_of_norm_eq_one` | `⟪x, x − y⟫ > 0` for `‖x‖ = 1`, `‖y‖ ≤ 1`, `y ≠ x` |
| `Brouwer.contDiff_rayDisc`, `Brouwer.contDiffAt_rayExit` | `C¹` dependence of the discriminant and of the exit point on the base point |

`Kakutani.lean` (about line 75) repeats the same ray argument and can be moved to these lemmas in a later step.
Build and axioms as for PR 66 (also `Brouwer.exists_fixedPoint_closedBall`, `scottish_book_36`, `scottish_book_42`,
`scottish_book_54_locally_convex`); `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 72 (preparation): the retraction in Kakutani's example through the ray exit point (2026-11-23, not sent)

Clients: `lp.exists_retraction_closedBall_sphere` and Problem 36 (`Funktor/ScottishBook36.lean`; client file
unchanged). Continues PR 71 above. In `Topology/FixedPoint/Kakutani.lean` the proof of
`Brouwer.exists_retraction_of_fixedPointFree` about 40 → 14 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Brouwer.rayDisc_nonneg` | the discriminant of the ray equation is nonnegative in the closed unit ball |
| `Brouwer.continuousOn_rayExit` | the exit point `rayExit y (v y)` is continuous on a set where `v` is continuous and nonzero |

Build `--wfail` of the module and its clients (one build for PRs 72–80: 35 modules, 9242 jobs, 0 warnings); standard axioms; `#lint` on a copy of the file: 0 errors in
11 declarations.

## PR 73 (preparation): variation of Lipschitz maps and lower semicontinuity for minimizing sequences (2026-11-23, not sent)

Client: Problem 93 (`Funktor/ScottishBook93.lean`; client file unchanged). Continues PR 68 above. In
`Analysis/BoundedVariation/ShortestCurve.lean` the proof of `exists_continuousOn_image_Icc_eq_eVariationOn_le`
64 → 43 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `LipschitzWith.eVariationOn_Icc_le` | a `K`-Lipschitz map of `ℝ` has variation at most `K (b − a)` on `[a, b]` |
| `eVariationOn_le_of_tendsto` | if `F i → f` pointwise on `s` and the variations of `F i` are eventually below every `v > L`, then the variation of `f` is at most `L` |

The convergence of `L + (k + 1)⁻¹` now comes from `ENNReal.tendsto_inv_nat_nhds_zero` instead of a manual
estimate. Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 8 declarations.

## PR 74 (preparation): generic directions for the cut in Oxtoby–Ulam (2026-11-23, not sent)

Clients: Problems 139 and 170 (through `OxtobyUlam/Step`; client files unchanged). Continues PR 53 above. In
`MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.exists_generic` 64 → 27 lines; the statement
is unchanged.

| Declaration | Content |
|---|---|
| `OxtobyUlam.exists_mem_ball_forall_measure_dotProduct_eq_zero` | every open ball of `Fin n → ℝ` contains `w` all of whose level sets `{x | w ⬝ᵥ x = t}` are `m`-null |
| `OxtobyUlam.dotProduct_eq_mul_add_dotProduct` | `w ⬝ᵥ x = w i * (x i + v ⬝ᵥ x)` for `v = w / w i` with the `i`-th coordinate set to `0` |

The identity is proved by writing `w = w i • (Pi.single i 1 + v)` and Mathlib's `single_one_dotProduct`.
Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 45 declarations.

## PR 75 (preparation): averaging with an invariant mean as an additive map (2026-11-23, not sent)

Clients: Problem 169 (`Funktor/ScottishBook169.lean`) and `PlaneIsometryMean` (client files unchanged).
Continues PR 15 above. Two files. In `GroupTheory/InvariantMean.lean` a new definition; in
`MeasureTheory/OuterMeasure/InvariantExtension.lean` the proof of
`exists_invariant_addMonoidHom_boundedFiniteSupport` 64 → 23 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `LeftInvariantMean.averageHom`, `averageHom_apply` | for `Φ : V →+ (G → ℝ)` with bounded values, `v ↦ m (Φ v)` as an additive map |
| `MeasureTheory.compPerm` | the translate `f ↦ f ∘ ρ g` on `boundedFiniteSupport ν` as a linear map, with `coe_compPerm` and `compPerm_compPerm` |
| `MeasureTheory.isBoundedFun_apply_compPerm` | the orbit `g ↦ L (f ∘ ρ g)` is bounded for `L` dominated by integrals |
| `MeasureTheory.apply_compPerm_of_integrable` | such `L` agreeing with the integral takes the value `∫ f` on all translates of an integrable `f` |

The invariant functional is now `m.averageHom (LinearMap.pi fun g ↦ L ∘ₗ compPerm ρ hρ g)`. A pre-existing line of
156 characters in `boundedFiniteSupport` is wrapped. Build and axioms as for PR 72; `#lint` on copies: 0 errors in
25 and 58 declarations.

## PR 76 (preparation): total disconnectedness from fine disjoint open covers (2026-11-23, not sent)

Client: Problem 137 (`Funktor/ScottishBook137.lean`; client file unchanged). In
`Topology/Baire/TotallyDisconnectedSection.lean` the proof of `exists_isTotallyDisconnected_image_eq_range`
63 → 42 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `TopologicalSpace.NonemptyCompacts.isClosed_setOf_image_eq_range` | the compact sets mapped onto `range f` (continuous `f` into a `T₁` space) are closed in the hyperspace |
| `IsPreconnected.subset_of_forall_eq_or_disjoint` | a preconnected set covered by open sets that are pairwise equal or disjoint lies in each of them that it meets |
| `isTotallyDisconnected_of_forall_cover` | a set covered for every `n` by such open sets of diameter `< 1 / (n + 1)` is totally disconnected |

Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 4 declarations.

## PR 77 (preparation): open approximations of a disjoint family with the Baire property (2026-11-23, not sent)

Clients: Problem 45 (`Funktor/Open/P45/Baire.lean`) and `Topology/Algebra/Group/BaireProduct.lean` (client files
unchanged). Continues PR 13 and PR 23 above. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of
`exists_isOpen_forall_mem_iff_of_pairwise_disjoint` 63 → 24 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `isMeagre_diff_of_eventuallyEq_residual` | sets agreeing on a residual set differ by a meagre set |
| `Pairwise.disjoint_of_eventuallyEq_residual` | in a Baire space, open sets agreeing residually with a pairwise disjoint family are pairwise disjoint |
| `Set.mem_biUnion_diff_biUnion_iff` | for disjoint `E` and `x` in `E i` whenever in `O i`: `x ∈ (⋃ E) \ (⋃ O) ↔ x ∈ ⋃ (E \ O)` over any `J` |

Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 78 (preparation): averages from averages along multiples (2026-11-23, not sent)

Client: Problem 152 (`Funktor/ScottishBook152.lean`; client file unchanged). In
`Analysis/SpecificLimits/ResidueAverage.lean` the proof of `tendsto_average_of_residues` 63 → 12 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `sum_range_sub_sum_range_mem_Icc` | for values in `[0, 1]`, `0 ≤ S N − S K ≤ N − K` when `K ≤ N` |
| `abs_average_sub_average_le` | averages over `[0, N)` and `[0, K)` differ by at most `2q / N` when `0 < K ≤ N ≤ K + q` |
| `tendsto_average_of_tendsto_average_mul` | convergence of the averages along the multiples of `q` gives convergence of all averages |

Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 79 (preparation): countable sets of permutations of the levels (2026-11-23, not sent)

Client: Problem 111 (`Funktor/ScottishBook111Perm.lean`; client file unchanged). Continues PR 29 above. In
`GroupTheory/Perm/CountableFG.lean` the proof of `exists_finite_closure_levels` 63 → 40 lines; the statement is
unchanged.

| Declaration | Content |
|---|---|
| `infinite_negLevels`, `infinite_zeroLevel`, `infinite_posLevels`, `infinite_evenZero`, `infinite_compl_evenZero` | the pieces of `ℤ × ℕ` used in the construction are infinite |
| `disjoint_negLevels_zeroLevel`, `disjoint_negLevels_posLevels`, `disjoint_zeroLevel_posLevels` | the three level sets are pairwise disjoint |
| `exists_finite_closure_of_fixOn` | a countable set of permutations fixing every point outside the even points of level `0` lies in a finitely generated subgroup |

Conjugation now uses Mathlib's `Subgroup.mul_mem_cancel_left` and `mul_mem_cancel_right`. Build and axioms as for
PR 72; `#lint` on a copy of the file: 0 errors in 51 declarations.

## PR 80 (preparation): extreme points of the weight polytope in Steinitz's lemma (2026-11-23, not sent)

Clients: `LevySteinitz` and Problem 106 (`Funktor/ScottishBook106FiniteDim.lean`; client files unchanged).
Continues PR 11 above. In `Analysis/Normed/Steinitz.lean` the proof of
`Steinitz.linearIndependent_of_mem_extremePoints` 62 → 25 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Finset.exists_pos_forall_abs_mul_le` | for finitely many `i` with `0 < f i` there is `t > 0` with `|t * w i| ≤ f i` (via `𝓝[>] 0`) |
| `eq_zero_of_mem_extremePoints_of_add_mem_of_sub_mem` | an extreme point `x` of a set containing `x + w` and `x − w` forces `w = 0` (any real vector space) |
| `Steinitz.exists_weights_of_not_linearIndependent` | a relation between the vectors `(vⱼ, 1)`, `j ∈ F ⊆ S`, gives nonzero weights vanishing off `F` with `∑ w = 0`, `∑ w v = 0` |

Build and axioms as for PR 72; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 81 (preparation): the three cases of the degree count in the Tucker graph (2026-11-23, not sent)

Clients: `Topology/BorsukUlam.lean` and through it Problems 123 and the ham sandwich theorem (client files unchanged).
Continues PR 17 above. In `Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.degree_eq` 67 → 20 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `Tucker.degree_eq_two_of_card_eq` | a happy simplex with as many points as signs has degree two (an up or an antipodal neighbour, no down neighbour) |
| `Tucker.degree_eq_of_injOn` | with one point more than signs and injective labels: one up neighbour and, unless it is the origin, one down neighbour |
| `Tucker.degree_eq_two_of_image_eq` | with one point more than signs and a repeated label: two down neighbours |

Build `--wfail` of the module and its clients (one build for PRs 81–89: 40 modules, 9258 jobs, 0 warnings; client axioms 19 / 19 standard); standard axioms; `#lint` on a copy of the file: 0 errors in
36 declarations.

## PR 82 (preparation): Cramer's rule and independence through two points in the real Bertini step (2026-11-23, not sent)

Client: Problem 20.1 (`Funktor/Open/P20_1/RealMain.lean`; client file unchanged). In
`RingTheory/MvPolynomial/Bertini/RealStep.lean` the proof of `Bertini.finite_bad_indep` 66 → 26 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `Bertini.exists_eq_mul_sub_mul` | over any field, two points with `x₂ y₃ ≠ x₃ y₂` lie on a common plane `z₁ = t z₂ - c z₃` |
| `Bertini.IndepPair.of_eval_mul_sub_ne_zero` | two real polynomials whose values at two points form a nonsingular `2 × 2` matrix are linearly independent |
| `Bertini.restrictPt`, `Bertini.liftPt_restrictPt` | forgetting the coordinate `x₁`; a point of the hyperplane is the lift of its restriction |

Six pre-existing lines longer than 100 characters in the same file are wrapped. Build and axioms as for PR 81;
`#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 83 (preparation): packing families of polynomials in the one-parameter Bertini–Noether theorem (2026-11-23, not sent)

Clients: `Bertini/Pencil.lean`, `Bertini/Real.lean` and through them Problem 20.1 (client files unchanged).
Continues PRs 30, 35 and 57 above. In `RingTheory/MvPolynomial/Bertini/Specialize.lean` the proofs of
`Bertini.exists_splitsBelow_of_infinite` 65 → 23 lines and `Bertini.finite_not_irreducible` 63 → 22 lines; the
statements are unchanged; the module docstring now describes the generic part.

| Declaration | Content |
|---|---|
| `Bertini.pack`, `coeff_pack` | a family `C : T → MvPolynomial σ R` packed into one polynomial with coefficients in `T → R`, keeping the monomials in `S` |
| `Bertini.map_pack` | the `t`-th projection of the packed family is `C t` when its support lies in `S` |
| `Bertini.eq_of_forall_map_evalRingHom_eq` | polynomials over `T → R` are determined by their projections |
| `Bertini.totalDegree_map_pack_lt` | the image in the germs along any filter has total degree `< d` if all members do |
| `Bertini.injective_coeRingHom_comp_pi_evalRingHom` | for infinite `T ⊆ K`, evaluation on `T` followed by the germs along the hyperfilter is injective on `K[X]` |
| `Bertini.finite_totalDegree_map_evalRingHom_lt` | all but finitely many specializations keep the total degree |
| `Bertini.not_splitsBelow_of_irreducible_map` | irreducibility over an algebraically closed `Ω` algebraic over `K[t]` excludes splitting below the degree over every field containing `K[t]` |

Build and axioms as for PR 81; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 84 (preparation): the parametrization in the ham sandwich theorem (2026-11-23, not sent)

Clients: Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`; client files
unchanged). In `MeasureTheory/Measure/HamSandwich.lean` the proof of
`MeasureTheory.exists_bisecting_hyperplane_of_measurableSet` 62 → 29 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `pi_norm_eq_one_of_mem_Icc` | a point of the cube `[-1, 1]^ι` with a coordinate `±1` has sup norm `1` |
| `MeasureTheory.bisectionDefect_zero_one` | the degenerate hyperplane `{⟪0, x⟫ = 1}` leaves all of `A` below it |
| `MeasureTheory.continuousAt_bisectionDefect_one_sub_norm` | the defect is continuous along `x ↦ (e x, 1 - ‖x‖)` for any injective continuous linear `e` |

A nonzero vector of `V` is now taken directly (`Module.nontrivial_of_finrank_pos`). One pre-existing docstring line of
108 characters is wrapped. Build and axioms as for PR 81; `#lint` on a copy of the file: 0 errors in 26
declarations.

## PR 85 (preparation): the doubling step of the Walsh–Sylvester orthogonality (2026-11-23, not sent)

Clients: Problem 118 (`Funktor/ScottishBook118.lean`) and Problem 86 (`Funktor/P86/Walsh.lean`; client files
unchanged). In `LinearAlgebra/Matrix/WalshLeading.lean` the proof of `Nat.sum_walshSign_mul` 62 → 30 lines; the
statement is unchanged.

| Declaration | Content |
|---|---|
| `Nat.walshSign_mod_two_pow` | on the columns `c` and `2 ^ k + c`, a row `x < 2 ^ (k + 1)` is the row `x % 2 ^ k`, on the second block with the sign `(-1) ^ (x / 2 ^ k)` |
| `Nat.sum_range_two_pow_succ_walshSign_mul` | the inner product of two rows of order `2 ^ (k + 1)` is `(1 + (-1) ^ (r / 2 ^ k + s / 2 ^ k))` times the inner product of the reduced rows |

The four cases of the old proof become one split on `r % 2 ^ k = s % 2 ^ k`. Build and axioms as for PR 81;
`#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 86 (preparation): translating a convergent sequence into a comeagre set (2026-11-23, not sent)

Client: Problem 45 (`Funktor/Open/P45/NilpotentByCountable.lean`; client file unchanged). In
`Topology/Algebra/Group/NilpotentByCountable.lean` the proof of
`Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual` 61 → 28 lines; the statement is
unchanged.

| Declaration | Content |
|---|---|
| `setOf_mul_mem_residual`, `setOf_mul_right_mem_residual` (private) | left and right translates of a comeagre set are comeagre |
| `exists_mem_tendsto_mul_of_continuousOn_residual` (private) | one element `g` of a non-meagre subgroup moves a convergent sequence and its limit into a comeagre set `C`; then `φ (u k * g) → φ (p * g)` for `φ` continuous on `C` |

The last lemma is the step shared by both cases of the induction. Build and axioms as for PR 81; `#lint` on a copy of
the file: 0 errors in 19 declarations.

## PR 87 (preparation): the full case of the pseudomanifold lemma (2026-11-23, not sent)

Clients: `Combinatorics/Tucker/Labels.lean` and through it Tucker's lemma and the Borsuk–Ulam theorem (client files
unchanged). Continues PR 17 above. In `Combinatorics/Tucker/Kuhn.lean` the proof of
`Tucker.IsKSimplex.card_cofacets_full` 60 → 31 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Tucker.mem_box_of_le_of_le` | boxes are order-convex |
| `Tucker.IsKSimplex.eq_lo_of_mem_box` | points of a box containing `σ` agree with `σ` on its constant coordinates |
| `Tucker.IsKSimplex.exists_eq_add_single_of_insert` | a new point making a Kuhn simplex lies between the points of sizes `S lo + s ∓ 1` around the missing size, so it is `u + eᵢ` |

Build and axioms as for PR 81; `#lint` on a copy of the file: 0 errors in 61 declarations.

## PR 88 (preparation): interpolation of moments in the Khinchin-type inequality (2026-11-23, not sent)

Client: Problem 6 (`Funktor/ScottishBook6.lean`; client file unchanged). In `Probability/Khinchin.lean` the proof of
`Khinchin.four_pow_mul_sum_sq_le` 59 → 16 lines; the statement is unchanged; the module docstring lists the new
lemma.

| Declaration | Content |
|---|---|
| `Finset.sum_sq_pow_three_le` | for any finite family of reals, `(Σ f²)³ ≤ (Σ |f|)² Σ f⁴` (Cauchy–Schwarz twice: `(Σ f²)² ≤ Σ |f| · Σ |f|³` and `(Σ |f|³)² ≤ Σ f² · Σ f⁴`) |

Build and axioms as for PR 81; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 89 (preparation): Đoković's points in the Fréchet–Đoković identity (2026-11-23, not sent)

Clients: `Algebra/Group/FrechetDegree.lean` and Problem 56 (`Funktor/Open/P56/Differences.lean`; client files
unchanged). In `Algebra/Group/MixedDiff.lean` the proof of `mixedDiff_eq_zero_of_pure` 59 → 23 lines; the statement
is unchanged.

| Declaration | Content |
|---|---|
| `djokovicPt` | the points `x + ∑_{i ∈ S} (1 - j / (i + 1)) • h i` |
| `djokovicPt_eq` | for fixed `S` they are equally spaced on a line through `x + ∑_{i ∈ S} h i` |
| `djokovicPt_zero` | at `j = 0` the point is `x + ∑_{i ∈ S} h i` |
| `djokovicPt_insert_sub_one` | for `j ≠ 0` the index `j - 1` does not move the point |

Build and axioms as for PR 81; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 90 (preparation): Brouwer on the unit square in the Poincaré–Miranda theorem (2026-11-23, not sent)

Client: the module itself (`not_hasLebesgueCoveringDimensionLE_square_one`; no other importers). In
`Topology/LebesgueCoveringDimensionSquare.lean` the proof of `unitInterval.exists_eq_zero_of_square`
59 → 16 lines; the statement is unchanged; the module docstring lists the new theorem.

| Declaration | Content |
|---|---|
| `unitInterval.exists_fixedPoint_square` | Brouwer's fixed point theorem for continuous self-maps of `I × I` |
| `unitInterval.eq_zero_of_projIcc_sub_eq` | if clamping `t - s` to `[0, 1]` gives back `t ∈ I`, with `s ≤ 0` at `t = 0` and `0 ≤ s` at `t = 1`, then `s = 0` |

Wrapped one pre-existing line longer than 100 characters. Build `--wfail` of the module and its clients (one build for PRs 90–96: 27 modules, 9238 jobs, 0 warnings; client axioms 16 / 16 standard);
standard axioms; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 91 (preparation): the two integrals in the no-retraction theorem (2026-11-23, not sent)

Clients: the Brouwer chain (`Brouwer`, `BrouwerConvex`, `Kakutani`, `Tychonoff`, `LebesgueCoveringDimensionSquare`)
and Problems 36, 42, 54 (client files unchanged). Continues PR 5
above. In `Topology/FixedPoint/NoRetraction.lean` the proof of `Brouwer.not_exists_C1_retraction` 59 → 8 lines;
the statement is unchanged.

| Declaration | Content |
|---|---|
| `Brouwer.exists_pos_lt_one_mul_lt_one` | for `C ≥ 0` a step `τ ∈ (0, 1)` with `τ * C < 1` |
| `Brouwer.integral_det_fderiv_eq_measure_ball` | **B5a**: for a `C¹` map `r` near the closed unit ball with `‖r‖ ≤ 1` on the ball and `r = id` on the sphere, `∫_{ball} det Dr dμ = μ(ball)` for any Haar measure `μ` |
| `Brouwer.integral_det_fderiv_eq_zero` | **B5b**: if `‖r‖ = 1` on the closed ball, `det Dr` vanishes on the open ball, so its integral is zero (no measure assumptions) |

Wrapped three pre-existing lines longer than 100 characters. Build and axioms as for PR 90; `#lint` on a copy of
the file: 0 errors in 16 declarations.

## PR 92 (preparation): membership in an orthant box coordinate by coordinate (2026-11-23, not sent)

Clients: `Combinatorics/Tucker/Lemma.lean`, `Topology/BorsukUlam.lean` and through them Problem 123 and the ham
sandwich theorem (client files unchanged). Continues PRs 17, 33, 81 and 87 above. In
`Combinatorics/Tucker/Labels.lean` the proof of `Tucker.mem_orthBox` 59 → 7 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `Tucker.signs_subset_iff` | the signs of `x` lie in `T` iff every nonzero coordinate contributes its sign to `T` |
| `Tucker.orthBox_coord_iff` | one coordinate: for `-m ≤ y ≤ m` and consistent `T`, the bounds of the orthant box hold iff `y = 0` or the sign of `y` lies in `T` (eight sign cases closed by `simp_all` and `omega`) |

Wrapped one pre-existing line longer than 100 characters. Build and axioms as for PR 90; `#lint` on a copy of the
file: 0 errors in 24 declarations.

## PR 93 (preparation): gluing lifts to the circle (2026-11-23, not sent)

Clients: Problems 46, 123 and 135 (client files unchanged). Continues PR 38 above. In
`Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.exists_lift` 58 → 12 lines; the statement is
unchanged; the module docstring lists the new theorem.

| Declaration | Content |
|---|---|
| `SphereLift.exists_lift_of_isOpen_union` | in any topological space covered by open `U`, `V` with preconnected nonempty `U ∩ V`, lifts of `f : X → Circle` on `U` and on `V` glue to a continuous global lift |
| `SphereLift.continuousOn_dite_compl_singleton` | a continuous function on `{q}ᶜ`, extended by `0` at `q`, is continuous on `{q}ᶜ` |

Build and axioms as for PR 90; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 94 (preparation): one kernel of the Landau approximate identity (2026-11-23, not sent)

Clients: `Analysis/SpecialFunctions/LandauKernelContDiff.lean` and Problem 14 (`Funktor/P14/`, `ScottishBook14`;
client files unchanged). In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of
`LandauKernel.eventually_norm_conv_sub_le` 58 → 15 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `LandauKernel.norm_kernel_smul_sub_le` | pointwise: if `‖ψ‖ ≤ M` and `ψ` moves by less than `ε` over distances `< d`, then `‖K z • (ψ (x - z) - ψ x)‖ ≤ ε K z + 2 M K z 1_{d ≤ ‖z‖}` |
| `LandauKernel.norm_conv_sub_le` | for a fixed kernel: `‖K * ψ (x) - ψ x‖ ≤ ε + 2 M n · tailMass N (d / R) / mass N` |

Build and axioms as for PR 90; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 95 (preparation): normalizing Lipschitz bounds in Orlicz's shift (2026-11-23, not sent)

Client: Problem 87 (`Funktor/ScottishBook87.lean`; client file unchanged). Continues PR 52 above. In
`MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of
`MeasureTheory.NonlinearInterpolation.shift_bound` 58 → 30 lines (with the 16-line statement); the statement is
unchanged; the auxiliary operator is passed to the interpolation hypothesis directly instead of through `set`.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.eLpNorm_inv_smul_le` | if `‖f‖_p ≤ M a` with `M ≤ s` and `s > 0`, then `‖s⁻¹ • f‖_p ≤ 1 · a` (any measure) |

Build and axioms as for PR 90; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 96 (preparation): one term of the domination argument for logarithms (2026-11-23, not sent)

Client: Problem 109 (`Funktor/ScottishBook109.lean`; client file unchanged). In
`Analysis/SpecialFunctions/Log/AlgebraicIndependence.lean` the proof of `LogIndependence.not_eventually_sum_eq_zero`
58 → 32 lines; the statement is unchanged.

| Declaration | Content |
|---|---|
| `LogIndependence.tendsto_dominated_term` | as `x → a⁺`, `(x - a)^e v(x) log(x - a)^j / log(x - a)^js` tends to `v(a)` if `j = js` (then `e = 0`) and to `0` otherwise, provided `j ≤ js` whenever `e = 0` |

Build and axioms as for PR 90; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 97 (preparation): thickenings and classes in disjoint open covers (2026-11-23, not sent)

Client: Problem 137 (`Funktor/P137/Grid.lean`; client file unchanged). In
`Topology/MetricSpace/DisjointOpenCover.lean` the proof of `Metric.exists_open_cover_of_inter_trans` 57 → 11
lines; the statement is unchanged; the module docstring lists the new theorems.

| Declaration | Content |
|---|---|
| `Metric.eventually_disjoint_thickening_of_isCompact` | in a finite family of compact sets of an extended metric space, all small enough thickenings of disjoint members are disjoint |
| `Metric.dist_lt_of_mem_thickening_of_meets` | if `A` and `B` both meet `C` and all three have diameter at most `δ`, points of the `r`-thickenings of `A` and `B` are at distance `< 2 r + 3 δ` (pseudometric spaces) |
| `Set.iUnion_eq_or_disjoint_of_trans` | for a symmetric transitive relation `R` and a family `V` with `V k`, `V l` disjoint whenever `¬ R k l`, the unions of `V` over two `R`-classes are equal or disjoint |

Build `--wfail` of the module and its clients (one build for PRs 97–105: 16 modules, 9226 jobs, 0 warnings; client axioms 12 / 12 standard); standard axioms; `#lint` on a copy of the file: 0 errors in
4 declarations.

## PR 98 (preparation): Fatou step and the power bound in Khintchin's theorem (2026-11-23, not sent)

Client: Problem 126 (`Funktor/ScottishBook126.lean`; client file unchanged). In `Probability/InfiniteVariance.lean`
the proof of `ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_not_memLp` 57 → 16 lines; the statement is
unchanged; the module docstring names the two new steps.

| Declaration | Content |
|---|---|
| `Complex.norm_pow_sq_le_exp` | `‖zⁿ‖² ≤ exp (-n (1 - ‖z‖²))` for every complex `z` |
| `ProbabilityTheory.InfiniteVariance.tendsto_mul_one_sub_norm_sq_φ` | for measurable `f ∉ L²`, `n (1 - ‖φ_f(1/√n)‖²) → ∞` (Fatou's lemma on `Ω × Ω`) |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 99 (preparation): the graph of happy simplices in Tucker's lemma (2026-11-23, not sent)

Clients: `Topology/BorsukUlam.lean` and through it `HamSandwich` and Problem 123 (client files unchanged). In
`Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.tucker_of_one_le` 57 → 16 lines; the statement is unchanged.
The final count now uses Mathlib's `SimpleGraph.exists_ne_odd_degree_of_exists_odd_degree` (no finite graph has
exactly one vertex of odd degree) instead of an explicit degree sum.

| Declaration | Content |
|---|---|
| `Tucker.adj_symm` | adjacency of happy simplices is symmetric |
| `Tucker.not_adj_self` | for `m ≥ 1` no happy simplex is adjacent to itself |
| `Tucker.zero_mem_happy` | the origin `{0}` is a happy simplex |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 100 (preparation): moving windows and the commutator trick for supports (2026-11-23, not sent)

Clients: `Topology/Homeomorph/Circle/Main.lean`, `Circle/Simple.lean` and Problem 29 (`Funktor/ScottishBook29Circle.lean`; client files unchanged). In
`Topology/Homeomorph/Circle/Short.lean` the proof of `HomeoCircle.Small.mem_of_short` 57 → 32 lines; the statement
is unchanged; the module docstring names the two new steps.

| Declaration | Content |
|---|---|
| `HomeoCircle.Small.exists_image_per_subset` | for `β - α < 1` and `0 < ε` a lift in `L` mapping `(α, β) + ℤ` into `(x₀ - ε, x₀ + ε) + ℤ` (translation and `exists_shrink`) |
| `HomeoCircle.Small.commutator_mem_of_suppIn` | if `g` moves a set `P` off itself, the commutator of two lifts in `L` supported in `P` lies in the subgroup generated by the `L`-conjugates of `g` |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 101 (preparation): Anderson's trick on an open interval (2026-11-23, not sent)

Clients: `Circle/Short.lean` and through it `Circle/Main.lean`, `Circle/Simple.lean` and Problem 29 (client files
unchanged; build together with PR 100). In `Topology/Homeomorph/Circle/Commutator.lean` the proof of
`HomeoCircle.AL.anderson_L` 58 → 27 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `HomeoCircle.AL.exists_commutator_Ioo` | an order automorphism of `(α, β)` fixing every point outside `(c', d')`, with `c' < d'` in `(α, β)`, is a commutator of two order automorphisms of `(α, β)` (transport by `L2.ioo` and `Anderson.exists_commutator`) |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 102 (preparation): contracting an open interval (2026-11-23, not sent)

Clients as for PR 100 (same file; this PR comes after PR 100). In `Topology/Homeomorph/Circle/Short.lean` the
proof of `HomeoCircle.Shrinker.exists_shrink` 57 → 34 lines; the statement is unchanged; the module docstring names
the new lemma.

| Declaration | Content |
|---|---|
| `HomeoCircle.Shrinker.exists_orderIso_Ioo_contract` | for `a < a' < m < b' < b` in `(u, v)` an order automorphism `σ` of `(u, v)` with `a' < σ a` and `σ b < b'` (a contraction about `m`, transported by `L2.ioo`) |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 103 (preparation): the push and the fixed-point case in simplicity for lifts (2026-11-23, not sent)

Clients: `Circle/Simple.lean` and Problem 29 (`Funktor/ScottishBook29Circle.lean`; client files unchanged; build
together with PRs 100–102). In `Topology/Homeomorph/Circle/Main.lean` the proof of `HomeoCircle.MainL.main`
58 → 29 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.MainL.exists_push_int` | for every `θ` a lift `b` supported in a window `(c, d) + ℤ` with `d - c < 1` and an integer `n` with `b n = θ` |
| `HomeoCircle.MainL.mem_of_map_zero` | if `g` moves a small window off itself, every lift fixing `0` lies in the subgroup generated by the `L`-conjugates of `g` (fragmentation and `Small.mem_of_short`) |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 104 (preparation): the one-sided cutoff as a glued function (2026-11-23, not sent)

Clients as for PR 103 (same file; this PR comes after PR 103). In `Topology/Homeomorph/Circle/Main.lean` the proof of
`HomeoCircle.F1.exists_cutoff` 60 → 17 lines; the statement is unchanged; the module docstring names the new
definition.

| Declaration | Content |
|---|---|
| `HomeoCircle.F1.cutoffFun` | the function equal to `σ` on `(-∞, t₀]`, affine with slope `k` on `[t₀, t₁]` and the identity on `(t₁, ∞)` |
| `HomeoCircle.F1.strictMono_cutoffFun` | it is strictly monotone when `t₀ < t₁`, `0 < k` and the affine piece ends at `t₁` |
| `HomeoCircle.F1.surjective_cutoffFun` | under the same hypotheses it is surjective |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 105 (preparation): descending through the covering in the isotopy of a lift (2026-11-23, not sent)

Clients: `Circle/Simple.lean` and Problem 29 (client files unchanged). In `Topology/Homeomorph/Circle/Descent.lean`
the proof of `HomeoCircle.Desc.iso_desc` 56 → 28 lines; the statement is unchanged. Bijectivity of each stage of the
isotopy now comes from `desc` itself: the stage `x ↦ (1 - t) x + t F x` is again a lift. The module docstring names
the new lemma.

| Declaration | Content |
|---|---|
| `HomeoCircle.Desc.exists_continuous_descend` | a continuous map on `X × ℝ` invariant under integer translations of the second variable descends through `p` to a continuous map on `X × S¹` |
| `HomeoCircle.Desc.strictMono_one_sub_mul_add_mul` | for `t ∈ [0, 1]` and strictly monotone `F`, `x ↦ (1 - t) x + t F x` is strictly monotone |

Build and axioms as for PR 97; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 106 (preparation): countably many strict steps of a closed antitone family (2026-11-23, not sent)

Clients: `Analysis/Normed/Module/SzlenkContinuousMap.lean`, `Analysis/Normed/Module/SzlenkLp.lean` and Problem 49 (`Funktor/ScottishBook49i.lean`, `Funktor/ScottishBook49iii.lean`); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.exists_lt_omega_one_iterate_eq_empty` 56 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TopologicalSpace.countable_setOf_nonempty_diff_succ` | in a second-countable space, an antitone family `s : ι → Set Z` of closed sets over a linear successor order has `s i \ s (Order.succ i)` nonempty for only countably many `i` |
| `Set.Countable.exists_lt_omega_one_notMem` | a countable set of ordinals misses some ordinal `β < ω₁` |

Build `--wfail` of the module and its clients (one build for PRs 106–111: 20 modules, 9241 jobs, 0 warnings; client axioms 10 / 10 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 42 declarations.

## PR 107 (preparation): hyperplanes as kernels and graphs over coordinates (2026-11-23, not sent)

Clients: Problem 41 (`Funktor/ScottishBook41.lean`; client file unchanged). In `Analysis/Normed/Module/SeparatedFamily.lean` the proof of `Submodule.exists_hyperplane_chart` 56 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Submodule.exists_eq_ker_of_finrank_add_one_eq` | in a finite-dimensional vector space, a subspace `V` with `finrank V + 1 = finrank E` is the kernel of a nonzero linear functional |
| `LinearMap.mem_ker_iff_eq_sum_of_apply_single_ne_zero` | if a functional `f` on `ι → K` has `f (Pi.single i 1) ≠ 0`, then `y ∈ ker f ↔ y i = ∑ j, (δ i j - f (Pi.single j 1) / f (Pi.single i 1)) * y j` |

Build and axioms as for PR 106; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 108 (preparation): one extension step of a power series (2026-11-23, not sent)

Clients: Problem 159 (`Funktor/ScottishBook159.lean`; client file unchanged). In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `exists_powerSeries_partialSums_near` 55 → 28 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `exists_powerSeries_extend_near` | for `h` continuous on `[0, 1]`, coefficients `b`, `m` and `δ > 0` there are `m' > m` and `b'` agreeing with `b` below `m` such that `∑_{k < m'} b' k xᵏ` is within `δ` of `h x - (h 0 - ∑_{k < m} b k 0ᵏ)` on `[0, 1]` |

Build and axioms as for PR 106; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 109 (preparation): Vitali's covering lemma for open intervals in measure form (2026-11-23, not sent)

Clients: Problem 157 (`Funktor/P157/Covering.lean`, through it `Funktor/P157/Step.lean`, `Funktor/P157/OMalley.lean`, `Funktor/P157/ApproxMax.lean`, `Funktor/ScottishBook157.lean`; client files unchanged). In `MeasureTheory/Covering/VitaliIntervals.lean` the proof of `Real.ofReal_mul_volume_biUnion_Ioo_le` 55 → 26 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `Real.exists_countable_pairwiseDisjoint_volume_biUnion_Ioo_le` | a family of nonempty open intervals `(a i, b i)`, `i ∈ s`, of bounded length has a countable disjoint subfamily `u ⊆ s` with `λ(⋃ i ∈ s, (a i, b i)) ≤ 4 ∑' i : u, λ((a i, b i))` |

Build and axioms as for PR 106; `#lint` on a copy of the file: 0 errors in 2 declarations.

## PR 110 (preparation): commutators in the kernel and the class induction for three homomorphisms (2026-11-23, not sent)

Clients: Problem 45 (`FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean`, through it `Funktor/Open/P45/Three.lean`; client files unchanged). In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.upperCentralSeries_eq_top_of_eventually_aux` 55 → 34 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `MonoidHom.commute_of_commutatorElement_mem_ker` | if the commutator `⁅g, x⁆` lies in the kernel of a group homomorphism `f`, then `f g` and `f x` commute |

Build and axioms as for PR 106; `#lint` on a copy of the file: 0 errors in 37 declarations.

## PR 111 (preparation): orthonormal extension and diagonal maps in the Dvoretzky–Rogers stretch (2026-11-23, not sent)

Clients: Problem 122 (`Funktor/ScottishBook122.lean`; client file unchanged). In `Analysis/Normed/DvoretzkyRogers.lean` the proof of `DvoretzkyRogers.exists_stretch` 55 → 30 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Orthonormal.exists_orthonormalBasis_extension_fin` | an orthonormal family `u : Fin k → F` with `k ≤ finrank 𝕜 F` (`RCLike 𝕜`) extends to an orthonormal basis `b` indexed by `Fin (finrank 𝕜 F)` with `b (Fin.castLE hk j) = u j` |
| `Matrix.toLin_diagonal_apply` | for a basis `b` over a commutative semiring, `Matrix.toLin b b (Matrix.diagonal d) x = ∑ i, (d i * b.repr x i) • b i` |

Build and axioms as for PR 106; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 112 (preparation): columns, weights and Fubini in the trace obstruction for `c₀` (2026-11-23, not sent)

Clients: Problem 153 (`Funktor/Goose/NoAP.lean`; client file unchanged). In `Analysis/Normed/Module/ApproximationProperty.lean` the proof of `ApproximationProperty.exists_c0_subspace_not_of_trace` 55 → 30 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ApproximationProperty.exists_isClosed_isSeparable_not_of_trace` | for countably many `vₚ → 0` in a Banach space `E` over a separable `RCLike` field and functionals `xₚ` with `∑ ‖xₚ‖ < ∞`, `∑ₚ xₚ(v_b) vₚ = 0` for all `b` and `∑ₚ xₚ(vₚ) ≠ 0`, `E` has a closed separable subspace without the approximation property |
| `ApproximationProperty.tsum_apply_c0` | for a summable family `f` in `c₀`, `(∑' p, f p) n = ∑' p, f p n` |
| `ApproximationProperty.tsum_tsum_mul_eq_tsum_prod` | for `W` absolutely summable on `Γ × P` and `F` bounded, `∑ₚ ∑_γ W γ p * F γ p = ∑_{(γ, p)} W γ p * F γ p` |
| `ApproximationProperty.exists_c0_columns` | the columns `n ↦ M n p` of a matrix bounded by `B ≥ 0` whose rows and columns tend to `0` uniformly are elements `vₚ ∈ c₀` with `‖vₚ‖ ≤ B` and `vₚ → 0` |
| `ApproximationProperty.exists_summable_norm_weightC0` | absolutely summable weights `W n p` on `ℕ × P` give functionals `xₚ(f) = ∑ₙ W n p * f n` on `c₀` with `∑ ‖xₚ‖ < ∞` |

Build `--wfail` of the module and its clients (one build for PRs 112–117: 20 modules, 9238 jobs, 0 warnings; client axioms 10 / 10 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 113 (preparation): closed isometric images and the Baire step of Mori's theorem (2026-11-23, not sent)

Clients: Problem 155 (`Funktor/ScottishBook155Separable.lean`; client file unchanged). In `Analysis/Normed/Affine/LocalIsometry.lean` the proof of `LocalIsometry.exists_isometricOn_ball_image_eq_ball` 55 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalIsometry.IsometricOn.isClosed_image` | a map isometric on a closed subset `S` of a complete metric space has closed image `h '' S` |
| `LocalIsometry.IsometricOn.image_ball_eq_ball` | if `h` is isometric on `D`, `x ∈ D`, `ball x r ⊆ D` and `ball (h x) r ⊆ h '' D`, then `h '' ball x r = ball (h x) r` |
| `LocalIsometry.exists_nonempty_interior_image_closedBall` | (Lindelöf and Baire) if a surjection `U` from a nonempty separable metric space onto a complete metric space maps every `closedBall x (ε x)`, `ε x > 0`, onto a closed set, then some `U '' closedBall x (ε x)` has nonempty interior |

Build and axioms as for PR 112; `#lint` on a copy of the file: 0 errors in 44 declarations.

## PR 114 (preparation): expansion, identity theorem and analytic domination for logarithms (2026-11-23, not sent)

Clients: Problem 109 (`Funktor/ScottishBook109.lean`; client file unchanged). In `Analysis/SpecialFunctions/Log/AlgebraicIndependence.lean` the proof of `LogIndependence.not_eventually_logEval_eq_zero` 57 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LogIndependence.not_eventually_sum_mul_log_pow_eq_zero` | if `u_j`, `j ∈ J` (nonempty), are analytic at `a` and none vanishes identically near `a`, then `∑ u_j(x) log(x - a)^j` is not identically zero on any right neighbourhood of `a` |
| `LogIndependence.logEval_eq_zero_iff_of_fin_zero` | with no variables, `logEval a Φ x = 0 ↔ Φ = 0` |
| `LogIndependence.logEval_eq_sum` | `logEval a Φ x = ∑_{j ∈ supp Ψ} logEval (Fin.tail a) (Ψ.coeff j) x * log(x - a₀)^j` for `Ψ = finSuccEquiv Φ` |
| `LogIndependence.eqOn_zero_of_eventually_logEval_eq_zero` | if `aᵢ ≤ b < c` for all `i` and `logEval a Φ` vanishes near `c`, it vanishes on `(b, ∞)` |

Build and axioms as for PR 112; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 115 (preparation): countable separated subsets and continuum many values on their closure (2026-11-23, not sent)

Clients: `Topology/Algebra/Group/BaireProduct.lean`, through it `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `exists_isGδ_isSeparable_continuum_le_mk_image` 54 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.exists_countable_subset_forall_exists_dist_lt` | if arbitrarily close to every point of a non-empty set `s` in a pseudometric space there is a point `y ∈ s` with `p y x`, then some countable non-empty `D ⊆ s` has the same property inside `D` |
| `continuum_le_mk_image_closure_inter` | for a `Gδ` set `s` in a complete metric space, `h` continuous on `s` into a second-countable Hausdorff space and a countable non-empty `D ⊆ s` such that arbitrarily close to every point of `D` there is a point of `D` with a different value of `h`, `𝔠 ≤ #(h '' (closure D ∩ s))` |

Build and axioms as for PR 112; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 116 (preparation): small closed balls, nested balls and round-by-round strategies of player I (2026-11-23, not sent)

Clients: Problem 43 (`Funktor/ScottishBook43.lean`; client file unchanged). In `Topology/Baire/BanachMazurGameOne.lean` the proof of `BanachMazur.exists_isWinningOne_of_isMeagre_inter` 53 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsOpen.exists_closedBall_subset_sdiff` | a nonempty open set `V` in a pseudometric space minus a closed nowhere dense set `F` contains a closed ball `closedBall c ρ` with `0 < ρ ≤ δ`, for any `δ > 0` |
| `Metric.nonempty_iInter_closedBall_of_tendsto` | in a complete pseudometric space, nested closed balls `closedBall (c n) (r n)` with `0 ≤ r n → 0` have nonempty intersection |
| `BanachMazur.exists_isStrategyOne_forall_isPlayOne_succ_subset` | a nonempty open first move `U` and a rule `g n V` choosing a nonempty open subset of every nonempty open `V` give a strategy `τ` of player I with `τ [] = U` and `v (n + 1) ⊆ g n (v n)` along every play `v` |

Build and axioms as for PR 112; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 117 (preparation): tube neighbourhoods of fibres and small neighbourhoods outside a Szlenk derivation (2026-11-23, not sent)

Clients: `Analysis/Normed/Module/SzlenkContinuousMap.lean`, `Analysis/Normed/Module/SzlenkLp.lean` and Problem 49 (`Funktor/ScottishBook49i.lean`, `Funktor/ScottishBook49iii.lean`); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.derivation_image_subset` 53 → 29 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `WeakDual.Szlenk.exists_isOpen_forall_norm_sub_le_of_notMem_derivation` | a point `x ∈ A` outside `derivation ε A` has an open weak-* neighbourhood `O` with `‖y - z‖ ≤ ε` for all `y, z ∈ A ∩ O` |
| `IsCompact.compl_image_diff_mem_nhds` | if `f` is continuous on a compact `K` into a Hausdorff space and an open `V` contains the fibre `K ∩ f ⁻¹' {b}`, then `(f '' (K \ V))ᶜ` is a neighbourhood of `b` |

Build and axioms as for PR 112; `#lint` on a copy of the file: 0 errors in 44 declarations.

## PR 118 (preparation): Arzelà-Ascoli for `1`-Lipschitz self-maps and closedness of `ℓ²`-splittings under uniform limits (2026-11-23, not sent)

Clients: `Topology/MetricSpace/L2Splitting/Diam.lean`, through it `Topology/MetricSpace/L2Splitting/Atomic.lean`, `Approx.lean`, `Basepoint.lean`, `Restrict.lean`, `Cancellation.lean` and Problem 77 (`Funktor/ScottishBook77Compact.lean`); client files unchanged. In `Topology/MetricSpace/L2Splitting/Compact.lean` the proof of `Metric.L2Splitting.exists_tendstoUniformly_subseq` 55 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.L2Splitting.exists_tendstoUniformly_subseq_of_lipschitzWith` | in a compact metric space every sequence of `1`-Lipschitz self-maps has a uniformly convergent subsequence |
| `Metric.L2Splitting.exists_fst_eq_snd_eq_of_tendstoUniformly` | if the projections of a sequence of splittings of a compact metric space converge uniformly to `f` and `g`, then `f`, `g` are the projections of a splitting |

Build `--wfail` of the module and its clients (one build for PRs 118–123: 34 modules, 9264 jobs, 0 warnings; client axioms 10 / 10 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 119 (preparation): homogenisation of a root and the two descent steps of lemma L* (2026-11-23, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Real.lean` and `RingTheory/MvPolynomial/Bertini/Zariski.lean`, through them `Bertini/Pencil.lean`, `Bertini/AffinePencil.lean`, `Bertini/Chart.lean`, `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Transcendental.lean` the proof of `Bertini.mem_adjoin_of_isAlgebraic` 53 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero` | if `Q ≠ 0` and `P / Q` is a root of `B` with `deg B ≤ D`, then `∑_{j ≤ D} b_j P^j Q^(D - j) = 0` (converse of `isAlgebraic_div_of_sum_coeff_mul_pow_eq_zero`) |
| `Bertini.exists_sum_map_coeff_mul_pow_eq_zero_of_isAlgebraic` | for `K ⊆ L ⊆ M`, `τ` algebraically independent over `L` and `p q : L[T]` with `q(τ) ≠ 0`: if `p(τ) / q(τ)` is algebraic over `K[τ]`, then `∑_{j ≤ D} A_j p^j q^(D - j) = 0` for some nonzero `A ∈ K[T][X]` of degree at most `D` |
| `Bertini.div_mem_adjoin_of_map_mul_eq` | for `τ` algebraically independent over `K ⊆ L`, `p q : L[T]` with `q(τ) ≠ 0` and `p' q' : K[T]` with `q' ≠ 0`: `p' q = q' p` implies `p(τ) / q(τ) ∈ K(τ)` |

Build and axioms as for PR 118; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 120 (preparation): finitely generated closures under products and conjugation, and the knots in standard coordinates (2026-11-23, not sent)

Clients: `Topology/Order/UnitIntervalSchreier.lean` and through it Problem 111 (`Funktor/ScottishBook111.lean`); client files unchanged. In `Order/Hom/RealSchreier.lean` the proof of `OrderIso.RealSchreier.exists_finite_closure_of_seq` 53 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Subgroup.exists_finite_forall_mul_mem_closure` | if the families `g i` and `h i` lie in finitely generated subgroups, then so does `g i * h i` |
| `Subgroup.exists_finite_forall_conj_mem_closure` | if the family `g i` lies in a finitely generated subgroup, then so does `c * g i * c⁻¹` for a fixed `c` |
| `OrderIso.RealSchreier.knotSeq_spec_conj` | if `Φ k = knotSeq f k` for all `k : ℤ` and `n ≤ max j (-j - 1)`, then `Φ⁻¹ * f n * Φ` moves `4 j + 1` above `4 j` and `4 j + 2` below `4 j + 3` |

Build and axioms as for PR 118; `#lint` on a copy of the file: 0 errors in 57 declarations.

## PR 121 (preparation): bidual elements of `ℓ²` represented coordinatewise, and `a ≤ c √a ⇒ a ≤ c²` (2026-11-23, not sent)

Clients: `Analysis/Normed/Module/SzlenkLp.lean` and through it Problem 49 (i) (`Funktor/ScottishBook49i.lean`; client files unchanged). In `Analysis/Normed/Module/Reflexive.lean` the proof of `NormedSpace.isReflexive_lp` 53 → 12 lines; the statement is unchanged; the module docstring names the new lemmas. The closing estimate of `NormedSpace.sum_sq_norm_comp_single_le` now also uses `Real.le_sq_of_le_mul_sqrt` (50 → 43 lines; statement unchanged).

| Declaration | Content |
|---|---|
| `NormedSpace.IsReflexive.exists_forall_apply_eq_comp` | if `E` is reflexive, `Φ` is in the bidual of `F` and `T : F →L[𝕜] E`, then some `x : E` satisfies `g x = Φ (g ∘L T)` for every functional `g` on `E` |
| `Real.le_sq_of_le_mul_sqrt` | if `0 ≤ a` and `a ≤ c * √a`, then `a ≤ c ^ 2` |
| `NormedSpace.sum_sq_norm_le_of_forall_apply_eq` | if `g (x i) = Φ (g ∘L lpEval i)` for a bidual element `Φ` of `ℓ²` and all `i`, `g`, then `∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖Φ‖ ^ 2` for every finite `s` |

Build and axioms as for PR 118; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 122 (preparation): distance to the eventual value and agreement classes in the countable embedding (2026-11-23, not sent)

Clients: Problem 58 (`Funktor/Open/P58/NotScattered.lean` and through it `CountableB.lean`, `GoodFlat.lean`, `InfiniteRank.lean`, `LimitRank.lean`, `SmallRank.lean` in `Funktor/Open/P58/`; client files unchanged). In `Topology/MetricSpace/CountableEmbedding.lean` the proof of `Real.CountableEmbedding.exists_isEmbedding_of_cuts` 52 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.CountableEmbedding.dist_apx_lt_rad` | if the approximating maps are constant at `x` from level `N` on, then `dist (F N x) (F n x) < r n` for every `n` |
| `Real.CountableEmbedding.agree_iff_dist_apx_lt` | if the approximating maps are constant at `x'` from level `N` on, then `x` and `x'` agree to level `n` iff `dist (F N x') (F n x) < r n` |

The triangle-inequality steps of the main proof now use `dist_triangle_left` and `dist_triangle_right` inside `linarith`. Build and axioms as for PR 118; `#lint` on a copy of the file: 0 errors in 48 declarations.

## PR 123 (preparation): homotopy lifting to a degree-one map and lifts from continuous injective maps (2026-11-23, not sent)

Clients: `Topology/Homeomorph/Circle/Simple.lean` and Problem 29 (`Funktor/ScottishBook29Circle.lean`; client files unchanged). In `Topology/Homeomorph/Circle/Descent.lean` the proof of `HomeoCircle.Desc.exists_lift` 52 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Desc.sub_eq_sub_of_p_eq` | two continuous paths `g₁ g₂ : [0, 1] → ℝ` with `p (g₁ t) = p (g₂ t)` for all `t` satisfy `g₁ 1 - g₂ 1 = g₁ 0 - g₂ 0` |
| `HomeoCircle.Desc.injective_of_p_comp_eq` | a map `f : ℝ → ℝ` with `f (x + 1) = f x + 1` and `p (f x) = h (p x)` for an injective `h` of `S¹` is injective |
| `HomeoCircle.Desc.exists_isLift_coe_eq` | a continuous injective `f : ℝ → ℝ` with `f (x + 1) = f x + 1` is the coercion of a lift `F : ℝ ≃o ℝ` |
| `HomeoCircle.Desc.Iso.exists_continuous_lift` | (homotopy lifting for `p`) a homeomorphism `h` of `S¹` isotopic to the identity is covered by a continuous `f : ℝ → ℝ` with `f (x + 1) = f x + 1` and `p (f x) = h (p x)` |

Build and axioms as for PR 118; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 124 (preparation): smooth approximation by self-maps of the ball and a positive displacement bound on compact sets (2026-11-23, not sent)

Clients: `Topology/FixedPoint/BrouwerConvex.lean` and `Topology/FixedPoint/Kakutani.lean`, through them `Topology/FixedPoint/Tychonoff.lean`, `Topology/LebesgueCoveringDimensionSquare.lean` and Problems 36, 42, 54 (`Funktor/ScottishBook36.lean`, `Funktor/ScottishBook42.lean`, `Funktor/ScottishBook54.lean`); client files unchanged. In `Topology/FixedPoint/Brouwer.lean` the proof of `Brouwer.exists_fixedPoint_closedBall` 52 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsCompact.exists_pos_forall_le_norm_sub` | a map continuous on a compact set `K` of a normed group without fixed points in `K` satisfies `δ ≤ ‖f x - x‖` on `K` for some `δ > 0` |
| `Brouwer.norm_inv_one_add_smul_le_one` | if `‖y‖ ≤ 1` and `‖z - y‖ < ε`, then `‖(1 + ε)⁻¹ • z‖ ≤ 1` and `‖(1 + ε)⁻¹ • z - y‖ < 2 ε` |
| `Brouwer.exists_contDiff_mapsTo_approx_on_closedBall` | a continuous self-map of the closed unit ball is uniformly approximated on the ball by smooth self-maps of the ball |

Build `--wfail` of the module and its clients (one build for PRs 124–129: 36 modules, 9242 jobs, 0 warnings; client axioms 14 / 14 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 125 (preparation): constant-on-pieces maps of disjoint families and the Baire property of their preimages (2026-11-23, not sent)

Clients: `Topology/Baire/KuratowskiPartitionContinuum.lean` and `Topology/Algebra/Group/BaireProduct.lean`, through them `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`); client files unchanged. In `Topology/Baire/KuratowskiPartition.lean` the proof of `exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint` 52 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.preimage_inter_iUnion_eq_biUnion` | if `h = c i` on every `A i`, then `h ⁻¹' Z ∩ ⋃ i, A i = ⋃ i ∈ {i ∣ c i ∈ Z}, A i` |
| `BaireMeasurableSet.preimage_of_inter` | if `S` has the Baire property, `h` is constant outside `S` and `h ⁻¹' Z ∩ S` has the Baire property, then so does `h ⁻¹' Z` |
| `exists_forall_mem_eq_of_pairwise_disjoint` | pairwise disjoint sets `A i` in a nonempty type admit a map with a constant value `c i ∈ A i` on every `A i` and a constant value outside `⋃ i, A i` |

Build and axioms as for PR 124; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 126 (preparation): the degree count in `M[X] / (p)` and a factor of full degree over a finite extension (2026-11-23, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Pencil.lean`, through it `Bertini/AffinePencil.lean`, `Bertini/Chart.lean`, `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Absolute.lean` the proof of `Bertini.exists_compositum` 52 → 25 lines and the proof of `Bertini.irreducible_map_of_algClosedIn_functionField` 50 → 19 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `AdjoinRoot.aeval_root_map` | a polynomial `p` over `R` vanishes at the root of `AdjoinRoot (p.map (algebraMap R S))` |
| `Bertini.finrank_le_natDegree_minpoly_adjoin_root` | for `k ⊆ Q ⊆ M = Q(η)` finite over `Q` and `p` over `k` irreducible over `M` with root `θ` in `N = M[X] / (p)`, `[M : Q]` is at most the degree of `η` over `Q(θ)` |
| `Bertini.le_natDegree_or_le_natDegree_of_mul_eq_map` | if `k` is algebraically closed in `N = Q(η)`, `[N : Q] = deg G`, `G(η) = 0` and `G = A₀ B₀` with monic `A₀, B₀` over `E[x']`, `E / k` finite, then `deg G ≤ deg A₀` or `deg G ≤ deg B₀` |

Build and axioms as for PR 124; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 127 (preparation): continuity of line derivatives, smooth coordinate lines and integration by parts on one line (2026-11-23, not sent)

Clients: Problem 14 (`Funktor/P14/Approx.lean`, `Average.lean`, `Convergence.lean`, `Polynomial.lean`, `Funktor/ScottishBook14.lean`); client files unchanged. In `MeasureTheory/Function/AbsolutelyContinuousOnLines/WeakDeriv.lean` the proof of `MeasureTheory.AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg_succ` 52 → 28 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContDiff.continuous_lineDeriv` | for a `C¹` map `φ` and a fixed direction `v`, `x ↦ lineDeriv ℝ φ x v` is continuous |
| `contDiff_insertNth` | the coordinate line `t ↦ i.insertNth t y` in `ℝⁿ⁺¹` is `Cᵏ` for every `k` |
| `MeasureTheory.IntegrableOn.integrable_mul_of_forall_notMem_eq_zero` | if `f` is integrable on a compact `K` and `g` is continuous and vanishes outside `K`, then `f * g` is integrable |
| `AbsolutelyContinuousOnInterval.integral_insertNth_mul_lineDeriv_eq_neg` | if `t ↦ u (i.insertNth t y)` is absolutely continuous on `[c, d]` and the `C¹` function `φ` has `i`-th coordinate in `(c, d)` on its support, then `∫ u ∂ᵢφ = -∫ ∂ᵢu φ` along that line |

Build and axioms as for PR 124; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 128 (preparation): composing an involution with a swap of fixed points and one step of the greedy involution (2026-11-23, not sent)

Clients: `Topology/Algebra/Group/PermNat.lean` and through it Problem 96 (`Funktor/P96/Kallman.lean`, `Funktor/P96/LocallyCompact.lean`); client files unchanged. In `Combinatorics/GreedyInvolution.lean` the proof of `Equiv.Perm.GreedyInvolution.good_extend` 52 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Equiv.Perm.involutive_swap_mul` | if `g` is an involution fixing `a` and `b`, then `swap a b * g` is an involution |
| `Equiv.Perm.swap_mul_apply_of_mapsTo` | if `g` maps `D` into itself and `a, b ∉ D`, then `(swap a b * g) x = g x` for `x ∈ D` |
| `Equiv.Perm.swap_mul_mapsTo_insert` | if `g` maps `D` into itself and fixes `a` and `b`, then `swap a b * g` maps `D ∪ {a, b}` into itself |
| `Equiv.Perm.GreedyInvolution.Good.avoid_insert` | pairing a fresh `n ∉ D` with a point `b ∉ D` unrelated (in both directions) to `n` and to `D` maps no related pair of `D ∪ {n, b}` to a related pair |

Build and axioms as for PR 124; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 129 (preparation): real roots of `a t² + t + b` and Pythagoras along a line (2026-11-23, not sent)

Clients: Problem 154 (`Funktor/ScottishBook154.lean`); client files unchanged. In `Analysis/InnerProductSpace/AdaptedOrthogonal.lean` the proof of `AdaptedOrthogonal.exists_quadratic` 52 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_mul_sq_add_add_eq_zero` | for real `a, b` with `4ab ≤ 1` (including `a = 0`) some `t` satisfies `a t² + t + b = 0` |
| `norm_add_smul_sq_of_inner_eq_zero` | in a real inner product space, `⟪u, v⟫ = 0` implies `‖u + t • v‖² = ‖u‖² + t² ‖v‖²` |

Build and axioms as for PR 124; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 130 (preparation): functionals vanishing on indicators vanish on countably-valued functions (2026-11-23, not sent)

Clients: Problem 10 (`Funktor/ScottishBook10.lean`, `Funktor/ScottishBook10General.lean`); client files unchanged. In `Topology/Algebra/Module/SeqContinuousPi.lean` the proof of `LinearMap.eq_zero_of_seqContinuous_of_forall_indicator` 51 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `tendsto_intFloor_mul_div_add_one` | for real `a`, the lower approximations `⌊(n + 1) a⌋ / (n + 1)` tend to `a` |
| `LinearMap.apply_comp_eq_zero_of_forall_indicator` | a sequentially continuous linear functional on `ι → ℝ` vanishing on all indicators `1_A` vanishes on every `c ∘ φ` with `φ : ι → ℕ` (every function with countably many values) |

Build `--wfail` of the module and its clients (one build for PRs 130–141: 48 modules, 9252 jobs, 0 warnings; client axioms 15 / 15 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 35 declarations.

## PR 131 (preparation): evaluated algebraic dependence via transcendence degree of a localization (2026-11-23, not sent)

Clients: Problem 109 (`Funktor/ScottishBook109.lean`; client file unchanged). In `RingTheory/MvPolynomial/EvalRelation.lean` the proof of `EvalRelation.exists_relation` 51 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `EvalRelation.map_ne_zero_of_mem_closure` | a monoid hom into a nontrivial monoid with zero without zero divisors that does not vanish on `s` does not vanish on `Submonoid.closure s` |
| `EvalRelation.trdeg_localization` | a localization of `𝕜[X₁, …, Xₙ]` at a submonoid of non-zero-divisors has transcendence degree `n` over `𝕜` |
| `EvalRelation.exists_aeval_eq_zero_of_trdeg_eq` | in a `𝕜`-algebra of transcendence degree `n`, any `n + 1` elements satisfy a nonzero polynomial relation |
| `EvalRelation.liftAlgHom_mk'` | the extension of evaluation at `w` to `Localization M` (elements of `M` nonzero at `w`) sends `P / Q` to `P(w) / Q(w)` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 132 (preparation): Chebyshev and Borel–Cantelli for partial sums along the squares (2026-11-23, not sent)

Clients: Problems 4, 17 and 116 (`Funktor/ScottishBook4.lean`, `Funktor/ScottishBook17.lean`, `Funktor/ScottishBook116.lean`); client files unchanged. In `Probability/StrongLaw/Bounded.lean` the proof of `ProbabilityTheory.ae_tendsto_avg_zero_of_bounded_of_variance_le` 51 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ProbabilityTheory.ae_eventually_abs_lt_of_summable_variance_div_sq` | (Chebyshev and Borel–Cantelli) centred square-integrable `Zₘ` with `∑ₘ Var Zₘ / aₘ² < ∞`, `aₘ > 0`, satisfy almost surely `|Zₘ| < aₘ` for all large `m` |
| `ProbabilityTheory.ae_eventually_abs_sum_range_sq_lt` | for centred square-integrable `Yᵢ` with `Var Sₙ ≤ n C²` and `ε > 0`, almost surely `|S_{(m + 1)²}| < ε (m + 1)²` for all large `m` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 8 declarations.

## PR 133 (preparation): countably generated translation filters and the diagonal choice in the reduced power (2026-11-23, not sent)

Clients: Problem 45 (`FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean`, through it `Funktor/Open/P45/Three.lean`; client files unchanged). In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.exists_filter_germ` 51 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Filter.neBot_countableGenerate_range` | the filter countably generated by a family of sets `f i` on a nonempty type is nontrivial if every countable subfamily `f (s n)` has a common point |
| `Filter.tendsto_mul_right_countableGenerate` | in a semigroup, the filter countably generated by the sets `{x \| x * q ∈ R}` is invariant under every right translation `(· * g)` |
| `exists_seq_forall_eventually_mul_mem` | (diagonal choice) if every finite subset of `P` has a left translate inside `S`, then for every countable family of sequences `Q i` one sequence `r` satisfies `r k * Q i k ∈ S` for all large `k`, for each `i` |
| `Filter.Germ.mapMonoidHom_mul_mul_eq_one_iff` | the pointwise product of three homomorphisms induced on germs is `1` at the germ of a sequence `u` iff `a (u i) * b (u i) * c (u i) = 1` eventually |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 41 declarations.

## PR 134 (preparation): lower bound for the variation by separated values on a finite set (2026-11-23, not sent)

Clients: Problem 93 (`Funktor/ScottishBook93.lean`; client file unchanged). In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `LipschitzCurve.card_sub_one_mul_le_eVariationOn` 51 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `eVariationOn.natCast_card_sub_one_mul_le` | if the values of `f : α → F` (`α` linearly ordered, `F` pseudo-emetric) at distinct points of a finite set `T ⊆ s` are at extended distance at least `ε`, then `(#T - 1) * ε ≤ eVariationOn f s` |
| `eVariationOn.ofReal_card_sub_one_mul_le` | the same with real `ε ≥ 0` and `dist` for a map into a pseudometric space: `ENNReal.ofReal ((#T - 1) * ε) ≤ eVariationOn f s` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 135 (preparation): cosets of an open subgroup, neighbourhoods of `1` in it, and the local-constancy criterion for three homomorphisms (2026-11-23, not sent)

Clients: Problem 45 (`Funktor/Open/P45/Three.lean`; client file unchanged). In `Topology/Algebra/Group/ThreeHomomorphisms.lean` the proof of `MonoidHom.eventually_mul_mul_eq_of_isNilpotent` 50 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Subgroup.exists_mem_mul_eq_of_dense` | in a topological group with a dense set `R` and an open subgroup `Q`, every `h` is `g * q` with `g ∈ R` and `q ∈ Q` |
| `Subgroup.eventually_nhds_one_iff` | for an open subgroup `Q`, a property of `P` holds near `1` in `Q` iff it holds near `1` in `P` |
| `MonoidHom.apply_eq_of_mul_mul_eq` | if `a (g * y) * b (g * y) * c (g * y) = a g * b g * c g`, then `a y = b g * (b y * (c g * c y * (c g)⁻¹))⁻¹ * (b g)⁻¹` |
| `MonoidHom.eventually_mul_mul_eq_iff` | if the product `a * b * c` is eventually constant along `g * y` (for `y` along a filter `l`), then for every `q` it is eventually constant along `g * q * y` iff `b (q * y) * c (g * (q * y) * g⁻¹) = b y * c (g * y * g⁻¹) * (b q * c (g * q * g⁻¹))` eventually |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 136 (preparation): second-order Taylor bounds for `e^{iu}` and `e^{-u²/2}` (2026-11-23, not sent)

Clients: `Probability/Lacunary/CharFun.lean`, `Probability/Lacunary/Law.lean` and Problems 130 and 161 (`Funktor/ScottishBook130.lean` with `Funktor/P130/*.lean`, `Funktor/ScottishBook161.lean`; client files unchanged). In `Probability/Lacunary/Estimates.lean` the proof of `Lacunary.norm_exp_mul_I_sub_le` 50 → 16 lines; the statement is unchanged; the module docstring names the new lemmas. One proof line of `Lacunary.integral_sq_sum_cos` over 100 characters is rewrapped (statement unchanged).

| Declaration | Content |
|---|---|
| `Lacunary.norm_exp_mul_I_sub_quadratic_le` | for real `u` with `\|u\| ≤ 1`, `‖e^{iu} - (1 + iu - u²/2)‖ ≤ (2/9) \|u\|³` |
| `Lacunary.abs_exp_neg_sq_div_two_sub_le` | for real `u` with `\|u\| ≤ 1`, `\|e^{-u²/2} - 1 + u²/2\| ≤ \|u\|³ / 4` |
| `Lacunary.norm_one_add_mul_I_le` | for every real `u`, `‖1 + iu‖ ≤ 1 + \|u\|` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 137 (preparation): Cantor scheme from a splitting procedure (2026-11-23, not sent)

Clients: `Topology/Baire/KuratowskiPartition.lean`, `Topology/Baire/KuratowskiPartitionContinuum.lean`, `Topology/Algebra/Group/{BaireProduct, BorelProduct, NilpotentByCountable, ThreeHomomorphisms}.lean` and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Borel.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`; client files unchanged). In `MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of `Continuous.exists_nat_bool_injective_comp` 50 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `CantorScheme.exists_continuous_injective_comp` | a Cantor scheme `A : List β → Set α` on a complete pseudometric space with nonempty sets, closures of children inside parents, vanishing diameter and pairwise disjoint images of children under `h` induces a continuous `φ : (ℕ → β) → α` with `h ∘ φ` injective |
| `CantorScheme.exists_nat_bool_injective_comp_of_split` | if a property `p` of closed nonempty subsets of a complete pseudometric space holds for `univ` and every set with `p` contains two sets with `p` of diameter at most any `ε > 0` with disjoint images under `h`, then some continuous `φ : (ℕ → Bool) → α` has `h ∘ φ` injective |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 138 (preparation): left-invariant means from invariant linear functionals and Hahn–Banach for `upper` (2026-11-23, not sent)

Clients: `Analysis/InnerProductSpace/PlaneIsometryMean.lean`, `MeasureTheory/OuterMeasure/InvariantExtension.lean` and Problem 169 (`Funktor/ScottishBook169.lean`; client files unchanged). In `GroupTheory/InvariantMean.lean` the proof of `LeftInvariantMean.nonempty_of_comm` 50 → 5 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LeftInvariantMean.ofLinearMap` | a linear functional `L` on the bounded real functions on `G` with `L f ≤ M` whenever `f ≤ M` pointwise and `L (f (h * ·)) = L f` for all `h` is a left-invariant mean (extended by `0` to unbounded functions) |
| `LeftInvariantMean.apply_mul_left_eq_of_le_upper` | a linear functional on the bounded functions dominated by `upper` satisfies `L (f (h * ·)) = L f` |
| `LeftInvariantMean.exists_linearMap_le_upper` | (Hahn–Banach) on a commutative group some linear functional on the bounded functions is dominated by the sublinear functional `upper` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 61 declarations.

## PR 139 (preparation): images of conjugate closures under homomorphisms and descent of non-translations (2026-11-23, not sent)

Clients: Problem 29 (`Funktor/ScottishBook29Circle.lean`; client file unchanged). In `Topology/Homeomorph/Circle/Simple.lean` the proof of `HomeoCircle.mem_closure_conj` 49 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.NC.conjClosure_le` | for `g ∈ H`, the subgroup generated by the `H`-conjugates of `g` is contained in `H` |
| `HomeoCircle.NC.map_mem_of_mem_conjClosure` | a homomorphism `φ : H →* K` maps the subgroup generated by the `H`-conjugates of `g ∈ H` into every subgroup `T ≤ K` containing all `φ k * φ g * (φ k)⁻¹` |
| `HomeoCircle.Desc.exists_apply_ne_add_int_of_desc_ne_one` | if the descent of a lift `F` is not the identity of `S¹`, then `F x₀ ≠ x₀ + m` for some `x₀` and all `m : ℤ` |
| `HomeoCircle.descHom_addRight_int` | the descent of the integer translation `x ↦ x + m` is the identity of `S¹` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 140 (preparation): continuum many values of Borel maps with uncountable range (2026-11-23, not sent)

Clients: `Topology/Baire/KuratowskiPartitionContinuum.lean` and `Topology/Algebra/Group/BaireProduct.lean`, through them `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`); client files unchanged. In `Topology/Baire/KuratowskiPartition.lean` the proof of `Cardinal.continuum_le_mk_image_of_isGδ` 49 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.range_piecewise_const_eq_image` | for `a ∈ s`, the map equal to `f` on `s` and to the constant `f a` off `s` has range `f '' s` |
| `not_countable_image_of_forall_isMeagre_inter_preimage` | if `B` is not meagre and every fibre `B ∩ h⁻¹' {z}` is meagre, then `h '' B` is uncountable |
| `Measurable.continuum_le_mk_range` | a Borel measurable map from a Polish space to a Hausdorff space with second-countable uncountable range satisfies `𝔠 ≤ #(range h)` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 141 (preparation): pointwise descent of rational functions with algebraic values (2026-11-23, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Real.lean` and `RingTheory/MvPolynomial/Bertini/Zariski.lean`, through them `Bertini/Pencil.lean`, `Bertini/AffinePencil.lean`, `Bertini/Chart.lean`, `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Transcendental.lean` the proof of `Bertini.exists_descent` 49 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.eval_coeffMap_eq_mul_of_eval_eq` | if `p(a) = v q(a)` with `v ∈ k` at a point `a ∈ k^ι`, then `p'(a) = v q'(a)` for the polynomials `p'`, `q'` obtained by applying a `k`-linear functional `φ : F → k` to the coefficients |
| `Bertini.isAlgebraic_eval_div_of_sum_eq_zero` | if `∑ j, A_j p^j q^(D - j) = 0` with `A_j ∈ k[T]` and `deg A ≤ D`, then at every point `a ∈ k^ι` with `q(a) ≠ 0` and `A_j(a) ≠ 0` for some `j` the value `p(a) / q(a)` is algebraic over `k` |
| `Bertini.eval_map_coeffMap_mul_sub_eq_zero` | if `k` is algebraically closed in `F`, `q(a) ≠ 0` and `p(a) / q(a)` is algebraic over `k`, then `p' q - q' p` vanishes at `a` |

Build and axioms as for PR 130; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 142 (preparation): Steinitz lemma with a nonzero sum for a finite type (2026-11-23, not sent)

Clients: `Analysis/Normed/LevySteinitz.lean` and, through it, Problem 106 (`Funktor/ScottishBook106FiniteDim.lean`); client files unchanged. In `Analysis/Normed/Steinitz.lean` the proof of `Steinitz.exists_list_finset` 49 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Steinitz.sum_sub_inv_card_smul_sum` | subtracting the average `(#ι)⁻¹ • ∑ j, v j` from every vector of a finite family `v : ι → E` gives a family with sum zero |
| `List.toFinset_map_subtype_val` | a list `l` of elements of the subtype of a finset `A` with `l.toFinset = univ` satisfies `(l.map Subtype.val).toFinset = A` |
| `Steinitz.exists_list_of_norm_le_of_sum` | vectors `vᵢ` (`i : ι`, `ι` finite) of norm at most `δ` with sum `S` can be listed so that the `k`-th partial sum is within `d (δ + ‖S‖ / #ι)` of `(k / #ι) S` |

Build `--wfail` of the module and its clients (one build for PRs 142–150: the 9 changed modules and every module of the repository that imports them, 45 modules, 9247 jobs, 0 warnings; client axioms 15 / 15 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 143 (preparation): Kulesza's 1.3.3 for open partitions and clopen sets (2026-11-23, not sent)

Clients: Problem 127 (`Funktor/P127/Kulesza.lean`); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.not_clopenSeparated` 48 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `KuleszaSpace.not_coneIn_of_isOpen` | under the hypotheses of `exists_step`, if `E3` is the union of two disjoint open sets `U j`, no point `a ∉ B` carries cones over `[a]` on uncountably full sets inside both `U j` (`exists_step` extends `[a]` forever, against `not_forall_coneIn`) |
| `KuleszaSpace.not_coneIn_of_isClopen` | the same for a clopen set `U₀` of `E3` and its complement |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 73 declarations.

## PR 144 (preparation): integer distance and the window estimate for circle lifts (2026-11-23, not sent)

Clients: `Topology/Homeomorph/Circle/Main.lean`, through it `Topology/Homeomorph/Circle/Simple.lean` and Problem 29 (`Funktor/ScottishBook29Circle.lean`); client files unchanged. In `Topology/Homeomorph/Circle/Short.lean` the proof of `HomeoCircle.Win.exists_window` 48 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Win.exists_pos_forall_le_abs_sub_intCast` | a real number `t` that is not an integer has some `δ > 0` with `δ ≤ |t - m|` for every integer `m` |
| `HomeoCircle.Win.notMem_per_of_forall_le_abs` | if `g ∈ L`, `g x₀ - x₀` is at distance at least `δ` from every integer, `ε ≤ δ / 3` and `g` maps the `ε`-ball around `x₀` into the `δ / 3`-ball around `g x₀`, then `g` maps the window `(x₀ - ε, x₀ + ε) + ℤ` off itself |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 145 (preparation): clopen separation from disjoint open covers (2026-11-23, not sent)

Clients: `Topology/MetricSpace/KuleszaSpace.lean`, `Funktor/P127/ClopenSeparation.lean`, `Funktor/P127/Kulesza.lean` and `Funktor/ScottishBook127.lean`; client files unchanged. In `Topology/ClopenSeparation.lean` the proof of `ClopenSeparated.of_disjoint_refinement` 48 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TopologicalSpace.IsTopologicalBasis.exists_isClopen_mem_disjoint_or_disjoint` | in a space with a base of clopen sets, every point lies in a clopen set missing one of two disjoint closed sets `F`, `G` |
| `isClopen_sUnion_of_pairwiseDisjoint` | the union of any subfamily of a cover of `X` by pairwise disjoint open sets is clopen |
| `exists_isClopen_of_pairwiseDisjoint_cover` | a cover of `X` by pairwise disjoint open sets, each missing `F` or missing `G`, gives a clopen set containing `F` and missing `G` |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 146 (preparation): partial sums between consecutive squares in the bounded strong law (2026-11-23, not sent)

Clients: `Funktor/ScottishBook4.lean`, `Funktor/ScottishBook17.lean` and `Funktor/ScottishBook116.lean`; client files unchanged. In `Probability/StrongLaw/Bounded.lean` the proof of `ProbabilityTheory.tendsto_avg_of_tendsto_avg_sq` 48 → 22 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `ProbabilityTheory.abs_sum_range_le_abs_sum_range_sqrt_sq_add` | if `|yᵢ| ≤ C` for all `i`, then `|∑_{i<n} yᵢ| ≤ |∑_{i<⌊√n⌋²} yᵢ| + 2 ⌊√n⌋ C` |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 147 (preparation): the three factors of the real Schreier decomposition (2026-11-23, not sent)

Clients: `Topology/Order/UnitIntervalSchreier.lean` and `Funktor/ScottishBook111.lean`; client files unchanged. In `Order/Hom/RealSchreier.lean` the proof of `OrderIso.RealSchreier.exists_eq_mul_mul` 48 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OrderIso.RealSchreier.exists_supportedOn_blocks_eq` | if `f` moves `4 j + 1` above `4 j` and `4 j + 2` below `4 j + 3` for every `j` with `n ≤ max j (-j - 1)`, then some `g` supported on `blocks` agrees with `f` on `[4 j + 1, 4 j + 2]` for all these `j` |
| `OrderIso.RealSchreier.exists_le_max_mem_Icc_of_notMem` | a point outside `blocksAddTwo` and outside `[-4 n - 3, 4 n + 2]` lies in `[4 m + 1, 4 m + 2]` for some `m` with `n ≤ max m (-m - 1)` |
| `OrderIso.RealSchreier.exists_eq_mul_of_apply_eq_self` | if `r` fixes `[4 j + 1, 4 j + 2]` pointwise for every `j` with `n ≤ max j (-j - 1)`, then `r = h * k` with `h` supported on `blocksAddTwo` and `k` supported on a compact interval |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 60 declarations.

## PR 148 (preparation): inductive steps of the Lazard–Leibman closure for filtered polynomial maps (2026-11-23, not sent)

Clients: `GroupTheory/ThreeHomomorphisms.lean` and `Topology/Algebra/Group/PolynomialMap.lean`, through them `Topology/Algebra/Group/BaireProduct.lean`, `Topology/Algebra/Group/BorelProduct.lean`, `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Borel.lean`, `Funktor/Open/P45/Nilpotent.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`); client files unchanged. In `GroupTheory/PolynomialMap.lean` the proof of `Group.IsFilteredPolynomialMap.closed_of_forall_gt` 48 → 5 lines; the statement is unchanged; the module docstring names the new lemmas (and an over-long docstring line is rewrapped).

| Declaration | Content |
|---|---|
| `Group.IsFilteredPolynomialMap.commutator_of_closed` | if the closure properties hold at level `m + 1`, then `⁅φ, ψ⁆` is polynomial shifted by `m = i + j` for `φ` shifted by `i` and `ψ` shifted by `j ≥ 1` |
| `Group.IsFilteredPolynomialMap.inv_of_closed` | if the closure properties hold at level `m + 1`, then `φ⁻¹` is polynomial shifted by `m` whenever `φ` is |
| `Group.IsFilteredPolynomialMap.mul_of_closed` | if `m ≥ 1` and the closure properties hold at level `m + 1`, then `φ * ψ` is polynomial shifted by `m` whenever `φ`, `ψ` are |
| `Group.IsFilteredPolynomialMap.conj_of_closed` | if `m ≥ 1` and the closure properties hold at all levels `> m`, then `u X u⁻¹` is polynomial shifted by `m` for `X` shifted by `m` and `u` shifted by any `i` |
| `Group.IsFilteredPolynomialMap.conj_inv_of_closed` | if `m ≥ 1` and the closure properties hold at all levels `> m`, then `u⁻¹ X u` is polynomial shifted by `m` for `X` shifted by `m` and `u` shifted by `i ≥ 1` |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 48 declarations.

## PR 149 (preparation): passing identities and compactness to uniform limits for ℓ²-splittings (2026-11-23, not sent)

Clients: `Topology/MetricSpace/L2Splitting/Diam.lean`, through it `L2Splitting/Approx.lean`, `L2Splitting/Atomic.lean`, `L2Splitting/Basepoint.lean`, `L2Splitting/Cancellation.lean`, `L2Splitting/Restrict.lean` and Problem 77 (`Funktor/ScottishBook77Compact.lean`); client files unchanged. In `Topology/MetricSpace/L2Splitting/Compact.lean` the proof of `Metric.L2Splitting.exists_fst_eq_snd_eq_of_tendstoUniformly` 47 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TendstoUniformly.tendsto_apply_of_strictMono` | if continuous `F n` converge uniformly to `f`, `ψ` is strictly increasing and `x n → y`, then `F (ψ n) (x n) → f y` |
| `TendstoUniformly.apply_apply_eq` | identities `F n (G n x) = K n x` pass to the limit `f (g x) = k x` when continuous `F n → f` uniformly and `G n → g`, `K n → k` pointwise (Hausdorff target) |
| `TendstoUniformly.exists_apply_eq_apply_eq` | on a compact first-countable space, if for each `n` some `z` has `F n z = F n x` and `G n z = G n y`, and continuous `F n → f`, `G n → g` uniformly, then some `z` has `f z = f x` and `g z = g y` |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 150 (preparation): gluing and affine reparametrization of curves of bounded length (2026-11-23, not sent)

Clients: `Funktor/P53/Paths.lean`, through it `Funktor/P53/Area.lean`, `Funktor/P53/Construction.lean`, `Funktor/P53/ShortArcs.lean` and Problem 53 (`Funktor/ScottishBook53.lean`); client files unchanged. In `Topology/EMetricSpace/BoundedVariation/JoinedInLength.lean` the proof of `JoinedInLength.trans` 47 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `JoinedInLength.continuousOn_mapsTo_eVariationOn_of_eqOn_comp_affine` | if `g = γ ∘ (t ↦ k t + l)` on `[c, d]` with `k > 0` and `[c, d]` mapped onto `[0, 1]`, then `g` is continuous on `[c, d]`, maps it into `C` and has the same variation as `γ` on `[0, 1]` |
| `JoinedInLength.of_Icc_union` | a curve continuous on `[0, m]` and `[m, 1]`, mapping both into `C`, with variations at most `L` and `L'` there, joins its endpoints in `C` with length at most `L + L'` |

Build and axioms as for PR 142; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 151 (preparation): real shear direction and real parameters off cofinite bad sets in the real Bertini step (2026-11-24, not sent)

Clients: `Funktor/Open/P20_1/RealMain.lean` and Problem 20.1 over `ℝ` (`k_n = 3` for `n ≥ 3`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/RealStep.lean` the proof of `Bertini.exists_real_linear_step` 49 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.finite_bad_indep_imp` | for all but finitely many `c`, for all but finitely many `t`, linear independence of real `a`, `b` implies that of their restrictions to the hyperplane `x₁ = t x₂ - c x₃` |
| `Bertini.exists_real_lineHom_coeff_ne_zero` | a nonzero `f ∈ ℂ[X_σ]` has a real direction `v` with `v j₀ ≠ 0` and `(lineHom v f).coeff (totalDegree f) ≠ 0` |
| `Bertini.exists_real_of_finite_bad` | if `P : ℂ → ℂ → Prop` and `Q : ℝ → ℝ → Prop` each fail only at finitely many `t` for all but finitely many `c`, then `P c t ∧ Q c t` for some real `c`, `t` |

Build `--wfail` of the module and its clients (one build for PRs 151–162: the 12 changed modules and every module of the repository that imports them, 47 modules, 9247 jobs, 0 warnings; client axioms 15 / 15 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 152 (preparation): cells exhausting an open set in the Oxtoby-Ulam comparison (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Euclid.lean`, through it `Funktor/ScottishBook170Main.lean` (Problem 170) and `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean`, `Funktor/ScottishBook139Main.lean` (Problem 139); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Compare.lean` the proof of `OxtobyUlam.le_mul_of_isOpen_of_cells` 49 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.monotone_biUnion_cells_subset` | if every cell is the union of its two children, the union of the level-`k` cells contained in `U` increases with `k` |
| `OxtobyUlam.inter_subset_iUnion_biUnion_cells_subset` | if the cells of each level cover `K` and deep cells are uniformly small, every point of `K` in an open `U` lies in a cell contained in `U` |
| `OxtobyUlam.measure_biUnion_cells_subset_le` | for closed cells overlapping in `μ`- and `ν`-null sets with `μ (T s) ≤ c * ν (T s)`, the union of the level-`k` cells inside `U` has `μ`-measure at most `c * ν U` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 153 (preparation): coset averages and transfer of invariant means for group extensions (2026-11-24, not sent)

Clients: `Analysis/InnerProductSpace/PlaneIsometryMean.lean` and `MeasureTheory/OuterMeasure/InvariantExtension.lean`, through them `Funktor/ScottishBook169.lean` (Problem 169); client files unchanged. In `GroupTheory/InvariantMean.lean` the proof of `LeftInvariantMean.nonempty_of_monoidHom` 49 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LeftInvariantMean.cosetAvg` | the average `g ↦ mH (k ↦ f (g * k))` of `f` over the left coset `g • H`, for a left-invariant mean `mH` on a subgroup `H` |
| `LeftInvariantMean.cosetAvg_eq_of_inv_mul_mem` | for bounded `f`, the coset average takes the same value at `a` and `b` whenever `b⁻¹ * a ∈ H` |
| `LeftInvariantMean.ofOperator` | a positive, unital, linear operator `P` from bounded functions on `G` to bounded functions on `Q` that turns translation by `h` into translation by `φ h` pulls a left-invariant mean `mQ` on `Q` back to the left-invariant mean `f ↦ mQ (P f)` on `G` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 64 declarations.

## PR 154 (preparation): one-step identity for the partial sums of the Cantor Schauder system (2026-11-24, not sent)

Clients: `Funktor/ScottishBook49ii.lean` (Problem 49); client files unchanged. In `Analysis/Normed/Module/CantorUniversal.lean` the proof of `CantorUniversal.partial_sum` 47 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `CantorUniversal.wpt_succ_of_lt` | if `Q < 2 ^ L`, the point with the first `L + 1` bits of `Q` equals the point with the first `L` bits of `Q` |
| `CantorUniversal.piN_one` | `π₁` is the constant map to the sequence `false` |
| `CantorUniversal.apply_piN_add_cvec_mul_bvec` | for `n ≥ 1`, `f (πₙ x) + cₙ(f) · bₙ(x) = f (πₙ₊₁ x)` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 155 (preparation): least centres of covering balls and disjoint neighbourhoods in Stone's theorem (2026-11-24, not sent)

Clients: `Topology/Baire/KuratowskiPartitionContinuum.lean` and `Topology/Algebra/Group/BaireProduct.lean` (and through them `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean`) and Problem 45 (`Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean`); client files unchanged. In `Topology/Baire/KuratowskiPartition.lean` the proof of `Metric.exists_sigma_disjoint_cover` 46 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Pairwise.of_trichotomous` | for a trichotomous `r` and a symmetric `p`, if `p (f a) (f b)` whenever `r a b`, then `Pairwise (p on f)` |
| `WellFounded.exists_forall_mem_and_not_rel` | for a cover `S` indexed by a type with a well-founded relation `r`, there is `g` with `a ∈ S (g a)` and `g a` `r`-minimal among the indices of members containing `a` |
| `Metric.disjoint_biUnion_ball_of_forall_not_rel` | if `g y` is an `r`-minimal centre of an `ε`-ball containing `y` and `r d d'`, then the `ρ`-neighbourhoods of `{y \| g y = d ∧ ball y (3ρ) ⊆ ball d ε}` and of the corresponding set for `d'` are disjoint |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 156 (preparation): continuity of inverse evaluations and a conjugate of a compact set meeting it only in 1 (2026-11-24, not sent)

Clients: Problem 96 (`Funktor/P96/Kallman.lean`, `Funktor/P96/LocallyCompact.lean`); client files unchanged. In `Topology/Algebra/Group/PermNat.lean` the proof of `Equiv.Perm.discreteTopology_of_locallyCompactSpace` 46 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `discreteTopology_of_singleton_one_mem_nhds` | a group with separately continuous multiplication in which `{1}` is a neighbourhood of `1` is discrete |
| `Equiv.Perm.continuous_inv_apply_of_baireSpace` | in a Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication, `g ↦ g⁻¹ i` is continuous |
| `Equiv.Perm.exists_forall_mem_conj_mem_eq_one_of_isCompact` | in such a topology, for every compact `K` there is `g` such that `m ∈ K` and `g⁻¹ * m * g ∈ K` imply `m = 1` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 157 (preparation): dehomogenised roots and pointwise proportionality in the constancy lemma (2026-11-24, not sent)

Clients: `Bertini/Real.lean` and `Bertini/Zariski.lean`, and through them (`Bertini/Upper.lean`, `Bertini/RealStep.lean`) Problem 20.1 over `ℂ` and over `ℝ` (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Transcendental.lean` the proof of `Bertini.exists_const` 46 → 14 lines; the statement is unchanged; the module docstring names the new lemmas. The proof of `Bertini.isAlgebraic_div_of_sum_coeff_mul_pow_eq_zero` (15 → 5 lines, statement unchanged) now reuses the first new lemma.

| Declaration | Content |
|---|---|
| `Bertini.aeval_div_eq_zero_of_sum_coeff_mul_pow_eq_zero` | if `Q ≠ 0`, `deg B ≤ D` and `∑_{j ≤ D} b_j P^j Q^(D - j) = 0`, then `B(P / Q) = 0` (converse of `sum_coeff_mul_pow_eq_zero_of_aeval_div_eq_zero`) |
| `Bertini.exists_mem_roots_eq_mul_of_aeval_div_eq_zero` | if `k` is algebraically closed in `F`, `B ≠ 0` over `k`, `Q ≠ 0` and `B(P / Q) = 0`, then `P = ρ Q` for a root `ρ ∈ k` of `B` |
| `MvPolynomial.exists_mem_eq_C_mul_of_forall_eval` | over an infinite domain, if `p(a) = c_i q(a)` for some `i` in a finite set `s` at every point with `q(a) ≠ 0`, and `q ≠ 0`, then `p = c_i q` for a single `i ∈ s` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 158 (preparation): the norm `a² + b²` and a factorisation criterion for irreducibility (2026-11-24, not sent)

Clients: `Bertini/RealStep.lean` and through it Problem 20.1 over `ℝ` (`Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Real.lean` the proof of `Bertini.irreducible_sq_add_sq` 46 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `irreducible_of_forall_mul_eq_dvd` | in a cancellative commutative monoid with zero, a nonzero nonunit `p` such that `p = a b` implies `p ∣ a` or `p ∣ b` is irreducible |
| `Bertini.sq_add_sq_ne_zero` | if `a + i b ≠ 0` then `a² + b² ≠ 0` |
| `Bertini.sq_add_sq_dvd_of_cplx_dvd` | if `a + i b` is irreducible over `ℂ`, `a`, `b` are linearly independent over `ℝ` and `a + i b ∣ A` over `ℂ` for a real `A`, then `a² + b² ∣ A` over `ℝ` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 159 (preparation): the degenerate case and the normalisation in the finite-variance companion of Khintchin's theorem (2026-11-24, not sent)

Clients: Problem 126 (`Funktor/ScottishBook126.lean`); client files unchanged. In `Probability/InfiniteVariance.lean` the proof of `ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_memLp` 46 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ProbabilityTheory.InfiniteVariance.integral_exp_div_eq_one_of_integral_sq_eq_zero` | if `f²` is integrable with `∫ f² = 0` under a probability measure, then `∫ exp(i f / t) dμ = 1` for every `t` |
| `ProbabilityTheory.InfiniteVariance.integral_div_sqrt_integral_sq_sq` | if `0 < ∫ f²`, then `∫ (f / √(∫ f²))² = 1` |
| `ProbabilityTheory.InfiniteVariance.charFun_map_div_apply_inv_mul` | for `c ≠ 0`, the characteristic function of `f / c` at `s⁻¹ * c` is `∫ exp(i f / s) dμ` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 160 (preparation): Chebyshev at a scaled level and the `L^p` norm of a truncation (2026-11-24, not sent)

Clients: `MeasureTheory/Function/NonlinearInterpolation/Basic.lean`, through it Problem 87 (`Funktor/ScottishBook87.lean`); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Distribution.lean` the proof of `MeasureTheory.NonlinearInterpolation.meas_small_le` 46 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.meas_mul_le_rpow_neg_mul_rpow` | if `‖f‖_p ≤ c * B` with `c ≠ 0` and `0 < p < ∞`, then `ν {c t ≤ ‖f‖} ≤ t ^ (-p) * B ^ p` for `t > 0` (Chebyshev, the factor `c ^ p` cancels) |
| `MeasureTheory.NonlinearInterpolation.eLpNorm_clamp_rpow_eq` | for `0 < p < ∞` and `t ≥ 0`, `‖clamp t x‖_p ^ p = ∫⁻ min |x| t ^ p` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 161 (preparation): Leibniz expansion of the second moment of sign determinants (2026-11-24, not sent)

Clients: Problem 118 (`Funktor/ScottishBook118.lean`); client files unchanged. In `LinearAlgebra/Matrix/HadamardBound.lean` the proof of `Matrix.sum_det_ofSigns_sq` 46 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Matrix.det_ofSigns_sq_eq_sum` | `det (ofSigns s) ^ 2 = ∑_{σ, τ} sign σ sign τ ∏ᵢ ε(s i (σ i)) ε(s i (τ i))` (Leibniz expansion of the square) |
| `Matrix.sum_prod_ofSigns_mul_ofSigns` | `∑_s ∏ᵢ ε(s i (σ i)) ε(s i (τ i))` over all sign matrices is `2 ^ (n * n)` if `σ = τ` and `0` otherwise |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 162 (preparation): erasing one of two twins from a labelling (2026-11-24, not sent)

Clients: `Combinatorics/Tucker/Lemma.lean`, through it `Topology/BorsukUlam.lean`, `MeasureTheory/Measure/HamSandwich.lean` and Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`); client files unchanged. In `Combinatorics/Tucker/Labels.lean` the proof of `Finset.card_filter_exists_ne_eq_eq_two` 46 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.image_erase_eq_image_of_map_eq` | if `w ∈ s`, `w ≠ u` and `f w = f u`, then `f '' (s \ {u}) = f '' s` |
| `Finset.injOn_erase_of_card_image_add_one_eq` | if `#(f '' s) + 1 = #s` and `u ∈ s` has a twin `w ∈ s` (`w ≠ u`, `f w = f u`), then `f` is injective on `s \ {u}` |

Build and axioms as for PR 151; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 163 (preparation): the Lévy–Steinitz assembly through a chain of list extensions (2026-11-24, not sent)

Clients: Problem 106 (`Funktor/ScottishBook106FiniteDim.lean`); client file unchanged. In `Analysis/Normed/LevySteinitz.lean` the proof of `LevySteinitz.exists_perm_of_approx` 46 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LevySteinitz.exists_list_start` | a nodup list with sum within `δ` of `z` containing every index of a term of norm `≥ δ` |
| `LevySteinitz.exists_step_one_div_two_pow` | the step `exists_step` at scale `δ = 1 / 2 ^ n`, also keeping every index `< n + 1` |
| `LevySteinitz.exists_perm_of_chain` | an invariant on lists (nodup, covering `[0, n)`) preserved by extensions whose intermediate partial sums stay within `e n → 0` of `z` gives a rearrangement summing to `z` |

Build `--wfail` of the module and its clients (one build for PRs 163–174: the 12 changed modules and every module of the repository that imports them, 41 modules, 9253 jobs, 0 warnings; client axioms 16 / 16 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 164 (preparation): the homotopy maps the open ball into itself with open image (2026-11-24, not sent)

Clients: `Topology/FixedPoint/Brouwer.lean` (and through it `Kakutani`, `BrouwerConvex`) and Problem 36 (`Funktor/ScottishBook36.lean`); client files unchanged. In `Topology/FixedPoint/NoRetraction.lean` the proof of `Brouwer.image_ball_eq_ball` 45 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Brouwer.mapsTo_ball_add_smul_sub` | for `0 ≤ t < 1` and `‖r‖ ≤ 1` on the open unit ball, `x ↦ x + t • (r x − x)` maps the open unit ball into itself |
| `Brouwer.isOpen_image_add_smul` | for `g` `C¹` near an open set `s` with `‖Dg‖ ≤ C` on `s` and `0 ≤ t`, `t C < 1`, the image of `s` under `x ↦ x + t • g x` is open (inverse function theorem) |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 165 (preparation): the two cases of the descent of irreducibility from `ℂ` to `ℝ` (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/RealStep.lean` and through it Problem 20.1 over `ℝ` (`Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Real.lean` the proof of `Bertini.irreducible_toC_or_sq_add_sq` 45 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.irreducible_toC_of_dvd_conjP` | if `f` is irreducible over `ℝ` and an irreducible factor `g` of `f` over `ℂ` divides its conjugate, `f` is irreducible over `ℂ` |
| `Bertini.reP_sq_add_imP_sq_dvd_of_not_dvd_conjP` | if an irreducible `g` over `ℂ` does not divide its conjugate, every real `A` with `g ∣ A` over `ℂ` is divisible by `(re g)² + (im g)²` over `ℝ` |
| `Bertini.exists_sq_add_sq_of_not_dvd_conjP` | if such a factor `g = a + i b` of an irreducible real `f` does not divide its conjugate, `f = r (a² + b²)` with `r ≠ 0` and `a`, `b` linearly independent over `ℝ` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 166 (preparation): a diagonal union of tails of density-zero sets has density zero (2026-11-24, not sent)

Clients: `Funktor/P5/Statistical.lean` (and through it `Funktor/P5/Bounded.lean`), Problem 5 of the Scottish Book; client files unchanged. In `Data/Set/DensityConvergence.lean` the proof of `Nat.exists_hasDensity_one_tendsto_of_hasDensity_zero` 45 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.exists_hasDensity_zero_iUnion_inter_Ici` | for a monotone family `A : ℕ → Set ℕ` of sets of natural density `0` there are thresholds `N m` with `⋃ m, A m ∩ [N m, ∞)` of natural density `0` |
| `Nat.tendsto_inf_principal_compl_iUnion_inter_Ici` | if `r m → 0`, then for any thresholds `N m` the sequence `x` tends to `L` along the complement of `⋃ m, {k : r m ≤ dist (x k) L} ∩ [N m, ∞)` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 167 (preparation): iterates of the radial contraction stay on a ray and converge to a fixed point (2026-11-24, not sent)

Clients: `Funktor/ScottishBook100.lean`, Problem 100 of the Scottish Book (Mycielski); client files unchanged. In `Analysis/Normed/Module/RadialContraction.lean` the proof of `exists_tendsto_iterate_radialContraction` 45 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `antitone_norm_iterate_radialContraction` | for `0 ∈ s`, the norms `‖f^[m] x‖` of the iterates of the radial contraction `f` toward `s` are antitone in `m` |
| `iterate_radialContraction_eq_smul` | for `0 ∈ s` and `x ≠ 0`, `f^[m] x = (‖f^[m] x‖ / ‖x‖) • x`: the iterates stay on the ray through `x` |
| `mem_of_radialContraction_eq_self` | for closed `s ∋ 0`, every fixed point of the radial contraction toward `s` lies in `s` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 168 (preparation): a Lipschitz curve through a finite net of a preconnected set (2026-11-24, not sent)

Clients: `Funktor/ScottishBook93.lean`, Problem 93 of the Scottish Book (Mazur, answered by Ward); client files unchanged. In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `LipschitzCurve.exists_approx_curve` 45 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LipschitzCurve.card_sub_one_mul_le_toReal_eVariationOn` | an `ε`-separated finite subset `W` of `γ '' s` with `γ` of bounded variation on `s` satisfies `(#W - 1) ε ≤ V`, `V` the real variation |
| `LipschitzCurve.card_le_floor_div_add_one` | such a `W` (with `ε > 0`) has at most `⌊V / ε⌋₊ + 1` points |
| `LipschitzCurve.exists_approx_curve_of_net` | a preconnected `R` with a finite `ε`-net `W ⊆ R` carries a `C · 4 (#W - 1) ε`-Lipschitz curve on `[0, 1]` which is `2Cε`-close to `R` and passes within `ε` of every point of `R` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 169 (preparation): nested compact connected sets via eventual inclusion in open sets (2026-11-24, not sent)

Clients: `Funktor/ScottishBook134.lean` (Problem 134, the Knaster continuum as an inverse limit); client files unchanged. In `Topology/Connected/NestedCompact.lean` the proof of `isConnected_iInter_of_antitone` 44 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.disjoint_of_subset_of_inter_subset` | if `s ⊆ U`, `v ∩ s ⊆ V` and `U`, `V` are disjoint, then `s` and `v` are disjoint |
| `Antitone.exists_subset_of_iInter_subset` | if the intersection of a decreasing sequence of compact closed sets lies in an open `W`, some member lies in `W` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 3 declarations.

## PR 170 (preparation): clopen separation from countable intersections via encodable covers (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/KuleszaSpace.lean`, `Funktor/ScottishBook127.lean`, `Funktor/P127/ClopenSeparation.lean` (Problems 127 and 133); client files unchanged. In `Topology/ClopenSeparation.lean` the proof of `ClopenSeparated.of_countable_inter` 44 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_isClopen_of_encodable_cover` | a clopen cover indexed by an encodable type, each member missing `F` or `G`, gives a clopen set containing `F` and missing `G` |
| `Disjoint.exists_mem_sum_elim_compl` | if `⋂ A` and `⋂ B` are disjoint, the complements of the `A i` and `B j` (indexed by `ι ⊕ κ`) cover the type |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 171 (preparation): interpolation of moments from two Cauchy–Schwarz bounds (2026-11-24, not sent)

Clients: `Funktor/ScottishBook6.lean` (Problem 6); client files unchanged. In `Probability/Khinchin.lean` the proof of `Finset.sum_sq_pow_three_le` 44 → 5 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.sq_sum_sq_le_sum_abs_mul_sum_abs_pow_three` | `(Σ f²)² ≤ Σ \|f\| · Σ \|f\|³` over any linearly ordered commutative ring |
| `Finset.sq_sum_abs_pow_three_le_sum_sq_mul_sum_pow_four` | `(Σ \|f\|³)² ≤ Σ f² · Σ f⁴` over any linearly ordered commutative ring |
| `pow_three_le_sq_mul_of_sq_le_mul_of_sq_le_mul` | if `b² ≤ a e`, `e² ≤ b c` and `0 ≤ c`, then `b³ ≤ a² c` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 172 (preparation): analytic sets as projections of closed sets, and convergence from agreeing prefixes (2026-11-24, not sent)

Clients: `Funktor/P52/Branch.lean` (via `Funktor/ScottishBook52.lean`, Problem 52); client files unchanged. In `MeasureTheory/Constructions/Polish/WellFoundedTrees.lean` the proof of `MeasureTheory.exists_continuous_illFounded_iff` 44 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.AnalyticSet.exists_isClosed_eq_setOf_exists_mem` | an analytic set in a Hausdorff space `α` is the projection of a closed subset of `α × (ℕ → ℕ)` |
| `MeasureTheory.tendsto_atTop_of_forall_lt_eq` | functions `z n : ℕ → β` agreeing with `y` below `n` converge to `y` |
| `MeasureTheory.seqRes_length_eq_of_prefix` | if `seqRes z (length u) = u` and `v` is a prefix of `u`, then `seqRes z (length v) = v` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 173 (preparation): coordinates of the sign set in Tucker's lemma (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Combinatorics/Tucker/Lemma.lean`, then `Topology/BorsukUlam.lean`, `MeasureTheory/Measure/HamSandwich.lean`, `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Problem 123); client files unchanged. In `Combinatorics/Tucker/Labels.lean` the proof of `Tucker.facet_iff_outer` 44 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.mem_image_fst_sgnSet` | a coordinate `i` occurs in the sign set of `σ` iff some point of `σ` is nonzero at `i` |
| `Tucker.mem_sgnSet_of_forall_eq` | if all points of a nonempty `σ` equal `c ≠ 0` at `i`, then `(i, sign c)` lies in the sign set |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 174 (preparation): appending the last index in the Steinitz ordering (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/LevySteinitz.lean` and `Funktor/ScottishBook106FiniteDim.lean` (Problem 106); client files unchanged. In `Analysis/Normed/Steinitz.lean` the proof of `Steinitz.exists_list_aux` 44 → 24 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Steinitz.norm_list_take_sum_le` | every partial sum of a list of vectors of norm at most one has norm at most the length of the list |
| `Steinitz.nodup_append_singleton_of_toFinset_eq_erase` | a duplicate-free list of `S \ {i}` followed by `i` is duplicate-free |
| `List.forall_take_append_singleton` | a property of all prefixes of `l` that holds for `l ++ [a]` holds for all prefixes of `l ++ [a]` |

Build and axioms as for PR 163; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 175 (preparation): local Mankiewicz via a recentred linear isometry (2026-11-24, not sent)

Clients: `Funktor/ScottishBook155Separable.lean` (Problem 155, Mori's theorem on surjective local isometries of separable Banach spaces); client files unchanged. In `Analysis/Normed/Affine/LocalIsometry.lean` the proof of `LocalIsometry.exists_linearIsometryEquiv_of_isometricOn_ball` 44 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalIsometry.map_add_midpoint_sub_of_isometricOn_ball` | if `f` is isometric on `ball x₁ r` and onto `ball (f x₁) r`, then `v ↦ f (x₁ + v) - f x₁` preserves midpoints of vectors of norm `< r / 3` |
| `LocalIsometry.exists_linearIsometry_eq_add_sub_of_isometricOn_ball` | under the same hypotheses `v ↦ f (x₁ + v) - f x₁` agrees on `ball 0 (r / 3)` with a linear isometry `E →ₗᵢ[ℝ] F` |
| `LocalIsometry.surjective_of_eq_add_sub_of_isometricOn_ball` | a linear map agreeing with `v ↦ f (x₁ + v) - f x₁` on `ball 0 ρ`, `0 < ρ ≤ r`, is surjective |

Build `--wfail` of the module and its clients (one build for PRs 175–186: the 12 changed modules and every module of the repository that imports them, 29 modules, 9256 jobs, 0 warnings; client axioms 16 / 16 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 176 (preparation): isometric joins of disjoint splittings via one-step matching (2026-11-24, not sent)

Clients: `Funktor/ScottishBook77Compact.lean` (Problem 77 (b) for compact spaces, Lytchak's cancellation of `ℓ²`-squares); client files unchanged. In `Topology/MetricSpace/L2Splitting/Cancellation.lean` the proof of `Metric.L2Splitting.nonempty_isometryEquiv_sup` 43 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.disjoint_sup_erase_of_pairwiseDisjoint` | in a finite pairwise disjoint family in a distributive lattice, a member is disjoint from the join of the others |
| `Finset.exists_map_val_erase_eq_of_map_val_insert_eq` | if `(insert c F).val.map f = G.val.map g` with `c ∉ F`, some `c' ∈ G` has `g c' = f c` and `F.val.map f = (G.erase c').val.map g` |
| `Metric.L2Splitting.supFibreCongr` | isometries of the first fibres of two pairs of disjoint splittings give an isometry of the first fibres of their joins |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 177 (preparation): Fleissner's lemma via dependent choice along lists (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/KuleszaSpace.lean`, used by `Funktor/P127/Kulesza.lean` (Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `SetTheory/Cardinal/UncountablyFull.lean` the proof of `Set.exists_uncountablyFull_of_forall_prefix` 43 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.exists_seq_forall_map_range_of_append` | if `P []` and every list in `P` extends by some `x ∈ Y` to a list in `P`, some sequence in `Y` has all prefixes in `P` |
| `Set.exists_mem_forall_not_uncountablyFull_append_singleton` | for uncountable `Y`, if no extension set `{t \| s ++ t ∈ T (s.length + k)}` of `s` is uncountably full, the same holds for `s ++ [x]` for some `x ∈ Y` |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 178 (preparation): constant quotients and real linear relations in the real Bertini descent (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/RingTheory/MvPolynomial/Bertini/RealStep.lean`, through it Problem 20.1 (`Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Real.lean` the proof of `Bertini.exists_real_of_dvd_conjP` 43 → 13 lines; the statement is unchanged; the module docstring names the new lemmas. The new lemmas also shorten `Bertini.dvd_conjP_of_not_indep` (35 → 29) and `Bertini.not_dvd_conjP_of_indep` (11 → 9), statements unchanged.

| Declaration | Content |
|---|---|
| `MvPolynomial.eq_C_neg_div_mul_of_C_mul_add_C_mul_eq_zero` | over a field, `α p + β q = 0` with `α ≠ 0` gives `p = (-β / α) q` |
| `Bertini.cplx_eq_C_mul_toC` | if `a = c b` with `c` real, then `a + i b = (c + i) b` |
| `Bertini.exists_eq_C_mul_of_relations` | if `b ≠ 0` and `(1 - x) a + y b = 0`, `y a + (1 + x) b = 0`, then `a = c b` for a real `c` |
| `Bertini.exists_conjP_eq_mul_C` | an irreducible complex polynomial dividing its conjugate does so with a constant quotient |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 40 declarations.

## PR 179 (preparation): sets almost equal to a union of atoms (2026-11-24, not sent)

Clients: `Funktor/P13/Rudin.lean` (Problem 13, nontrivial automorphism of `P(ℕ)/fin` under CH); client files unchanged. In `Order/BooleanAlgebra/PowersetNatModFinite.lean` the proof of `PowersetNatModFinite.exists_split` 43 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.finite_symmDiff_biUnion_of_finite_or_finite` | on a finite cover `P` of `α`, a set finite or cofinite on every piece is almost equal to the union of the pieces on which it is cofinite |
| `Set.countable_setOf_finite_symmDiff` | in a countable type, the sets almost equal to a fixed set form a countable family |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 70 declarations.

## PR 180 (preparation): the Lipschitz bound for a fixed constant and its limit (2026-11-24, not sent)

Clients: `Funktor/ScottishBook87.lean` (Problem 87, nonlinear interpolation); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of `MeasureTheory.exists_lipschitz_eLpNorm_le` 43 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ENNReal.le_coe_mul_of_forall_lt` | if `a ≤ s b` for every real `s > m` and `b ≠ ∞`, then `a ≤ m b` |
| `MeasureTheory.NonlinearInterpolation.lipschitz_bound` | if `U` is Lipschitz in `L^β` and `L^α` with constants at most `s > 0`, then `U` maps `L^γ` to `L^γ` with `‖U x - U y‖_γ ≤ s C ‖x - y‖_γ` (shift argument plus approximation by simple functions) |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 181 (preparation): orthonormality of Kazarian's packets from rotated pairs and sibling signs (2026-11-24, not sent)

Clients: `Funktor/P86/Kazarian.lean`, Problem 86 of the Scottish Book (Banach, uniformly bounded orthonormal systems; Kazarian's theorem); client files unchanged. In `MeasureTheory/Function/L2Space/BoundedOrthonormal.lean` the proof of `BoundedOrthonormal.inner_packet_packet` 43 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoundedOrthonormal.inner_smul_add_smul` | if `a ⟂ v` and `u ⟂ b`, then `⟪c • (a + s • u), c • (b + t • v)⟫ = c * c * (⟪a, b⟫ + s * t * ⟪u, v⟫)` |
| `BoundedOrthonormal.inv_sqrt_two_mul_inv_sqrt_two_mul_one_add_neg_one_pow` | if `i / 2 = j / 2`, then `(1 + (-1) ^ (i % 2) (-1) ^ (j % 2)) / 2` is `1` for `i = j` and `0` otherwise |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 182 (preparation): back-and-forth labellings from one-task extensions and limits of chains (2026-11-24, not sent)

Clients: `Funktor/ScottishBook47.lean` and `Funktor/ScottishBook47Four.lean`, Problem 47 of the Scottish Book (axial permutations of `ℕ × ℕ`) and its variant `four`; client files unchanged. In `Combinatorics/BackAndForth.lean` the proof of `BackAndForth.exists_bijective_labelling_avoid` 43 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BackAndForth.exists_isAdm_task` | when every class of each partition avoids every finite set of classes of the other, every admissible partial labelling extends to an admissible one meeting the `n`-th task |
| `BackAndForth.exists_label_of_chain` | an increasing chain of functional finite sets of pairs covering `X` has a limit labelling `C : X → ℕ`: each `x` gets `C x` at some stage and no other label |
| `BackAndForth.existsUnique_of_chain` | if the chain is injective on the classes of `p` and the label `c` is met in the class `a` at some stage, then exactly one `x` with `p x = a` has `C x = c` |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 183 (preparation): square summability of the coordinate functionals on ℓ² via test vectors (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkLp.lean`, used by `Funktor/ScottishBook49i.lean`, entry 49 (i) of the Scottish Book (no universal space for separable reflexive spaces); client files unchanged. In `Analysis/Normed/Module/Reflexive.lean` the proof of `NormedSpace.sum_sq_norm_comp_single_le` 43 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.le_of_forall_pos_sub_mul_le` | if `0 ≤ S` and `A - η * S ≤ B` for every `η > 0`, then `A ≤ B` |
| `NormedSpace.norm_sum_single_smul_le` | if `‖x i‖ ≤ 1`, then `‖∑ i ∈ s, lp.single 2 i (a i • x i)‖ ≤ √(∑ i ∈ s, a i ^ 2)` in `ℓ²` for real `a i` |
| `NormedSpace.sum_mul_re_apply_single_le` | for a functional `G` on `ℓ²` and `‖x i‖ ≤ 1`, `∑ i ∈ s, a i * re (G (lp.single 2 i (x i))) ≤ ‖G‖ * √(∑ i ∈ s, a i ^ 2)` |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 184 (preparation): injectivity of the radial contraction from rays and a Lipschitz bound (2026-11-24, not sent)

Clients: `Funktor/ScottishBook100.lean`, Problem 100 of the Scottish Book (Mycielski); client files unchanged. In `Analysis/Normed/Module/RadialContraction.lean` the proof of `radialContraction_injective` 43 → 9 lines; the statement is unchanged; the module docstring names the new lemmas. The file gains the import `Mathlib.Analysis.Normed.Module.Ray` (for `SameRay.norm_sub`).

| Declaration | Content |
|---|---|
| `sameRay_radialContraction` | for `0 ∈ s`, `x` and `radialContraction s x` lie on the same ray |
| `radialContraction_eq_zero_iff` | for `0 ∈ s`, `radialContraction s x = 0 ↔ x = 0` |
| `abs_norm_sub_norm_le_of_radialContraction_eq` | for `0 ∈ s`, equal images imply `|‖x‖ - ‖y‖| ≤ ‖x - y‖ / 2` (since `infDist · s` is `1`-Lipschitz) |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 185 (preparation): intrinsic trace obstruction and restriction to the closed span (2026-11-24, not sent)

Clients: `Funktor/Goose/NoAP.lean`, bonus X1 of Problem 153 of the Scottish Book (Mazur; Enflo's theorem with Davie's data); client files unchanged. In `Analysis/Normed/Module/ApproximationProperty.lean` the proof of `ApproximationProperty.not_of_trace` 43 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ApproximationProperty.not_of_tsum_apply_ne_zero` | in a Banach space `X`, `wₚ → 0`, `∑ ‖yₚ‖ < ∞`, `∑ₚ yₚ(z) wₚ = 0` for all `z` and `∑ₚ yₚ(wₚ) ≠ 0` imply that `X` lacks the approximation property |
| `ApproximationProperty.summable_norm_comp_subtypeL` | restricting norm-summable functionals to a subspace `V` keeps them norm-summable |
| `ApproximationProperty.tsum_comp_subtypeL_apply_smul_eq_zero` | for `wₚ` in a complete subspace `V`, `∑ₚ xₚ(z) wₚ = 0` in the ambient space gives the same identity in `V` for the restricted functionals |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 186 (preparation): minimizing sequences, uniform reparametrization and compactness for shortest curves (2026-11-24, not sent)

Clients: `Funktor/ScottishBook93.lean`, Problem 93 of the Scottish Book (Mazur, second question); client files unchanged. In `Analysis/BoundedVariation/ShortestCurve.lean` the proof of `exists_continuousOn_image_Icc_eq_eVariationOn_le` 43 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousOn.exists_lipschitzWith_image_Icc_eq_of_eVariationOn_le` | a map continuous on `[0, 1]` with variation `≤ M < ∞` has an `M`-Lipschitz reparametrization with the same image and no larger variation |
| `exists_subseq_tendsto_lipschitzWith_of_image_Icc_eq` | uniformly `K`-Lipschitz maps sending `[0, 1]` onto the same compact `R` have a subsequence converging pointwise on `[0, 1]` to a `K`-Lipschitz map onto `R` |
| `ENNReal.exists_seq_eventually_lt_of_iInf_eq` | a finite infimum `L` in `ℝ≥0∞` over `{a | P a}` has a minimizing sequence with values `≤ L + 1`, eventually below every `v > L` |

Build and axioms as for PR 175; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 187 (preparation): approach to the range of a uniform limit and Lipschitz extensions from `[a, b]` (2026-11-24, not sent)

Clients: `Analysis/BoundedVariation/LipschitzCurve.lean` and `Analysis/BoundedVariation/ShortestCurve.lean`, both behind `Funktor/ScottishBook93.lean`, Problem 93 of the Scottish Book (Mazur); client files unchanged. In `Topology/MetricSpace/LipschitzCurveLimit.lean` the proof of `exists_subseq_tendsto_lipschitzWith_image_Icc_eq` 42 → 24 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoundedContinuousFunction.mem_range_of_tendsto_of_exists_dist_le` | if bounded continuous maps on a compact space converge uniformly to `G` and the `i`-th map passes within `δ i → 0` of `x`, then `x` is a value of `G` |
| `Set.IccExtend_image_Icc` | the extension `IccExtend h f` maps `[a, b]` onto the range of `f` |
| `LipschitzWith.IccExtend` | the extension `IccExtend h f` of a `K`-Lipschitz map on `[a, b] ⊆ ℝ` is `K`-Lipschitz |

Build `--wfail` of the module and its clients (one build for PRs 187–198: the 12 changed modules and every module of the repository that imports them, 37 modules, 9247 jobs, 0 warnings; client axioms 16 / 16 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 188 (preparation): additivity of `sqNormAt`, small splittings below atomless ones and additive halving errors (2026-11-24, not sent)

Clients: `Topology/MetricSpace/L2Splitting/Approx.lean` and through it `Basepoint`, `Restrict`, `Cancellation`, behind `Funktor/ScottishBook77Compact.lean`, Problem 77 (b) of the Scottish Book (Ulam) for compact spaces; client files unchanged. In `Topology/MetricSpace/L2Splitting/Atomic.lean` the proof of `Metric.L2Splitting.exists_sqNormAt_approx` 42 → 24 lines and of `Metric.L2Splitting.exists_half` 41 → 25 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.L2Splitting.sqNormAt_add_sdiff` | for `u ≤ r`, `sqNormAt p u + sqNormAt p (r \ u) = sqNormAt p r` |
| `Metric.L2Splitting.sqNormAt_sup_inf` | for disjoint `a`, `b`, `sqNormAt p ((a ⊔ b) ⊓ x) = sqNormAt p (a ⊓ x) + sqNormAt p (b ⊓ x)` |
| `Metric.L2Splitting.exists_le_diamSq_lt_two_mul` | below a splitting without atoms below it, every `r` with `θ ≤ r.diamSq`, `θ > 0`, lies above some `u` with `θ ≤ u.diamSq < 2 θ` |
| `abs_add_sub_add_div_two_le` | if `|x₁ - y₁ / 2| ≤ η / 2` and `|x₂ - y₂ / 2| ≤ η / 2`, then `|x₁ + x₂ - (y₁ + y₂) / 2| ≤ η` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 189 (preparation): labels across meeting neighbourhoods and a closedness criterion in Kulesza's space (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean`, Problems 127 and 133 of the Scottish Book (negative answers via Kulesza's space); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.frink` 42 → 20 lines and of `KuleszaSpace.isClopen_V` 41 → 22 lines; the statements are unchanged; the four helper lemmas `michaelBall_of_notMem`, `apply_eq_of_mem_V`, `dist_lt_of_mem_V`, `apply_eq_of_apply_succ_eq` move unchanged in front of `isClopen_V`; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `KuleszaSpace.apply_eq_of_mem_V_of_lt` | in `ρ ∈ V m τ`, an index `j < m` after the index `i` where `τ ∈ E3` hits `B` carries the value `τ j` |
| `KuleszaSpace.label_snd_eq_of_mem_V` | if `ρ ∈ V m σ ∩ V m τ` for `σ, τ ∈ E3` and `τ` hits `B` at `i` with `i + 2 < m`, the label of `σ (i + 1)` names `τ i` |
| `KuleszaSpace.apply_eq_of_mem_V_of_inv_le_dist` | under the same hypotheses, `σ i = τ i` as soon as `σ i` is the point named by the label of `σ (i + 1)` or at distance `≥ (m + 1)⁻¹` from it |
| `KuleszaSpace.isClosed_preimage_of_forall_notMem` | a set of sequences is closed in `E3` if every point of `E3` outside it has a coordinate whose `michaelTop`-open neighbourhood cuts out a part of `E3` disjoint from the set |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 77 declarations.

## PR 190 (preparation): multiples between `c` and `b * o`, points at given positions and left accumulation in well-ordered spaces (2026-11-24, not sent)

Clients: `Funktor/ScottishBook49iii.lean`, Problem 49 (iii) of the Scottish Book (no universal space for Banach spaces with separable dual); client files unchanged. In `Topology/CantorBendixsonOrdinal.lean` the proof of `CantorBendixson.typein_mem_iteratedDerivedSet_univ` 42 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Ordinal.exists_mul_lt_of_lt_mul_of_isSuccLimit` | if `b ≠ 0`, `o` is a successor limit and `c < b * o`, then `c < b * d < b * o` for some ordinal `d` |
| `CantorBendixson.exists_lt_typein_eq` | in a well-ordered type, every ordinal `o < typein x` is `typein y` for some `y < x` |
| `mem_derivedSet_of_forall_lt_exists_mem_Ioo` | in a linearly ordered space, a non-minimal point `x` such that every interval `(l, x)` meets `s` lies in the derived set of `s` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 8 declarations.

## PR 191 (preparation): open cover conditions, Hausdorff density and the Baire step in the hyperspace of compact sets (2026-11-24, not sent)

Clients: `Funktor/ScottishBook137.lean`, Problem 137 of the Scottish Book (Eilenberg, square case); client files unchanged. In `Topology/Baire/TotallyDisconnectedSection.lean` the proof of `exists_isTotallyDisconnected_image_eq_range` 42 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TopologicalSpace.NonemptyCompacts.isOpen_setOf_exists_isOpen_cover` | for any property `P` of families of sets, the nonempty compact sets covered by a family `U` of open sets with `P ι U` form an open set of the hyperspace |
| `TopologicalSpace.NonemptyCompacts.dense_setOf_of_forall_exists_hausdorffDist_lt` | if every member of `𝒜` is a Hausdorff limit of members of `𝒜` satisfying `p`, then `{K : 𝒜 \| p K}` is dense in `𝒜` |
| `TopologicalSpace.NonemptyCompacts.exists_mem_forall_of_forall_exists_hausdorffDist_lt` | over a compact metric space, a nonempty closed `𝒜` in which members satisfying each open property `p n` are Hausdorff dense has a member satisfying every `p n` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 192 (preparation): nonzero linear forms in two variables and polynomials vanishing off a hypersurface (2026-11-24, not sent)

Clients: `Funktor/Open/P20_1/RealMain.lean`, Problem 20.1 of the Scottish Book over the real numbers (`k_n = 3` for `n ≥ 3`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/RealStep.lean` the proof of `Bertini.exists_points_of_indep` 42 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MvPolynomial.C_mul_X_sub_C_mul_X_ne_zero` | for distinct variables `i ≠ j` and `x ≠ 0 ∨ y ≠ 0`, the linear form `C y * X i - C x * X j` is nonzero |
| `MvPolynomial.eq_zero_of_eval_ne_zero_imp` | over an infinite integral domain, if `g ≠ 0` and `f` vanishes at every point where `g` does not, then `f = 0` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 193 (preparation): the pointwise and integrated estimates in Kac's theorem (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Probability/Lacunary/Law.lean` and through it `Funktor/ScottishBook161.lean` (Problem 161, Kac's theorem for lacunary sums); client files unchanged. In `Probability/Lacunary/CharFun.lean` the proof of `Lacunary.norm_exp_sub_P_le` 42 → 19 lines and the proof of `Lacunary.norm_integral_exp_sub_le` 39 → 24 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Lacunary.norm_exp_add_mul_I_sub_le` | `‖e^{i(a + b)} - z‖ ≤ \|a\| + ‖e^{ib} - z‖` for real `a`, `b` |
| `Lacunary.mul_S_div_eq` | for `m ≤ n`, `t S_n(x) / c` is `t (∑_{k < m} sin (2π r_k x)) / c` plus `∑_{m ≤ k < n} (t / c) sin (2π r_k x)` |
| `Lacunary.P_mul_exp_neg_Q_div_two` | `P e^{-Q/2} = ∏_{m ≤ k < n} (1 + i u_k) e^{-u_k²/2}` with `u_k = (t / √n) sin (2π r_k x)` |
| `Lacunary.card_Ico_mul_two_mul_div_sqrt_pow_le` | `#(Ico m n) · 2 (a / √n)³ ≤ 2 a³ / √n` for `a ≥ 0`, `n > 0` |
| `Lacunary.continuous_P` | the Riesz product factor `P` is continuous |
| `Lacunary.continuous_Q` | the sum of squares `Q` is continuous |
| `Lacunary.integral_P` | if `r` is super-increasing on `Ico m n`, then `∫₀¹ P = 1` |
| `intervalIntegral.integral_eq_sub_add_mul_sub_add` | `∫ e = ∫ (e - p q) + ∫ p (q - c) + c ∫ p` for interval integrable `e`, `p q`, `p` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 27 declarations.

## PR 194 (preparation): biorthogonality of the Cantor-space Schauder basis (2026-11-24, not sent)

Clients: `Funktor/ScottishBook49ii.lean` (Problem 49 (ii), a space with a basis universal for spaces with a basis); client files unchanged. In `Analysis/Normed/Module/CantorUniversal.lean` the proof of `CantorUniversal.ortho` 42 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `CantorUniversal.cvec_zero_apply_bvec` | the coordinate functional of node `0` (evaluation at `false`) is `1` on `bvec 0` and `0` on the other basis vectors |
| `CantorUniversal.bvec_apply_tpt_eq_bvec_apply_spt` | if `lev j < lev i`, then `bvec j` takes the same value at `tpt i` and `spt i` |
| `CantorUniversal.bvec_apply_spt_of_lev_le` | for `i, j ≥ 1` with `lev i ≤ lev j`, `bvec j (spt i) = 0` |
| `CantorUniversal.bvec_apply_tpt_of_lev_le` | for `i, j ≥ 1` with `lev i ≤ lev j`, `bvec j (tpt i)` is `1` if `i = j` and `0` otherwise |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 43 declarations.

## PR 195 (preparation): the continuity theorem and injective choice functions for Kuratowski partitions (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartitionContinuum.lean` and `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean`, and through them `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and `Funktor/Open/P45/` (Problem 45, homomorphisms with the Baire property); client files unchanged. In `Topology/Baire/KuratowskiPartition.lean` the proof of `exists_mem_residual_continuousOn_of_polishSpace` 41 → 8 lines and the proof of `Cardinal.exists_injective_forall_mem` 40 → 12 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Cardinal.nonempty_diff_of_mk_lt_mk` | if `#F < #s`, then `s \ F` is nonempty |
| `WellFounded.exists_forall_mem_diff_range` | for well-founded `r`, if no family indexed by the `r`-predecessors of `i` covers `S i`, there is `g` with `g i ∈ S i` and `g i ≠ g j` whenever `r j i` (transfinite recursion) |
| `Metric.isSeparable_iInter_iUnion_ball` | in a pseudometric space, `⋂ m, ⋃ q ∈ Q m, ball q (1 / (m + 1))` is separable when every `Q m` is countable |
| `exists_mem_residual_continuousOn_of_isSeparable_image` | a map with the Baire property into a pseudometric space whose image of some comeagre set is separable is continuous on a comeagre set |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 196 (preparation): van Dantzig's theorem and open subgroups in compact open sets (2026-11-24, not sent)

Clients: `Funktor/ScottishBook160.lean`, Problem 160 of the Scottish Book (`ε`-generated locally compact groups); client files unchanged. In `Topology/Algebra/Group/ConnectedOfOpenSubgroups.lean` the proof of `IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup` 41 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsTopologicalGroup.exists_openSubgroup_subset_of_isCompact_of_isOpen` | a compact open set `W ∋ 1` in a topological group contains an open subgroup, `{h | W h ⊆ W, W h⁻¹ ⊆ W}` (additive version by `to_additive`) |
| `IsTopologicalGroup.exists_openSubgroup_subset_of_mem_nhds_one` | van Dantzig: every neighbourhood of `1` in a locally compact, Hausdorff, totally disconnected group contains an open subgroup (additive version by `to_additive`) |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 197 (preparation): equality case of convex combinations and invariance under a dense submonoid (2026-11-24, not sent)

Clients: `Funktor/ScottishBook116.lean`, Problem 116 of the Scottish Book (Schreier and Ulam, equidistribution of random walks on compact groups); client files unchanged. In `MeasureTheory/Group/StationaryMeasure.lean` the proof of `Continuous.eq_of_mean_value` 41 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.eq_of_sum_mul_eq_of_forall_le` | if a convex combination `∑ j ∈ s, w j * f j` with positive weights equals an upper bound `M` of the `f j`, then `f i = M` for every `i ∈ s` (strict ordered commutative rings) |
| `IsClosed.mul_mem_of_dense_submonoidClosure` | a closed set in a topological monoid stable under left multiplication by the elements of `s` is stable under left multiplication by every element when the submonoid generated by `s` is dense |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 198 (preparation): Steinitz fractions of a finite set of small terms (2026-11-24, not sent)

Clients: `Funktor/ScottishBook106FiniteDim.lean`, Problem 106 of the Scottish Book (Banach, sums of rearranged series; the finite-dimensional Lévy–Steinitz theorem); client files unchanged. In `Analysis/Normed/LevySteinitz.lean` the proof of `LevySteinitz.exists_frac` 41 → 22 lines; the statement is unchanged; the module docstring names the new lemma.

| Declaration | Content |
|---|---|
| `LevySteinitz.exists_subset_norm_sum_sub_smul_le` | if every term of a finite set `D` in a `d`-dimensional space has norm at most `η` and `0 ≤ r ≤ 1`, some subset of `D` (a prefix in a Steinitz order) has sum within `(2 d + 1) η` of `r • ∑ j ∈ D, x j` |

Build and axioms as for PR 187; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 199 (preparation): growing balls of fixed points of a local isometry (2026-11-24, not sent)

Clients: `Funktor/ScottishBook155Separable.lean`, Problem 155 of the Scottish Book (Mazur and Sternbach, local isometries; Mori's theorem in the separable case); client files unchanged. In `Analysis/Normed/Affine/LocalIsometry.lean` the proof of `LocalIsometry.eqOn_id_of_eqOn_id` 41 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalIsometry.eqOn_id_ball_two_mul` | a map isometric on `D ⊇ ball q (2t)` that is the identity on `ball q t` is the identity on `ball q (2t)` |
| `LocalIsometry.eqOn_id_ball_mul_two_pow` | for `t ≥ 0`: a map isometric on `D ⊇ ball q (t 2ⁿ)` that is the identity on `ball q t` is the identity on `ball q (t 2ⁿ)` |
| `LocalIsometry.eqOn_id_ball_of_eqOn_id_ball` | a map isometric on `D ⊇ ball q R` that is the identity on some `ball q s`, `s > 0`, is the identity on `ball q R` |

Build `--wfail` of the module and its clients (one build for PRs 199–210: the 12 changed modules and every module of the repository that imports them, 35 modules, 9261 jobs, 0 warnings; client axioms 19 / 19 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 50 declarations.

## PR 200 (preparation): no zero of the cover map at a point of order at most two (2026-11-24, not sent)

Clients: no client in `Funktor/` (library result, imported only by `FormalConjecturesForMathlib.lean`; background for the dimension-theory cluster in `blueprint/TEORIE.md`, no Scottish Book problem directly); client files unchanged. In `Topology/LebesgueCoveringDimensionSquare.lean` the proof of `unitInterval.CoveringDimensionSquare.coverMap_ne_zero` 40 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `unitInterval.CoveringDimensionSquare.vecFst_ne_zero` | the first coordinate `a V ∈ {-1, 1, 1/2}` of the vector attached to a set is nonzero |
| `unitInterval.CoveringDimensionSquare.sum_filter_infDist_compl_mul` | in any pseudometric space, `∑ V ∈ s, infDist p Vᶜ * c V` equals the same sum over the sets of `s` containing `p` |
| `unitInterval.CoveringDimensionSquare.infDist_compl_pos` | a point of an open set of diameter `< 2/5` in `I × I` has positive distance to its complement |
| `unitInterval.CoveringDimensionSquare.no_cancel_of_mem` | for two open sets of diameter `< 2/5` through a common point `p`, `infDist p Vᶜ • w V + infDist p Wᶜ • w W ≠ 0` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 201 (preparation): Borsuk–Ulam for maps from the sphere to the circle (2026-11-24, not sent)

Clients: `Funktor/ScottishBook46.lean`, `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook135.lean`, Problems 46 (unicoherence of the sphere of a Banach space), 123 (the ham sandwich theorem in `ℝ³`) and 135 (non-unicoherence and local homeomorphisms) of the Scottish Book; client files unchanged. In `Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.exists_eq_zero_of_odd` 40 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `SphereLift.anti_anti` | the antipode of the unit sphere is an involution (`simp`) |
| `SphereLift.neg_pi_ne_int_mul_two_pi` | `-π ≠ m · 2π` for every integer `m` |
| `SphereLift.exists_circle_eq_div_norm` | a continuous map `g : X → ℂ` without zeros gives a continuous map `x ↦ g x / ‖g x‖` to the circle |
| `SphereLift.exists_anti_ne_neg` | Borsuk–Ulam for maps to the circle: for rank at least `3`, no continuous map from the unit sphere to the circle is odd |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 43 declarations.

## PR 202 (preparation): meagre unions inside disjoint open sets via two Baire-category lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean` and through it `Topology/Algebra/Group/ThreeHomomorphisms.lean`, `Topology/Algebra/Group/NilpotentByCountable.lean`, `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Three.lean`, `Funktor/Open/P45/NilpotentByCountable*.lean` (Scottish Book Problem 45, products of homomorphisms with the Baire property); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `isMeagre_iUnion_of_subset_of_pairwise_disjoint_isOpen` 40 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsMeagre.exists_seq_isNowhereDense` | a meagre set is contained in `⋃ n, N n` with every `N n` nowhere dense |
| `IsNowhereDense.iUnion_inter_of_pairwise_disjoint_isOpen` | if `O i` are pairwise disjoint open sets and every `N i` is nowhere dense, then `⋃ i, N i ∩ O i` is nowhere dense |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 203 (preparation): germ identity for two homomorphisms via lower-central polynomial lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean` and through it `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45, three homomorphisms whose product is trivial on a large set); client files unchanged. In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.eventually_mul_eq_of_eventually` 40 → 24 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Group.IsFilteredPolynomialMap.mul_of_isNilpotent` | in a nilpotent group, the pointwise product of two maps polynomial for the lower central filtration is polynomial |
| `Group.IsFilteredPolynomialMap.inv_of_isNilpotent` | in a nilpotent group, the pointwise inverse of a map polynomial for the lower central filtration is polynomial |
| `Group.IsFilteredPolynomialMap.eq_one_of_eventually` | such a map that is `1` on a set of a nontrivial right-invariant filter is `1` everywhere |
| `inv_mul_inv_mul_mul_mul_eq_one_iff` | `c⁻¹ a⁻¹ (d⁻¹ b⁻¹) a b c d = 1 ↔ a b (c d) = b d (a c)` in any group |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 45 declarations.

## PR 204 (preparation): countable sets of permutations, assembly via step C3 and subgroup lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook111Perm.lean` (Scottish Book Problem 111, countable sets of permutations in finitely generated subgroups of `S∞`); client files unchanged. In `GroupTheory/Perm/CountableFG.lean` the proof of `Equiv.Perm.CountableFG.exists_finite_closure_levels` 40 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Subgroup.mem_of_mul_mul_inv_mem` | if `π ∈ K` and `π x π⁻¹ ∈ K`, then `x ∈ K` |
| `Subgroup.subset_of_forall_exists_mul_mul` | if `τ, π, σ ∈ K` and every `s ∈ S` has one of `s`, `τ s` equal to `a b c` with `π a π⁻¹, σ b σ⁻¹, π c π⁻¹ ∈ K`, then `S ⊆ K` |
| `Equiv.Perm.CountableFG.exists_forall_exists_mul_mul_fixOn` | fixed `τ, πU, πV` such that for every `s` one of `s`, `τ s` is `a b c` with `πU a πU⁻¹`, `πV b πV⁻¹`, `πU c πU⁻¹` supported in the even points of level `0` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 54 declarations.

## PR 205 (preparation): Stolz-type limits on blocks, shorter proofs (2026-11-24, not sent)

Clients: `Funktor/P28/Shift.lean` (Scottish Book Problem 28, Cesàro means of rearranged series); client files unchanged. In `Analysis/SpecificLimits/Blocks.lean` the proof of `tendsto_partialSups_div_natCast` 40 → 16 lines and the proof of `tendsto_div_natCast_of_blocks` 40 → 19 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `tendsto_div_natCast_of_forall_abs_le` | if for every `ε > 0` there is `C` with eventually `\|f k\| ≤ ε k + C`, then `f k / k → 0` |
| `partialSups_le_sup_of_monotone` | if `f i ≤ g i` for `i ≥ i₀` and `g` is monotone, then `partialSups f k ≤ partialSups f i₀ ⊔ g k` (any semilattice) |
| `abs_sub_le_mul_sub_of_forall_ge` | telescoping: increments `\|a (j+1) - a j\| ≤ c (b (j+1) - b j)` for `j ≥ j₀` give `\|a j - a j₀\| ≤ c (b j - b j₀)` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 206 (preparation): smooth nowhere analytic function, dominant term as lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook17_1.lean` (Scottish Book Problem 17.1); client files unchanged. In `Analysis/SpecialFunctions/SmoothNowhereAnalytic.lean` the proof of `Real.SmoothNowhereAnalytic.sum_abs_iteratedDeriv_F_ge` 40 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.SmoothNowhereAnalytic.abs_iteratedDeriv_u_three_mul_add` | `\|u_j^{(3j+e)}(x)\| = λ_j^e \|cos^{(3j+e)}(λ_j x)\|` (the factor `λ_j^{-3j}` cancels) |
| `Real.SmoothNowhereAnalytic.L_le_abs_iteratedDeriv_u_add_abs` | `λ_j ≤ \|u_j^{(3j+1)}(x)\| + \|u_j^{(3j+2)}(x)\|` (the `j`-th term dominates at these orders) |
| `Real.SmoothNowhereAnalytic.L_succ` | the recursion `λ_{k+1} = 2(k+1) λ_k^{3k+5} + 2 + (3k+5)! (k+2)^{3k+5}` in `ℝ` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 207 (preparation): plane step of adapted orthogonal sequences via two inner-product lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook154.lean` (Scottish Book Problem 154, an orthogonal system closed in `C[0, 1]` without spectrum-preserving uniform approximation); client files unchanged. In `Analysis/InnerProductSpace/AdaptedOrthogonal.lean` the proof of `AdaptedOrthogonal.exists_pair_of_quadratic` 40 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `inner_smul_add_smul_of_inner_eq_zero` | for `x ⟂ y`: `⟪a₁ x + b₁ y, a₂ x + b₂ y⟫ = a₁ a₂ ‖x‖² + b₁ b₂ ‖y‖²` |
| `smul_add_smul_ne_zero_of_inner_eq_zero` | for `x ⟂ y`, `y ≠ 0`, `b ≠ 0`: `a x + b y ≠ 0` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 34 declarations.

## PR 208 (preparation): Kulesza's Lemma 1.3.1 in cone form via prefixes of sequences of `E3` (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` (Problems 127 and 133); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.coneIn_of_V_subset` 39 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `KuleszaSpace.conc_const_mem` | a list with all entries in `S`, continued by a constant in `S`, takes all its values in `S` |
| `KuleszaSpace.exists_mem_E3_map_range_eq` | a list `q` outside `B`, a point `b ∈ B` and a list of points labelled `(\|q\|, b)` form a prefix of a sequence of `E3`, as soon as the label `(\|q\|, b)` is used |
| `KuleszaSpace.mem_V_of_map_range_eq_append_cons` | two sequences starting with `q ++ x :: d` and `q ++ b :: d`, with `b ∈ B` and `dist x b < (t + 1)⁻¹` for `t = \|q\| + 1 + \|d\|`: the first lies in `V t` of the second |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 80 declarations.

## PR 209 (preparation): branches of Oxtoby's tree in the Banach–Mazur game (2026-11-24, not sent)

Clients: `Topology/Baire/BanachMazurGameOne.lean`, through it Problem 43 (`Funktor/ScottishBook43.lean`); client files unchanged. In `Topology/Baire/BanachMazurGame.lean` the proof of `BanachMazur.mem_of_mem_iInter_tree` 39 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BanachMazur.history_eq_of_succ` | positions `L n` with `L 0 = []` and `L (n + 1) = L n ++ [u n]` are the histories of `u` |
| `BanachMazur.answer_concat_subset` | II's answer to a legal move `U` at `l` lies inside II's previous answer at `l` |
| `BanachMazur.eq_of_mem_tree_of_mem_answer` | two positions of the same depth of Oxtoby's tree whose answers share a point are equal |
| `BanachMazur.isPlay_of_forall_mem_moves` | moves of player I that are legal at each position of their own history form a play |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 210 (preparation): subtracting point masses in Mazur's theorem on sequentially continuous functionals (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10.lean` (Problem 10); client files unchanged. In `Topology/Algebra/Module/SeqContinuousPi.lean` the proof of `LinearMap.exists_finset_eq_sum_of_seqContinuous` 39 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LinearMap.sub_sum_smul_proj_apply` | `(f - ∑ t ∈ S, a t • proj t) x = f x - ∑ t ∈ S, a t * x t` |
| `LinearMap.seqContinuous_sub_sum_smul_proj` | subtracting a finite combination of evaluations from a sequentially continuous functional on `ι → ℝ` keeps it sequentially continuous |
| `LinearMap.sub_sum_smul_proj_apply_single` | if `S` contains every `t` with `f (eₜ) ≠ 0`, then `f - ∑ t ∈ S, f (eₜ) • proj t` vanishes on every `eᵤ` |

Build and axioms as for PR 199; `#lint` on a copy of the file: 0 errors in 38 declarations.

## PR 211 (preparation): specialisation and transfer steps for the fibres of the affine pencil (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Chart.lean`, through it `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 (`Funktor/Open/P20_1/Main.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/AffinePencil.lean` the proof of `Bertini.finite_reducible_fibres` 39 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.map_evalRingHom_comp_substHom` | specialising the generic substitution `s₁ ↦ t - c s₂` over `K[t]` at `t = t₀` gives the substitution `s₁ ↦ t₀ - c s₂` over `K` |
| `Bertini.map_paramHom_comp_substHom` | mapping the generic substitution over `K[t]` along `K[t] → k = K(s₁ + c s₂)`, `t ↦ s₁ + c s₂`, gives the substitution `s₁ ↦ (s₁ + c s₂) - c s₂` over `k` |
| `Bertini.irreducible_map_paramAlgebraClosure` | if the fibre `g(z, s₂, (s₁ + c s₂) - c s₂, y)` is irreducible over the algebraic closure `Ω` of `k`, then the generic fibre `g(z, s₂, t - c s₂, y)` over `K[t]`, as a polynomial in `y, z, s₂` mapped along `K[t] → Ω`, is irreducible |

Build `--wfail` of the module and its clients (one build for PRs 211–222: the 12 changed modules and every module of the repository that imports them, 53 modules, 9255 jobs, 0 warnings; client axioms 24 / 24 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 212 (preparation): pointwise steps of the telescoping identity in Fisher's construction (2026-11-24, not sent)

Clients: `Order/Hom/RealSchreier.lean`, through it `Topology/Order/UnitIntervalSchreier.lean` and Problem 111 (`Funktor/ScottishBook111.lean`); client files unchanged. In `Order/Hom/FisherTrick.lean` the proof of `OrderIso.telescope_eq` 39 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OrderIso.symm_mem_image_pow_iff` | `f⁻¹ x ∈ f ^ k '' Z ↔ x ∈ f ^ (k + 1) '' Z` |
| `OrderIso.telescope_apply_of_forall_notMem` | the telescoping product `∏ j, S ^ j * a * S⁻¹ ^ j` fixes every point outside all translates `S ^ j '' Z` |
| `OrderIso.apply_telescope_symm_apply_of_mem_succ` | on `S ^ (j + 1) '' Z`, `a * (S * P * S⁻¹)` agrees with the conjugate of `a` by `S ^ (j + 1)`, where `P` is the telescoping product |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 27 declarations.

## PR 213 (preparation): measure bound and continuity of translation on sets for translation in measure (2026-11-24, not sent)

Clients: `Funktor/ScottishBook24.lean` (Scottish Book Problem 24, Mazur's "two small beers"); client files unchanged. In `MeasureTheory/Function/TranslationInMeasure.lean` the proof of `MeasureTheory.tendsto_volume_setOf_le_abs_sub_comp_add` 39 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.measure_setOf_le_abs_sub_comp_le` | measure form of `setOf_le_abs_sub_comp_subset`: if `σ` maps `S` into `C`, then `μ {t ∈ S \| ε ≤ \|g (σ t) - g t\|}` is at most `μ {C, M < \|g\|} + μ (σ ⁻¹' {C, M < \|g\|}) + ∑ₖ μ ((σ ⁻¹' A k) ∆ A k)` for the cells `A k` of width `δ ≤ ε` |
| `MeasureTheory.tendsto_volume_preimage_add_right_symmDiff` | for `A ⊆ ℝ` null-measurable of finite measure, `volume (((· + τ) ⁻¹' A) ∆ A) → 0` as `τ → 0` |
| `MeasureTheory.tendsto_sum_volume_preimage_add_right_symmDiff` | the same for finite sums `∑ i ∈ s, volume (((· + τ) ⁻¹' A i) ∆ A i)` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 214 (preparation): inserting a pair into an admissible labelling via two insertion lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook47.lean` and `Funktor/ScottishBook47Four.lean` (Scottish Book Problem 47, axial permutations, and its variant `four`); client files unchanged. In `Combinatorics/BackAndForth.lean` the proof of `BackAndForth.isAdm_insert` 39 → 4 lines; the statement is unchanged; the module docstring names the new lemmas. The proof of `BackAndForth.isFunc_insert` (statement unchanged) now also reuses `functional_insert` instead of repeating its case analysis.

| Declaration | Content |
|---|---|
| `BackAndForth.functional_insert` | inserting `(x, c)` with `x` not yet labelled keeps a finite set of pairs functional |
| `BackAndForth.injOn_classes_insert` | for any `p : X → ι`, inserting `(x, c)` keeps a finite set of pairs injective on the classes of `p` if no point of the class of `x` already carries the label `c` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 215 (preparation): tail of the n-dimensional Landau kernel via Fubini on a cylinder (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LandauKernelContDiff.lean`, `Funktor/P14/Polynomial.lean` and (through `LandauKernelContDiff`) `Funktor/P14/Approx.lean`, used by `Funktor/ScottishBook14.lean` (Scottish Book Problem 14); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `LandauKernel.integral_indicator_kernel` 39 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.indicator_eval_preimage_prod` | the indicator of the cylinder `{z \| z i ∈ s}` times `∏ j, g j (z j)` is the product with the `i`-th factor `g i` replaced by `s.indicator (g i)` |
| `MeasureTheory.integral_indicator_eval_preimage_prod` | for a product of σ-finite measures: `∫_{z i ∈ s} ∏ j, g j (z j) = (∫_s g i) · ∏_{j ≠ i} ∫ g j` |
| `LandauKernel.integral_indicator_profile_div` | the rescaled kernel `profile N (t / R) / (R · mass N)` has mass `tailMass N (d / R) / mass N` on `{d ≤ \|t\|}` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 31 declarations.

## PR 216 (preparation): Hahn–Banach along an embedding bounded below, as three lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkLp.lean` and `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkContinuousMap.lean`, used by `Funktor/ScottishBook49i.lean` and `Funktor/ScottishBook49iii.lean` (Scottish Book Problem 49 (i) and (iii), Szlenk index and universal spaces); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.closedBall_subset_image_restrict` 39 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousLinearMap.injective_of_mul_norm_le` | if `0 < c` and `c * ‖x‖ ≤ ‖T x‖` for all `x`, then `T` is injective |
| `ContinuousLinearMap.norm_apply_le_div_mul_of_mul_norm_le` | if `c * ‖x‖ ≤ ‖T x‖` and `‖f‖ ≤ r`, then `‖f x‖ ≤ r / c * ‖T x‖` |
| `ContinuousLinearMap.exists_comp_eq_of_mul_norm_le` | Hahn–Banach: if `c * ‖x‖ ≤ ‖T x‖` and `‖f‖ ≤ r`, then `f = g ∘ T` for some `g ∈ Y*` with `‖g‖ ≤ r / c` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 217 (preparation): Cantor-space embedding via a Cantor parametrisation of the dual ball and a norming-family isometry (2026-11-24, not sent)

Clients: `Funktor/ScottishBook49ii.lean` (Scottish Book Problem 49 (ii), a space with a basis universal for spaces with a basis); client files unchanged. In `Analysis/Normed/Module/CantorUniversal.lean` the proof of `CantorUniversal.exists_linearIsometry_cantor` 39 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `CantorUniversal.exists_continuous_range_eq_weakDual_closedBall` | for separable `E`, the weak-* closed unit ball of the dual is the range of a continuous map from the Cantor space `ℕ → Bool` (Banach–Alaoglu, metrizability, Hausdorff–Alexandroff) |
| `CantorUniversal.nonempty_linearIsometry_of_norming` | a weak-* continuous family `g : X → WeakDual ℝ E` on a compact space, of functionals of norm at most `1` and norming (`∀ x, ∃ t, g t x = ‖x‖`), gives a linear isometry `E →ₗᵢ[ℝ] C(X, ℝ)` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 45 declarations.

## PR 218 (preparation): three homomorphisms, continuity via local constancy modulo open normal subgroups (2026-11-24, not sent)

Clients: `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45 for three homomorphisms, groups with small open normal subgroups); client files unchanged. In `Topology/Algebra/Group/ThreeHomomorphisms.lean` the proof of `MonoidHom.continuous_mul_mul_of_continuousOn_residual` 38 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousWithinAt.eventually_mk_eq` | a map into a topological group continuous within `s` at `x₀` is, modulo any open subgroup `N`, eventually equal to its value at `x₀` near `x₀` within `s` |
| `continuous_of_forall_eventually_mk_eq` | if every neighbourhood of `1` in `K` contains an open normal subgroup, a map into `K` that is locally constant modulo every open normal subgroup is continuous |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 219 (preparation): continuity of polynomial maps, sequential step and comeagre translates as lemmas (2026-11-24, not sent)

Clients: `Funktor/Open/P45/Nilpotent.lean` (Scottish Book Problem 45 for nilpotent groups) and the library module `Topology/Algebra/Group/BorelProduct.lean` (behind Problem 45 in `Funktor/Open/P45/Borel.lean`, `Baire.lean` and `Three.lean`); client files unchanged. In `Topology/Algebra/Group/PolynomialMap.lean` the proof of `Group.IsPolynomialMapOfDegreeLE.continuous_of_continuousOn_residual` 38 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `preimage_mul_right_mem_residual` | in a topological group the preimage of a comeagre set under `g ↦ g * a` is comeagre |
| `preimage_mul_left_mem_residual` | in a topological group the preimage of a comeagre set under `g ↦ a * g` is comeagre |
| `continuous_of_continuousOn_residual_of_forall_continuous_inv_mul` | a map from a first-countable Baire topological group to a topological group, continuous on a comeagre set and with all differences `x ↦ (φ x)⁻¹ * φ (x * h)` continuous, is continuous |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 220 (preparation): approximation from below and choice of indices for the weak distributive law (2026-11-24, not sent)

Clients: Problem 163 (`Funktor/ScottishBook163.lean`); client files unchanged. In `Order/BooleanAlgebra/CountablyAdditive.lean` the proof of `IsCountablyAdditive.weaklyDistributive` 38 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsCountablyAdditive.tendsto_sdiff_of_monotone` | if `s` is monotone and `c ≤ ⨆ k, s k`, then `μ (c \ s k) → 0` |
| `IsCountablyAdditive.exists_map_sdiff_iInf_le` | for nonnegative `μ`, if `μ (c \ s i k) → 0` as `k → ∞` for every `i`, then for every `ε > 0` some `φ : ℕ → ℕ` has `μ (c \ ⨅ i, s i (φ i)) ≤ ε` |
| `IsCountablyAdditive.eq_bot_of_forall_pos_le` | for strictly positive `μ`, if `μ x ≤ ε` for every `ε > 0`, then `x = ⊥` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 221 (preparation): the piecewise linear map `pl` on each half of `[a, b]` (2026-11-24, not sent)

Clients: `OxtobyUlam/Cut.lean` and through `Step.lean`, `Phase.lean`, `Construct.lean`, `Compare.lean`, `Euclid.lean` Problems 139 (`Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean`) and 170 (`Funktor/ScottishBook170Main.lean`); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Split.lean` the proof of `OxtobyUlam.pl_pl` 38 → 9 lines; the statement is unchanged; the module docstring names the new lemmas (two pre-existing docstring lines over 100 characters are reflowed).

| Declaration | Content |
|---|---|
| `OxtobyUlam.pl_mem_Icc_of_mem_left` | if `a < p < b`, `a ≤ q` and `s ∈ [a, p]`, then `pl a p q b s ∈ [a, q]` |
| `OxtobyUlam.pl_mem_Icc_of_mem_right` | if `a < p < b`, `q ≤ b` and `s ∈ [p, b]`, then `pl a p q b s ∈ [q, b]` |
| `OxtobyUlam.pl_pl_of_mem_left` | if `a < p, q < b` and `s ∈ [a, p]`, then `pl a q p b (pl a p q b s) = s` |
| `OxtobyUlam.pl_pl_of_mem_right` | if `a < p, q < b` and `s ∈ [p, b]`, then `pl a q p b (pl a p q b s) = s` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 51 declarations.

## PR 222 (preparation): the layer-cake step and the integrated distribution bound in nonlinear interpolation (2026-11-24, not sent)

Clients: `MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` and Problem 87 (`Funktor/ScottishBook87.lean`, which imports both modules); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Basic.lean` the proof of `MeasureTheory.NonlinearInterpolation.lintegral_rpow_le` 38 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.lintegral_ofReal_abs_rpow_eq_lintegral_meas_lt` | for a.e.-measurable `u`, `c > 0` and `g > 0`, `∫ |u| ^ g = c ^ g * (g * ∫_{t > 0} ν {‖u‖ / c > t} * t ^ (g - 1))` (layer cake) |
| `MeasureTheory.NonlinearInterpolation.lintegral_meas_lt_div_mul_le` | under the hypotheses of the interpolation theorem, `∫_{t > 0} ν {‖U x‖ / (M_α + 2) > t} * t ^ (γ - 1) ≤ (L ^ β / (γ - β) + [α < ∞] (1 / γ + 1 / (α - γ))) * ∫ |x| ^ γ` |

Build and axioms as for PR 211; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 223 (preparation): maximal separated sets in `LipschitzCurve` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook93.lean` (Scottish Book Problem 93, Mazur); client files unchanged. In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `LipschitzCurve.exists_maximal_separated` 38 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LipschitzCurve.separated_singleton` | a singleton is `ε`-separated |
| `LipschitzCurve.Separated.insert` | adding a point at distance `≥ ε` from all points of an `ε`-separated finite set keeps it `ε`-separated |
| `Finset.exists_card_max_of_card_le` | a property of finite sets that holds for some set and only for sets with at most `M` elements holds for a set of maximal cardinality |

Build `--wfail` of the module and its clients (one build for PRs 223–234: the 12 changed modules and every module of the repository that imports them, 62 modules, 9273 jobs, 0 warnings; client axioms 26 / 26 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 224 (preparation): signed sums over subsets in `MixedDiff` (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Algebra/Group/FrechetDegree.lean` (imported by `Funktor/ScottishBook55.lean`) and `Funktor/Open/P56/Differences.lean` (imported by `Funktor/Open/P56/Transfer.lean`), behind Scottish Book Problems 55 and 56; client files unchanged. In `Algebra/Group/MixedDiff.lean` the proof of `Finset.sum_powerset_neg_one_pow_card_mul_eq_zero` 38 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.sum_powerset_insert_neg_one_pow_card_mul` | for `a ∉ T`, `∑_{S ⊆ insert a T} (-1)^#S g S = ∑_{S ⊆ T} (-1)^#S (g S - g (insert a S))` (any commutative ring) |
| `Finset.sum_powerset_insert_neg_one_pow_card_mul_eq_zero` | for `a ∉ T`, this signed sum vanishes if `g (insert a S) = g S` for all `S ⊆ T` |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 225 (preparation): contraction of the punctured sphere in `SphereLift` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook46.lean`, `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook135.lean` (Scottish Book Problems 46, 123 and 135); client files unchanged. In `Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.contractible_punct` 37 → 3 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `SphereLift.Sph.neg_ne_self` | the antipode `-q` of a point `q` of the unit sphere differs from `q` |
| `SphereLift.smul_sub_smul_ne_zero` | for unit vectors `x ≠ q` and `s ∈ [0, 1]`, `(1 - s) x - s q ≠ 0` |
| `SphereLift.nrm_smul_sub_smul_ne` | for unit vectors `x ≠ q` and `s ∈ [0, 1]`, the normalization of `(1 - s) x - s q` is not `q` |
| `SphereLift.punctHomotopy` | the homotopy from the identity of the sphere without `q` to the constant map at `-q`, `(s, x) ↦ ((1 - s) x - s q) / ‖(1 - s) x - s q‖` |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 226 (preparation): Schauder–Tychonoff fixed point theorem from two lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook42.lean` and `Funktor/ScottishBook54.lean` (Scottish Book Problem 42, continuous maps of convex bodies have a fixed point, and Problem 54, locally convex variant); client files unchanged. In `Topology/FixedPoint/Tychonoff.lean` the proof of `Brouwer.tychonoff_fixed_point` 37 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Brouwer.exists_forall_sub_mem_closure_of_isCompact` | for a continuous self-map `f` of a nonempty compact convex `K` in a Hausdorff space there is one `y ∈ K` with `f y - y ∈ closure W` for every symmetric convex open neighbourhood `W` of `0` (compactness and directedness of the approximate fixed point sets) |
| `Brouwer.exists_symm_convex_isOpen_notMem_closure` | in a `T₁` locally convex space a vector `z ≠ 0` lies outside the closure of some symmetric convex open neighbourhood of `0` |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 227 (preparation): integral of the Jacobian of a retraction, as three lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/FixedPoint/Brouwer.lean`, through `FormalConjecturesForMathlib/Topology/FixedPoint/BrouwerConvex.lean` (used by `Tychonoff.lean`, `LebesgueCoveringDimensionSquare.lean`) and `FormalConjecturesForMathlib/Topology/FixedPoint/Kakutani.lean`, used by `Funktor/ScottishBook36.lean`, `Funktor/ScottishBook42.lean` and `Funktor/ScottishBook54.lean` (Scottish Book Problems 36, retraction of the Hilbert ball onto its sphere, 42, fixed points of convex bodies, and 54, locally convex variant); client files unchanged. In `Topology/FixedPoint/NoRetraction.lean` the proof of `Brouwer.integral_det_fderiv_eq_measure_ball` 37 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Brouwer.sum_eq_one_of_det_weights` | if `det (1 + A) = ∑ j, w j * det (1 + t j • A)` for all continuous linear `A`, then `∑ j, w j = 1` |
| `Brouwer.det_fderiv_eq_sum_of_det_weights` | with such weights, at a point where `r` is differentiable, `det Dr x = ∑ j, w j * det (1 + t j • D(r - id) x)` |
| `Brouwer.integrableOn_det_id_add_smul_fderiv` | if `g` is `C¹` on an open set containing the closed unit ball, `x ↦ det (1 + s • Dg x)` is integrable on the open unit ball for every `s` and every additive Haar measure |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 228 (preparation): no Kuratowski partition below the continuum, as three lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean`, used by `FormalConjecturesForMathlib/Topology/Algebra/Group/NilpotentByCountable.lean`, `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean` and `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`, `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45, continuity of homomorphisms with the Baire property); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum` 37 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Cardinal.nonempty_embedding_real_of_mk_le_continuum` | a type with `#α ≤ 𝔠` embeds into `ℝ` |
| `Cardinal.continuum_le_mk_of_continuum_le_mk_image` | if `𝔠 ≤ #(f '' s)` for a map `f : α → ℝ`, then `𝔠 ≤ #s` |
| `BaireMeasurableSet.exists_isGδ_isSeparable_subset_continuum_le_mk_image` | in a complete metric space, a non-meagre set `s` with the Baire property, for `h` continuous on a comeagre `G` with meagre fibres on `s`, contains in `s ∩ G` a separable `Gδ` set whose image under `h` has at least continuum many points |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 229 (preparation): self-similarity of the fair coin measure via a cylinder identity and the shifted restriction (2026-11-24, not sent)

Clients: `Funktor/Open/P185/Main.lean` (Scottish Book Problem 185 (Saks), the entry's version with one increment is false); client files unchanged. In `Probability/CantorDistribution/SelfSimilar.lean` the proof of `CantorSpace.coinMeasure_head_inter_shift` 37 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `CantorSpace.shift_preimage_pi_inter_head` | the shift-preimage of a cylinder `Set.pi s t`, intersected with `{x \| x 0 = b}`, is the cylinder over `insert 0 (s.map succ)` with `{b}` in coordinate `0` and `t (i - 1)` elsewhere |
| `CantorSpace.two_smul_map_shift_restrict_head` | `2 • (coinMeasure.restrict {x \| x 0 = b}).map shift = coinMeasure` (checked on cylinders with `Measure.eq_infinitePi`) |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 230 (preparation): almost everywhere constancy via rational sublevel sets and a zero-one dichotomy at each real (2026-11-24, not sent)

Clients: `Funktor/ScottishBook82.lean` (Scottish Book Problem 82, mutually independent functions); client files unchanged. In `Probability/AEConst.lean` the proof of `MeasureTheory.exists_ae_eq_const_of_measure_Ioo_rat` 37 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.measure_lt_rat_eq_zero_or_one_of_measure_Ioo_rat` | if every `f ⁻¹' Ioo a b` with `a b : ℚ` has probability `0` or `1`, so does every `{t \| f t < q}` with `q : ℚ` (union of `Ioo (q - n) q`) |
| `MeasureTheory.ae_lt_or_ae_not_lt_of_measure_lt_rat` | for measurable `f` whose rational sublevel sets have probability `0` or `1`, for every real `c` either `f < c` a.s. or `¬ f < c` a.s. |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 231 (preparation): generic hyperplanes are null via a Tonelli lemma on pairs and a product-square bound (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Cut.lean` (through `Step`, `Phase`, `Construct`, `Compare`, `Euclid` to `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean`, Scottish Book Problem 139, and `Funktor/ScottishBook170Main.lean`, Scottish Book Problem 170); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Generic.lean` the proof of `OxtobyUlam.ae_hyperplane_null` 37 → 4 lines; the statement is unchanged; the module docstring names the new lemmas (and is rewrapped to 100 columns).

| Declaration | Content |
|---|---|
| `OxtobyUlam.measurableSet_dotProduct_sub_eq_zero` | the set of triples `(w, x, x')` with `w ⬝ᵥ (x - x') = 0` is measurable (closed) |
| `OxtobyUlam.ae_prod_dotProduct_sub_eq_zero` | for an s-finite `m` without atoms, for Lebesgue-a.e. `w` the pairs with `w ⬝ᵥ (x - x') = 0` are `m ⊗ m`-null (Tonelli, null linear hyperplanes off the diagonal, null diagonal) |
| `OxtobyUlam.measure_dotProduct_eq_eq_zero_of_prod` | for s-finite `m`, if those pairs are `m ⊗ m`-null then `m {x \| w ⬝ᵥ x = t} = 0` for every `t` (since `m(H)² = (m ⊗ m)(H ×ˢ H)`) |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 232 (preparation): packing into one cube via three translation lemmas for boxes (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10_1.lean` (Scottish Book entry 10.1, a sack for the potatoes: packing convex bodies of bounded size and total volume into one cube); client files unchanged. In `Geometry/BoxPacking/Cubes.lean` the proof of `BoxPacking.exists_cube` 37 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoxPacking.disjoint_box_add` | translating two disjoint boxes by the same vector `c` keeps them disjoint |
| `BoxPacking.add_single_mul_nonneg_and_add_le` | a box in `[0, a]ᵏ` translated by `a b` along an axis, `0 ≤ b ≤ M`, lies in `[0, a (M + 1)]ᵏ` |
| `BoxPacking.disjoint_box_add_single_of_ne` | boxes in `[0, a]` along `j₀`, translated by `a b` and `a b'` along `j₀` with naturals `b ≠ b'`, are disjoint |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 233 (preparation): Banach's theorem for Lebesgue measurable functions via a measurable periodic representative (2026-11-24, not sent)

Clients: `Funktor/ScottishBook162.lean` (Scottish Book Problem 162, Banach: `limsup f (n x)` and `liminf f (n x)` are a.e. the essential supremum and infimum of a periodic `f`); client files unchanged. In `Dynamics/Ergodic/NatMulPeriodic.lean` the proof of `Function.Periodic.ae_limsup_eq_essSup_and_liminf_eq_essInf_of_nullMeasurable` 37 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NullMeasurable.exists_measurable_periodic_volume_inter_Icc_eq_zero` | a Lebesgue measurable `f : ℝ → ℝ` agrees on `[0, 1]` outside a null set with a measurable `1`-periodic `G` |
| `Function.Periodic.ae_forall_natCast_mul_eq` | if `1`-periodic `f`, `G` agree on `[0, 1]` outside a null set, then a.e. `f (n x) = G (n x)` for all `n ≥ 1` |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 234 (preparation): the missing size of a Kuhn simplex via the size map into `[0, d]` (2026-11-24, not sent)

Clients: `Combinatorics/Tucker/Labels.lean`, then `Combinatorics/Tucker/Lemma.lean`, `Topology/BorsukUlam.lean`, `MeasureTheory/Measure/HamSandwich.lean` and Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`); client files unchanged. In `Combinatorics/Tucker/Kuhn.lean` the proof of `Tucker.IsKSimplex.exists_missing_sz` 37 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.IsKSimplex.injOn_sz_sub_sz_lo` | on a Kuhn simplex, `x ↦ sz x - sz lo` is injective |
| `Tucker.IsKSimplex.image_sz_sub_sz_lo_subset` | the values `sz x - sz lo` on a Kuhn simplex lie in `[0, d]`, `d` the number of spread coordinates |

Build and axioms as for PR 223; `#lint` on a copy of the file: 0 errors in 63 declarations.

## PR 235 (preparation): Landau kernel approximation in Cʳ split into lemmas (2026-11-24, not sent)

Clients: `Funktor/P14/Approx.lean` (imported by `Funktor/ScottishBook14.lean`, Scottish Book Problem 14); client files unchanged. In `Analysis/SpecialFunctions/LandauKernelContDiff.lean` the proof of `MvPolynomial.exists_norm_iteratedFDeriv_eval_sub_le` 37 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LandauKernel.eventually_forall_norm_conv_iteratedFDeriv_sub_le` | for smooth compactly supported `φ` (any complete codomain), eventually in `N` the Landau convolutions of all `Dᵏφ`, `k ≤ r`, are uniformly within `η` of `Dᵏφ` |
| `LandauKernel.iteratedFDeriv_integral_mul_kernel` | `Dᵏ (x ↦ ∫ φ (x - z) K_{R,N} z) x = ∫ K_{R,N} z • Dᵏφ (x - z)` for smooth compactly supported `φ` |
| `LandauKernel.exists_eventuallyEq_integral_mul_kernel` | for continuous compactly supported `φ` and radius `R₀` there is `R > 0` such that for every `N` a polynomial equals the Landau convolution near every point of `closedBall 0 R₀` |

Build `--wfail` of the module and its clients (one build for PRs 235–246: the 12 changed modules and every module of the repository that imports them, 52 modules, 9263 jobs, 0 warnings; client axioms 24 / 24 standard); standard axioms; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 236 (preparation): quadratic functional equation split into lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook178GID.lean` (Scottish Book Problem 178); client files unchanged. In `Analysis/Real/QuadraticFunctionalEquation.lean` the proof of `Real.eq_mul_sq_of_add_add_sub` 37 → 4 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.map_zero_of_add_add_sub` | a solution of `f (x + y) + f (x - y) = 2 f x + 2 f y` has `f 0 = 0` |
| `Real.map_neg_of_add_add_sub` | such a solution is even: `f (-y) = f y` |
| `Real.map_natCast_mul_of_add_add_sub` | `f (n y) = n² f y` for `n : ℕ` |
| `Real.map_ratCast_of_add_add_sub` | `f q = f 1 q²` for `q : ℚ` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 237 (preparation): one step of the Lévy–Steinitz construction split into lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook106FiniteDim.lean` (Scottish Book Problem 106); client files unchanged. In `Analysis/Normed/LevySteinitz.lean` the proof of `LevySteinitz.exists_step` 37 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LevySteinitz.sum_map_append_of_toFinset_eq_sdiff` | appending to a nodup list `C ⊆ B` a nodup listing of `B \ C` gives a list with sum `∑ B` (any additive commutative monoid) |
| `LevySteinitz.norm_sum_sdiff_toFinset_le` | `‖∑_{B \ C} x‖ ≤ ‖∑_B x - z‖ + ‖∑_C x - z‖` for a nodup list `C ⊆ B` |
| `LevySteinitz.norm_sum_append_take_sub_le` | if `l` lists `G` and its `k`-th partial sum is within `A` of `(k / |G|) ∑_G x`, and `‖∑_C x - z‖ ≤ ε`, then `‖∑_{C ++ take k l} x - z‖ ≤ ε + A + ‖∑_G x‖` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 238 (preparation): exposed vertices under almost isometries via a convex-hull domination lemma and a scaling estimate (2026-11-24, not sent)

Clients: `Funktor/P41/Octagon.lean` (Scottish Book Problem 41, a three-parameter family of symmetric octagons, almost isometric polygons); client files unchanged. In `Analysis/Convex/GaugeNorm.lean` the proof of `exists_norm_sub_le_of_mem_image` 37 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LinearMap.exists_ge_of_mem_convexHull` | for a real linear functional `ψ` and `x ∈ convexHull (range V)`, some `j` has `ψ x ≤ ψ (V j)` |
| `norm_smul_sub_le_of_add_mul_norm_sub_le` | if `0 < μ`, `0 < κ`, `t + κ * ‖z - u‖ ≤ 1`, `1 ≤ μ * t` and `‖z‖ ≤ M`, then `‖μ • z - u‖ ≤ (μ - 1) * (M + κ⁻¹)` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 239 (preparation): Kulesza's planar example via a labelling lemma, uncountable preimages through a section and preconnected co-countable planar sets (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.exists_not_clopenSeparated_plane` 36 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.Countable.isPreconnected_compl_plane` | the complement of a countable subset of `ℝ × ℝ` is preconnected |
| `Set.not_countable_preimage_diff_of_section` | if `p` is a section of `f` (`f (p y) = y`) with values outside `B`, then `f ⁻¹' s \ B` is uncountable for every uncountable `s` |
| `KuleszaSpace.exists_forall_not_countable_lab` | if `#(ℕ × M) = 𝔠` and an injection `ℝ → M` avoids `B`, some labelling `c : M → ℕ × M` has every class `Lab B c k b` uncountable |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 83 declarations.

## PR 240 (preparation): short supports and the shrinking lift via Anderson's trick for supports, a conjugated commutator trick and periodic extensions of contractions (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Main.lean` (through `Circle/Simple.lean` used by `Funktor/ScottishBook29Circle.lean`, Scottish Book Problem 29 for the circle, simplicity of the group of homeomorphisms of the circle isotopic to the identity); client files unchanged. In `Topology/Homeomorph/Circle/Short.lean` the proof of `HomeoCircle.Small.mem_of_short` 36 → 10 lines and the proof of `HomeoCircle.Shrinker.exists_shrink` 36 → 11 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Win.sub_kk_mem_Ioo_of_mem_per` | if `α ≤ c` and `d ≤ α + 1`, every `x ∈ (c, d) + ℤ` satisfies `x - kk α x ∈ (c, d)` |
| `HomeoCircle.Shrinker.exists_orderIso_Ioo_mapsTo` | for `u < a < a' < m < b' < b < v` some order automorphism of `(u, v)` maps `(a, b)` into `(a', b')` |
| `HomeoCircle.Shrinker.ext_apply_mem_per` | if `σ` maps `(a, b)` into `(a', b')` with `[a, b] ⊆ [α, β]`, its periodic extension maps `(a, b) + ℤ` into `(a', b') + ℤ` |
| `HomeoCircle.Small.exists_commutator_suppIn` | a lift supported in `(c, d) + ℤ` with `[c, d] ⊂ (α, β)`, `β ≤ α + 1`, is a commutator of two lifts supported in `(α, β) + ℤ` |
| `HomeoCircle.Small.commutator_mem_of_image_subset` | if `g` moves `Q` off itself and a lift `k` maps `P` into `Q`, the commutator of two lifts supported in `P` lies in the subgroup generated by the `L`-conjugates of `g` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 241 (preparation): split the unsplittable-set lemma in SeqContinuousPi (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10.lean` (Scottish Book Problem 10, Banach–Mazur: sequentially continuous functionals on `ι → ℝ`); client files unchanged. In `Topology/Algebra/Module/SeqContinuousPi.lean` the proof of `LinearMap.exists_apply_indicator_ne_zero_unsplittable` 36 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.pairwise_disjoint_of_succ_eq_sdiff` | if `Rₙ₊₁ = Rₙ \ Pₙ` with `Pₙ ⊆ Rₙ`, the pieces `Pₙ` are pairwise disjoint |
| `Set.exists_pairwise_disjoint_of_forall_exists_sdiff` | if `p A₀` and every set with `p` splits into `B ⊆ A` and `A \ B` both with `p`, there is a pairwise disjoint sequence of sets with `p` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 40 declarations.

## PR 242 (preparation): split the conjugation step in BorelProduct (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean` and `Funktor/Open/P45/Borel.lean` (Scottish Book Problem 45, Borel products of homomorphisms without separability); client files unchanged. In `Topology/Algebra/Group/BorelProduct.lean` the proof of `MonoidHom.continuous_conj_of_continuousOn_residual` 36 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MonoidHom.continuousOn_conj_of_continuousOn` | if `x ↦ U₁ x * U₂ x` is continuous on `C`, then `x ↦ U₁ x * U₁ y * (U₁ x)⁻¹` is continuous on `C ∩ {x | x * y ∈ C}` |
| `continuous_of_continuousOn_residual_of_forall_eq_mul_left` | a map from a first-countable Baire group, continuous on a comeagre set, with `F x = ψ g (F (g * x))` for continuous `ψ g`, is continuous |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 243 (preparation): split the Lusin separation step in AutomaticContinuity (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/PolishOpenMapping.lean` and `Funktor/Open/P45/Main.lean` (Scottish Book Problem 45, Banach: Borel products of homomorphisms are continuous); client files unchanged. In `Topology/Algebra/Group/AutomaticContinuity.lean` the proof of `AutomaticContinuity.measurableSet_preimage` 36 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsOpen.exists_measurableSet_preimage_eq` | if a continuous `Φ` on a Polish space never takes the same value inside and outside an open `O`, then `O = Φ ⁻¹' B` for a Borel `B` (Lusin separation) |
| `AutomaticContinuity.Rel.of_dense` | `h ≈ h'` as soon as `μ (a * h * b) = μ (a * h' * b)` for `a, b` in a dense set (`μ` continuous, Hausdorff target) |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 244 (preparation): evaluating a factorization in the compositum for Bertini (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Pencil.lean` (and through `AffinePencil`, `Chart`, `Upper` Problem 20.1, `Funktor/Open/P20_1/Main.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Absolute.lean` the proof of `Bertini.le_natDegree_or_le_natDegree_of_mul_eq_map` 36 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MvPolynomial.eval₂Hom_comp_map_of_comp_eq` | if `g ∘ f = φ ∘ C`, then `eval₂Hom g (φ ∘ X) ∘ map f = φ` |
| `Polynomial.eval_map_eq_zero_or_of_mul_eq_map` | if `A * B = G.map f` and `G.map (ψ ∘ f)` vanishes at `z` in a domain, then `A.map ψ` or `B.map ψ` vanishes at `z` |
| `Polynomial.coeff_map_eval₂Hom_mem_closure` | coefficients of `C.map (eval₂Hom fE x)` lie in the subfield generated by `s` and `range fE` when all `x i ∈ s` |

Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 245 (preparation): consecutive knots on either side in the real Schreier construction (2026-11-24, not sent)

Clients: `Topology/Order/UnitIntervalSchreier.lean` and Problem 111 (`Funktor/ScottishBook111.lean`); client files unchanged. In `Order/Hom/RealSchreier.lean` the proof of `OrderIso.RealSchreier.knotSeq_spec` 36 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OrderIso.RealSchreier.apply_neg_knots_succ_lt_and_lt_apply_knots_succ` | for `n ≤ k / 4`: `f n (-knots f c (k + 1)) < c * knots f c k < f n (knots f c (k + 1))` |
| `OrderIso.RealSchreier.knotSeq_lt_apply_knotSeq_add_one_and_apply_lt` | for `4 n ≤ max m (-m - 2)`: `knotSeq f m < f n (knotSeq f (m + 1))` and `f n (knotSeq f m) < knotSeq f (m + 1)`, uniformly in the sign of `m` |

The eight index identities `4 j + r = ...` of the old proof disappear: both conjuncts of `knotSeq_spec` are instances of the uniform lemma at `m = 4 j` and `m = 4 j + 2`. Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 62 declarations.

## PR 246 (preparation): order comparisons for automorphisms with disjoint supports (2026-11-24, not sent)

Clients: `Order/Hom/PiecewiseAffine.lean`, `Order/Hom/FisherTrick.lean` (and through `RealSchreier`, `UnitIntervalSchreier` Problem 111, `Funktor/ScottishBook111.lean`); client files unchanged. In `Order/Hom/Glue.lean` the proof of `OrderIso.strictMono_glueFun` 36 → 24 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OrderIso.SupportedOn.lt_apply_of_notMem` | if `f` is supported on `s`, `x ∉ s` and `x < y`, then `x < f y` |
| `OrderIso.SupportedOn.apply_lt_of_notMem` | if `f` is supported on `s`, `y ∉ s` and `x < y`, then `f x < y` |
| `OrderIso.SupportedOn.apply_lt_apply_of_disjoint` | for `f`, `g` supported on disjoint `s`, `t`, `x ∈ s`, `y ∈ t` and `x < y`: `f x < g y` |

The proof by contradiction in the case of two different pieces becomes a direct chain `f x < g y`. Build and axioms as for PR 235; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 247 (preparation): phases of the Oxtoby-Ulam construction (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Construct.lean` (and through `Compare`, `Euclid` Problems 139 and 170, `Funktor/ScottishBook139CompactGroup.lean`, `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook170Main.lean`); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Phase.lean` the proof of `OxtobyUlam.Inv.phase` 36 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.box_set_subset_drop` | for a valid cut of level `K` and `s.length ≤ K`, the box of `s` lies in the box of `s.drop m` (its ancestor) |
| `OxtobyUlam.image_box_small_of_frozen` | if the `χ`-images of the boxes of level `L` are `ε`-small and `(cut', χ')` has the same image cells up to level `L`, then the `χ'`-images of all boxes of level between `L` and `K'` are `ε`-small |
| `OxtobyUlam.Inv.iterate_symm` | `Inv.iterate` with side 2 moving (through `Inv.symm`): deeper level, same cuts below `K`, side-2 image cells of level `≤ K` frozen |

The ancestor argument with `List.take_append_drop` and the swap `Inv.symm` / `.symm` leave the proof of the phase. Build `--wfail` of the module and its clients (one build for PRs 247–258: the 12 changed modules and every module of the repository that imports them, 54 modules, 9254 jobs, 0 warnings; client axioms: all 149 theorems of the 21 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 248 (preparation): Hölder and Jensen against a probability density (2026-11-24, not sent)

Clients: `Funktor/P14/Convergence.lean` (and through it `Funktor/P14/Polynomial.lean`, Problem 14); client files unchanged. In `MeasureTheory/Integral/HolderDensity.lean` the proof of `MeasureTheory.enorm_integral_mul_rpow_le` 36 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ENNReal.lintegral_mul_le_Lp_mul_Lq_weight` | Hölder's inequality with a weight `K` for conjugate `p, q`: `∫⁻ f K ≤ (∫⁻ fᵖ K)^(1/p) (∫⁻ K)^(1/q)` |
| `ENNReal.lintegral_mul_rpow_le_of_lintegral_eq_one` | Jensen for `t ↦ tᵖ` against a density with `∫⁻ K = 1`: `(∫⁻ f K)ᵖ ≤ ∫⁻ fᵖ K` |
| `MeasureTheory.enorm_integral_mul_le_lintegral_enorm_mul` | `‖∫ v k dμ‖ₑ ≤ ∫⁻ ‖v‖ₑ k dμ` for `k ≥ 0` |

The two inequalities in `ℝ≥0∞` hold for arbitrary a.e.-measurable `f, K`, not only `‖v‖ₑ` and `ofReal k`. Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 4 declarations.

## PR 249 (preparation): the left regular representation is inducing (2026-11-24, not sent)

Clients: `Funktor/ScottishBook103SecondCountable.lean` (Problem 103); client files unchanged. In `MeasureTheory/Group/RegularRepresentation.lean` the proof of `MeasureTheory.isInducing_regRep` 36 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsTopologicalGroup.isInducing_of_comap_nhds_one_le` | a continuous homomorphism `f` of topological groups with `comap f (𝓝 1) ≤ 𝓝 1` is inducing |
| `MeasureTheory.exists_isOpen_one_mem_mul_inv_subset` | in a locally compact group with a measure finite on compacts, every `W ∈ 𝓝 1` contains `V V⁻¹` for an open `V ∋ 1` with `μ V < ∞` |
| `MeasureTheory.dist_leftTransl_indicator` | for `g ∉ V V⁻¹` the translate of `1_V` in `L²` is at distance `√(2 μ V)` from `1_V` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 250 (preparation): maximal separated subsets in the separable-range theorem (2026-11-24, not sent)

Clients: `Topology/Baire/KuratowskiPartition.lean`, `Topology/Algebra/Group/BorelProduct.lean` (and through `KuratowskiPartitionContinuum`, `BaireProduct`, `NilpotentByCountable`, `ThreeHomomorphisms`, Problem 45: `Funktor/Open/P45/Borel.lean`, `Funktor/Open/P45/Baire.lean`); client files unchanged. In `MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of `Metric.exists_not_countable_pairwise_le_dist` 36 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.exists_maximal_subset_pairwise` | every set `s` has a maximal subset whose points are pairwise related by `r` (Zorn) |
| `Metric.exists_dist_lt_of_maximal_pairwise_le_dist` | for `ε > 0`, a maximal `ε`-separated subset of `s` is an `ε`-net of `s` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 251 (preparation): Banach–Steinhaus for coordinates of local linear maps on c₀ (2026-11-24, not sent)

Clients: Problem 6 (`Funktor/ScottishBook6.lean`); client files unchanged. In `Analysis/Normed/Operator/LocalUniformBound.lean` the proof of `LocalUniformBound.uniform_bound` 36 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalUniformBound.apply_eq_sum_of_forall_lt` | if coordinate `n` of a linear `Φ` depends only on the first `K` coordinates, then `Φ y n = Σ_{i < K} y i · Φ (single i 1) n` (any semiring, any index type) |
| `LocalUniformBound.abs_sum_mul_le` | for `f ∈ c₀`: `|Σ_{i ∈ s} f i · a i| ≤ (Σ_{i ∈ s} |a i|) · ‖f‖` |
| `LocalUniformBound.exists_forall_abs_apply_le_mul_norm` | Banach–Steinhaus: a linear map from a Banach space to `ι → ℝ` with bounded coordinates and pointwise bounded values satisfies `|L f n| ≤ C ‖f‖` uniformly |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 252 (preparation): expansion and coefficients in the polarization identity (2026-11-24, not sent)

Clients: Problem 73 (`Funktor/ScottishBook73.lean`); client files unchanged. In `Analysis/Normed/Module/Multilinear/Polarization.lean` the proof of `ContinuousMultilinearMap.sum_boolSign_smul_apply_diag` 36 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Fintype.prod_surjective_eq_prod_perm` / `Fintype.sum_surjective_eq_sum_perm` | a product (sum) over the surjective self-maps of a finite type is a product (sum) over its permutations |
| `ContinuousMultilinearMap.sum_boolSign_mul_prod` | `Σ_ε Π εᵢ Π ε_{f i}` is `2ⁿ` if `f : Fin n → Fin n` is surjective and `0` otherwise |
| `ContinuousMultilinearMap.apply_sum_smul_diag` | `F (Σ cⱼ xⱼ, …, Σ cⱼ xⱼ) = Σ_{f : ι → κ} (Π_i c_{f i}) • F (x ∘ f)` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 253 (preparation): the last step of Kulesza's Lemma 1.3.3 split into lemmas (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` (with `Funktor/P127/ClopenSeparation.lean`, Scottish Book Problems 127 and 133); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.not_forall_coneIn` 35 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `KuleszaSpace.mem_V_of_map_range_eq_append` | a sequence `τ` starting with `l ++ d`, where `l` is an initial segment of `σ` of length `≥ t`, lies in the neighbourhood `V t σ` |
| `KuleszaSpace.exists_mem_V_of_coneIn` | for `σ` outside `B` and `t ≤ n`, a cone on an uncountably full set over the first `n` values of `σ` contains a point of `E3` in `V t σ` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 85 declarations.

## PR 254 (preparation): strict monotonicity of the periodic extension split into lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Commutator.lean` (via `Circle/Short.lean`, `Circle/Main.lean`, `Circle/Simple.lean`, imported by `Funktor/ScottishBook29Circle.lean`, Scottish Book Problem 29); client files unchanged. In `Topology/Homeomorph/Circle/Lift.lean` the proof of `HomeoCircle.Lift.strictMono_extFun` 35 → 5 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Lift.coe_apply_lt_of_not_mem` | for an order automorphism `σ` of `(α, β)`, `s ∈ (α, β)` and `t > s` with `t ∉ (α, β)`: `σ s < t` |
| `HomeoCircle.Lift.lt_coe_apply_of_not_mem` | for an order automorphism `σ` of `(α, β)`, `t ∈ (α, β)` and `s < t` with `s ∉ (α, β)`: `s < σ t` |
| `HomeoCircle.Lift.extFun_lt_extFun_of_kk_eq` | if `x < y` lie in the same period window (`⌊x - α⌋ = ⌊y - α⌋`), then `extFun σ x < extFun σ y` (no hypothesis on `β`) |
| `HomeoCircle.Lift.extFun_lt_extFun_of_kk_lt` | for `β ≤ α + 1`, if `⌊x - α⌋ < ⌊y - α⌋` then `extFun σ x < extFun σ y` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 255 (preparation): the combinatorial core of "no Kuratowski partition" split into lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartitionContinuum.lean` and `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean` (with `ThreeHomomorphisms.lean`, `NilpotentByCountable.lean`; used by `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Three.lean` and `Funktor/Open/P45/NilpotentByCountable*.lean`, Scottish Book Problem 45); client files unchanged. In `Topology/Baire/KuratowskiPartition.lean` the proof of `isMeagre_iUnion_of_exists_mem_subset` 35 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Cardinal.mk_prod_uLift_bool_le_continuum` | `#α ≤ 𝔠 → #(α × ULift Bool) ≤ 𝔠` |
| `Set.image_subset_of_subset_biUnion_preimage` | if `h` is constant `c i` on every `A i` and `B ⊆ ⋃ i ∈ c ⁻¹' Z, A i`, then `h '' B ⊆ Z` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 256 (preparation): descent of splittings through a finitely generated subalgebra (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Pencil.lean` (and through `AffinePencil`, `Chart`, `Upper` Problem 20.1, `Funktor/Open/P20_1/Main.lean`) and `RingTheory/MvPolynomial/Bertini/Real.lean` (and through `RealStep` Problem 20.1 over the real numbers, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Specialize.lean` the proof of `Bertini.SplitsBelow.descend` 35 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.coeff_mem_adjoin_of_coeffs_subset` | if the coefficients of `Q` lie in a finite set `s`, every coefficient of `Q` lies in `Algebra.adjoin R s` |
| `Bertini.SplitsBelow.exists_fg` | if the image of `P` in an `L`-algebra `L'` splits below `d`, it already splits below `d` in a finitely generated subalgebra of `L'` |
| `Bertini.SplitsBelow.of_algHom` | if the image of `P` in an `L`-algebra `A` splits below `d` and `φ : A →ₐ[L] L`, then `P` splits below `d` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 257 (preparation): thickened null sets have small mass (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Step.lean` (and through `Phase`, `Construct`, `Compare`, `Euclid` Problems 139, `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean`, and 170, `Funktor/ScottishBook170Main.lean`); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.eventually_strip_small` 35 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.tendsto_measureReal_inter_le_add_one_div` | for a finite measure, if `s ∩ {f ≤ c}` is null then `m.real (s ∩ {f ≤ c + 1 / (k + 1)}) → 0` |
| `OxtobyUlam.tendsto_measureReal_inter_sub_one_div_le` | for a finite measure, if `s ∩ {c ≤ f}` is null then `m.real (s ∩ {c - 1 / (k + 1) ≤ f}) → 0` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 258 (preparation): the truncation error in L^p (2026-11-24, not sent)

Clients: `MeasureTheory/Function/NonlinearInterpolation/Basic.lean` (and through it `NonlinearInterpolation/Lipschitz.lean` and Problem 87, `Funktor/ScottishBook87.lean`); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Distribution.lean` the proof of `MeasureTheory.NonlinearInterpolation.meas_large_le` 35 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.abs_sub_clamp_rpow_le` | for `t ≥ 0`, `p > 0`: `|y - clamp_t y| ^ p ≤ |y| ^ p` if `t < |y|`, and `0` otherwise |
| `MeasureTheory.NonlinearInterpolation.eLpNorm_sub_clamp_rpow_le` | `‖x - clamp t x‖_p ^ p ≤ ∫⁻ ω, 1_{t < |x ω|} · |x ω| ^ p` |

Build and axioms as for PR 247; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 259 (preparation): orthogonality of Kazarian's packets from disjoint blocks (2026-11-24, not sent)

Clients: `Funktor/P86/Kazarian.lean` (Problem 86); client files unchanged. In `MeasureTheory/Function/L2Space/BoundedOrthonormal.lean` the proof of `BoundedOrthonormal.orthonormal_packets` 35 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoundedOrthonormal.disjoint_Ico_packetStart` | for `n ≠ n'` the pool blocks `[packetStart k n, packetStart k (n + 1))` and `[packetStart k n', packetStart k (n' + 1))` are disjoint |
| `BoundedOrthonormal.isOrtho_span_insert_image` | for orthonormal `e`, `ψ` with `e ⟂ ψ`, `n ≠ n'` and disjoint `s`, `t`: `span (e n, ψ '' s) ⟂ span (e n', ψ '' t)` |
| `BoundedOrthonormal.inner_packets_mk_mk` | the vectors of one packet `n` are orthonormal: `⟪packets ⟨n, i⟩, packets ⟨n, j⟩⟫ = if i = j then 1 else 0` |

`isOrtho_span_insert_image` holds for orthonormal families over arbitrary index types. Build `--wfail` of the module and its clients (one build for PRs 259–270: the 12 changed modules and every module of the repository that imports them, 41 modules, 9281 jobs, 0 warnings; client axioms: all 333 theorems of the 22 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 260 (preparation): merging two projections along the Baire space (2026-11-24, not sent)

Clients: `Funktor/ScottishBook40.lean` (Problem 40); client files unchanged. In `MeasureTheory/Constructions/Polish/ProjectiveClosure.lean` the proof of `MeasureTheory.inter_union_mem_projectiveSigma` 35 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NatSeqInterleave.continuous_prodMk_evenPart` | `(x, a) ↦ (x, (a (2k))ₖ)` is continuous on `X × (ℕ → ℕ)` |
| `MeasureTheory.NatSeqInterleave.continuous_prodMk_oddPart` | `(x, a) ↦ (x, (a (2k + 1))ₖ)` is continuous on `X × (ℕ → ℕ)` |
| `MeasureTheory.NatSeqInterleave.image_fst_inter_image_fst` | `π t₁ ∩ π t₂ = π (even⁻¹ t₁ ∩ odd⁻¹ t₂)` for `t₁, t₂ ⊆ X × (ℕ → ℕ)`: two witnesses are coded into one by interleaving |

`image_fst_inter_image_fst` needs no topology on `X`. Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 261 (preparation): commuting with the subgroup generated by three ranges (2026-11-24, not sent)

Clients: `Topology/Algebra/Group/ThreeHomomorphisms.lean` (and through it `Funktor/Open/P45/Three.lean`, `Funktor/Open/P45/NilpotentByCountableExample.lean`, Problem 45); client files unchanged. In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.commute_of_commute_range` 35 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Commute.of_mul_mul_eq_one` | in a group, if `x * y * z = 1` and `y`, `z` commute with `w`, then `x` commutes with `w` |
| `MonoidHom.commute_of_mem_range_sup_range_sup_range` | an element commuting with the ranges of `f₁ f₂ f₃` (arbitrary domains) commutes with every element of `f₁.range ⊔ f₂.range ⊔ f₃.range` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 262 (preparation): Cauchy bounds for the nowhere analytic function via three lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook17_1.lean` (Scottish Book entry 17.1, Zahorski: a smooth function agreeing with no analytic function on a perfect set, negative answer); client files unchanged. In `Analysis/SpecialFunctions/SmoothNowhereAnalytic.lean` the proof of `Real.SmoothNowhereAnalytic.exists_large_iteratedDeriv` 35 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.SmoothNowhereAnalytic.mul_factorial_div_pow_le_mul_factorial_div_pow` | for `0 < ρ ≤ 1`, `0 ≤ C`, the Cauchy bound `C n! / ρⁿ` is monotone in `n` |
| `Real.SmoothNowhereAnalytic.two_mul_mul_factorial_div_pow_lt` | if `2 ≤ a ρ` and `2 C ≤ n`, then `2 C n! / ρⁿ < n! aⁿ` |
| `Real.SmoothNowhereAnalytic.exists_nat_two_le_add_two_mul_and_le` | for `0 < ρ` some `k : ℕ` has `2 ≤ (k + 2) ρ` and `C ≤ k` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 263 (preparation): transfinite Szlenk image inclusion via compact iterates and directed intersections (2026-11-24, not sent)

Clients: `Analysis/Normed/Module/SzlenkContinuousMap.lean` and `Analysis/Normed/Module/SzlenkLp.lean`, behind `Funktor/ScottishBook49i.lean` (Scottish Book entry 49 (i), no universal space for separable reflexive spaces) and `Funktor/ScottishBook49iii.lean` (entry 49 (iii), no universal space for spaces with separable dual); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.iterate_image_subset` 35 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsCompact.iInter_image_subset_image_iInter` | for continuous `f` from a `T2` space to a `T1` space and a directed family of compact sets, `⋂ i, f '' K i ⊆ f '' ⋂ i, K i` |
| `WeakDual.Szlenk.isCompact_iterate` | the Szlenk iterates of a weak-* compact set are weak-* compact |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 49 declarations.

## PR 264 (preparation): gauge form of the exposed vertex estimate via three polytope gauge lemmas (2026-11-24, not sent)

Clients: `Funktor/P41/Octagon.lean` (via `Funktor/P41/Match.lean`, `Funktor/P41/Fin/Family.lean`), behind `Funktor/ScottishBook41.lean` (Scottish Book entry 41, no `3`-dimensional real normed space contains isometric copies of all `2`-dimensional ones); client files unchanged. In `Analysis/Convex/GaugeNorm.lean` the proof of `exists_norm_sub_le_of_gauge` 35 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `gauge_convexHull_le_iff_mem_smul` | for a finite family `V` with `convexHull (range V)` a neighbourhood of `0` and `r > 0`, `gauge (convexHull (range V)) x ≤ r ↔ x ∈ r • convexHull (range V)` |
| `gauge_convexHull_apply_le_one` | `gauge (convexHull (range V)) (V j) ≤ 1` |
| `LinearMap.injective_of_gauge_le_gauge` | a linear map `T` with `gauge P x ≤ gauge Q (T x)`, `P` a bounded neighbourhood of `0`, is injective |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 265 (preparation): atomicity of `ℓ²`-splittings split into lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/L2Splitting/Approx.lean` (through `Basepoint`, `Restrict` and `Cancellation` used by `Funktor/ScottishBook77Compact.lean`, Scottish Book Problem 77 (b) for compact spaces); client files unchanged. In `Topology/MetricSpace/L2Splitting/Atomic.lean` the proof of `Metric.L2Splitting.instIsAtomic` 34 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_seq_forall_lt_of_forall_list` | dependent choice along finite lists: if every finite list in `P` extends by some `a ∈ P` with `R a b` for all members `b`, there is a sequence in `P` with `R (x n) (x m)` for `m < n` |
| `exists_lt_dist_lt_of_compactSpace` | every sequence in a compact (pseudo)metric space has terms `x m`, `x n`, `m < n`, at distance less than any `ε > 0` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 266 (preparation): derived sets of open traces split into lemmas (2026-11-24, not sent)

Clients: `Funktor/Open/P58/Absorb.lean` (with `Funktor/Open/P58/LimitRank.lean`, Scottish Book Problem 58); client files unchanged. In `Topology/CantorBendixson.lean` the proof of `CantorBendixson.iteratedDerivedSet_inter_of_isOpen` 34 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `accPt_principal_inter_iff_of_mem_nhds` | for a neighbourhood `U` of `x`, `x` is an accumulation point of `s ∩ U` iff it is one of `s` |
| `relDerivedSet_inter_of_isOpen` | for open `U`, the relative derived set of `t ∩ U` is the relative derived set of `t` intersected with `U` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 267 (preparation): the greedy step of the Dvoretzky–Rogers lemma split into lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook122.lean` (Scottish Book Problem 122); client files unchanged. In `Analysis/Normed/DvoretzkyRogers.lean` the proof of `DvoretzkyRogers.exists_vectors` 34 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Orthonormal.snoc` | appending a unit vector orthogonal to an orthonormal family `u : Fin k → F` gives an orthonormal family `Fin.snoc u z` |
| `DvoretzkyRogers.exists_orthonormal_fin_of_forall_exists` | if every orthonormal `u : Fin k → F`, `k < m`, is orthogonal to a unit vector satisfying `P`, some orthonormal `u : Fin m → F` consists of vectors satisfying `P` |
| `DvoretzkyRogers.norm_sum_smul_map_le_of_orthonormal` | an operator `T` with `‖T‖ ≤ 1` and an orthonormal `u` satisfy `‖∑ aᵢ T uᵢ‖ ≤ (∑ aᵢ²)^{1/2}` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 26 declarations.

## PR 268 (preparation): metric midpoints under local isometries (2026-11-24, not sent)

Clients: `Funktor/ScottishBook155Separable.lean` (Problem 155); client files unchanged. In `Analysis/Normed/Affine/LocalIsometry.lean` the proof of `LocalIsometry.map_midpoint_of_isometricOn_ball` 34 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalIsometry.midSet_subset_ball` | in a metric space, `midSet a b ⊆ ball c R` whenever `dist a c + dist a b / 2 < R` |
| `LocalIsometry.IsometricOn.image_midSet_eq` | if `h` is isometric on `D`, `a, b ∈ D`, `midSet a b ⊆ D` and `midSet (h a) (h b) ⊆ h '' D`, then `h '' midSet a b = midSet (h a) (h b)` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 52 declarations.

## PR 269 (preparation): bounds for the orthogonal correction map (2026-11-24, not sent)

Clients: `Funktor/ScottishBook154.lean` (Problem 154); client files unchanged. In `Analysis/InnerProductSpace/AdaptedOrthogonal.lean` the proof of `AdaptedOrthogonal.exists_small` 34 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `norm_sub_inner_smul_le` | if `‖x‖ ≤ ‖q‖`, then `‖x - ⟪f, x⟫ • z‖ ≤ (1 + ‖f‖ ‖z‖) ‖q‖` |
| `abs_map_sub_inner_smul_sub_le` | if `‖x‖ ≤ ‖q‖` and `\|ℓ x - ℓ q\| ≤ C ‖q‖`, then `\|ℓ (x - ⟪f, x⟫ • z) - ℓ q\| ≤ (C + ‖f‖ \|ℓ z\|) ‖q‖` |
| `Submodule.norm_sub_starProjection_le` | `‖q - K.starProjection q‖ ≤ ‖q‖` |
| `Submodule.exists_abs_map_starProjection_le` | for finite-dimensional `W` and linear `ℓ`, `\|ℓ (W.starProjection q)\| ≤ C ‖q‖` for some `C` |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 38 declarations.

## PR 270 (preparation): induction for walks through a connected finite set (2026-11-24, not sent)

Clients: `Funktor/ScottishBook93.lean` (Problem 93); client files unchanged. In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `LipschitzCurve.exists_walk` 34 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LipschitzCurve.image_range_subset_of_mem` | a walk `w 0, …, w n` with all points in `W` has `(range (n + 1)).image w ⊆ W` |
| `LipschitzCurve.exists_walk_eq_or_le_card` | for every `k`, a walk in `W` with steps `< δ` and at most `2 (m - 1)` steps (`m` visited points) that visits all of `W` or at least `k + 1` points |

Build and axioms as for PR 259; `#lint` on a copy of the file: 0 errors in 31 declarations.

## PR 271 (preparation): the central-quotient step for three homomorphisms (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean`, through it `Funktor/Open/P45/Three.lean` (Problem 45); client files unchanged. In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.upperCentralSeries_eq_top_of_eventually_aux` 34 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MonoidHom.range_comp_sup_range_comp_sup_range_comp_eq_top` | if the ranges of `a`, `b`, `c` generate `H` and `f : H →* L` is surjective, the ranges of `f ∘ a`, `f ∘ b`, `f ∘ c` generate `L` |
| `MonoidHom.eventually_comp_mul_mul_eq_one` | `a x * b x * c x = 1` for `l`-many `x` survives composition with a homomorphism `f` |
| `MonoidHom.mem_center_of_commutatorElement_mem_ker` | if the ranges generate `K`, the product is `1` on a large set and every `⁅g, x⁆` is killed by `a`, `b`, `c`, then `a g`, `b g`, `c g` are central in `K` |
| `MonoidHom.lowerCentralSeries_le_ker_comp_mk'_center` | under the same hypotheses, if `a`, `b`, `c` kill `lowerCentralSeries (m + 1)`, their composites with `K → K ⧸ center K` kill `lowerCentralSeries m` |

Build `--wfail` of the module and its clients (one build for PRs 271–282: the 12 changed modules and every module of the repository that imports them, 41 modules, 9250 jobs, 0 warnings; client axioms: all 154 theorems of the 17 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 51 declarations.

## PR 272 (preparation): Baire category step for Szlenk derivations (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkLp.lean` and `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkContinuousMap.lean`, through them `Funktor/ScottishBook49i.lean` and `Funktor/ScottishBook49iii.lean` (Problem 49); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.exists_mem_notMem_derivation` 34 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `WeakDual.Szlenk.notMem_derivation_of_forall_norm_sub_le` | a point with a neighbourhood `U` such that any two points of `A ∩ U` are at norm distance `≤ ε` is not in `derivation ε A` |
| `IsCompact.exists_isOpen_nonempty_inter_subset` | Baire: if a nonempty compact subset `A` of a Hausdorff space is covered by countably many closed sets `C n`, some `C n` contains a nonempty relatively open `A ∩ U` |
| `WeakDual.Szlenk.iUnion_preimage_closedBall_denseSeq_eq_univ` | for a separable dual and `r > 0`, the weak-* preimages of the norm balls `closedBall (denseSeq n) r` cover the weak-* dual |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 52 declarations.

## PR 273 (preparation): open and closed agreement sets in Mori's theorem (2026-11-24, not sent)

Clients: `Funktor/ScottishBook155Separable.lean` (Problem 155); client files unchanged. In `Analysis/Normed/Affine/LocalIsometry.lean` the proof of `LocalIsometry.eq_affine_of_eqOn_ball` 34 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LocalIsometry.isOpen_setOf_exists_eqOn_ball` | for any two maps on a metric space, the set of points near which they agree is open |
| `LocalIsometry.eqOn_of_eqOn_isometryEquiv` | if `g` is isometric on `D ⊇ ball z ε` and agrees with an isometric bijection `A : E ≃ᵢ Y` on a ball around `q` with `dist q z < ε / 4`, then `g = A` on `ball z (ε / 4)` |
| `LocalIsometry.isClosed_setOf_exists_eqOn_ball` | if `g` is isometric on a ball around every point, the set of points near which `g` agrees with an isometric bijection `A` is closed |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 55 declarations.

## PR 274 (preparation): the sphere without two antipodal points as the normalized complement of a line (2026-11-24, not sent)

Clients: Problems 46, 123 and 135 (`Funktor/ScottishBook46.lean`, `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook135.lean`); client files unchanged. In `Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.isPreconnected_W` 33 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `SphereLift.isPreconnected_preimage_val_image_nrm` | the normalizations `v / ‖v‖` of a preconnected set avoiding `0`, viewed in the unit sphere, form a preconnected set |
| `SphereLift.Sph.eq_or_eq_anti_of_mem_span` | a point of the unit sphere on the line `ℝ q` through a point `q` of the sphere is `q` or `-q` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 49 declarations.

## PR 275 (preparation): undoing the push and the integer translation in the simplicity of lifts (2026-11-24, not sent)

Clients: `Topology/Homeomorph/Circle/Simple.lean` and through it Problem 29 (`Funktor/ScottishBook29Circle.lean`); client files unchanged. In `Topology/Homeomorph/Circle/Main.lean` the proof of `HomeoCircle.MainL.main` 33 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.MainL.addRight_neg_mul_inv_mul_apply` | if `b m = h x`, then `b⁻¹ * h` followed by the translation by `-m` sends `x` to `0` |
| `HomeoCircle.MainL.mul_addRight_eq` | for lifts `b, h ∈ L` and `m : ℤ`, `h * T_m = b * (T_m * (b⁻¹ * h))`, since integer translations commute with lifts |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 276 (preparation): Arzelà–Ascoli nets for indexed families (2026-11-24, not sent)

Clients: Problem 159 (Mazur's addendum, `Funktor/ScottishBook159.lean`); client file unchanged. In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `EquicontinuousOn.exists_finite_net_Icc` 33 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TotallyBounded.exists_fin_dist_lt` | a family `F : ι → α` with totally bounded range has, for every `η > 0`, a finite `η`-net `F (G k)`, `k : Fin K` |
| `BoundedContinuousFunction.totallyBounded_range_of_equicontinuous` | a uniformly bounded equicontinuous family of bounded continuous real functions on a compact space has totally bounded range |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 277 (preparation): total boundedness of bounded functions on a discrete space split into lemmas (2026-11-24, not sent)

Clients: `Funktor/ScottishBook26.lean` (Scottish Book Problem 26, Montel variant); client files unchanged. In `Topology/ContinuousMap/Bounded/TotallyBounded.lean` the proof of `BoundedContinuousFunction.totallyBounded_of_forall_finset` 33 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoundedContinuousFunction.extendByZero` | the bounded function on a discrete space `ι` extending `g : F → E` (`F : Finset ι`) by zero |
| `BoundedContinuousFunction.extendByZero_apply` | `extendByZero F g x = g x` for `x ∈ F` and `0` otherwise (`@[simp]`) |
| `BoundedContinuousFunction.dist_extendByZero_le` | if `‖f x‖ ≤ δ` outside `F` and `dist (f|_F) g ≤ δ`, then `dist f (extendByZero F g) ≤ δ` |
| `BoundedContinuousFunction.totallyBounded_image_restrict_finset` | totally bounded pointwise images of `s ⊆ ι →ᵇ E` give a totally bounded set of restrictions to a finite set `F` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 278 (preparation): descent of a monic factorization to a finite extension split into lemmas (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Pencil.lean`, through it `Bertini/AffinePencil.lean`, `Bertini/Chart.lean`, `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 over `ℂ` and over `ℝ` (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Absolute.lean` the proof of `Bertini.exists_finiteDimensional_monic_factors` 33 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.lifts_map_of_coeffs_subset` | a polynomial over `Ω[x']` whose coefficients have all their coefficients in an intermediate field `K` lifts to `K[x']` |
| `Bertini.exists_monic_lift_of_coeffs_subset` | such a polynomial, if monic, is the image of a monic polynomial over `K[x']` of the same degree |
| `Bertini.map_map_algebraMap_intermediateField` | mapping `G` over `k[x']` to `K[x']` and then to `Ω[x']` equals mapping it to `Ω[x']` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 279 (preparation): the small-part power integral split at `t = s` (2026-11-24, not sent)

Clients: `MeasureTheory/Function/NonlinearInterpolation/Basic.lean`, through it `NonlinearInterpolation/Lipschitz.lean` and Problem 87 (`Funktor/ScottishBook87.lean`, nonlinear interpolation); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Calc.lean` the proof of `MeasureTheory.NonlinearInterpolation.Calc.lintegral_small` 33 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.Calc.lintegral_Ioc_min_rpow` | for `s ≥ 0`, `g > 0`: `∫_{0 < t ≤ s} min(s, t)^a t^(-a) t^(g-1) dt = s^g / g` |
| `MeasureTheory.NonlinearInterpolation.Calc.lintegral_Ioi_min_rpow` | for `s > 0`, `g < a`: `∫_{t > s} min(s, t)^a t^(-a) t^(g-1) dt = s^g / (a - g)` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 280 (preparation): next-fit placement lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Geometry/BoxPacking/Cubes.lean` and through it `Funktor/ScottishBook10_1.lean` (Scottish Book entry 10.1, a sack for the potatoes: packing convex bodies of bounded size and total volume into one cube); client files unchanged. In `Geometry/BoxPacking/NextFit.lean` the proof of `BoxPacking.exists_nextFit` 33 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoxPacking.nextFitState_succ_snd_sub_mem` | after next fit places item `n`, its interval `[fill - h n, fill)` lies in the bin `[0, 2s]` |
| `BoxPacking.nextFitState_succ_snd_le_of_lt` | if items `m < n` land in the same bin, item `m` ends before item `n` starts |
| `BoxPacking.disjoint_Ico_of_forall_lt` | intervals `[a m, b m)` with equal labels `f m = f n`, each earlier one ending before each later one starts, are pairwise disjoint (any linear index order, any preorder) |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 281 (preparation): bounds behind Martin's inequality on the unit ball (2026-11-24, not sent)

Clients: Problem 73 (`Funktor/ScottishBook73.lean`, Martin's bound `nⁿ / n! · M` for symmetric multilinear maps); client files unchanged. In `Analysis/Normed/Module/Multilinear/Polarization.lean` the proof of `ContinuousMultilinearMap.norm_apply_le_of_norm_le_one` 33 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousMultilinearMap.nonneg_of_forall_norm_apply_diag_le` | for `n ≥ 1`, a bound `M` of `‖F (x, …, x)‖` on the unit ball is nonnegative |
| `ContinuousMultilinearMap.norm_sum_boolSign_smul_le` | a signed sum `Σ ±uⱼ` of `n` vectors of the unit ball has norm at most `n` |
| `ContinuousMultilinearMap.norm_sum_boolSign_smul_apply_diag_le` | if `‖F (x, …, x)‖ ≤ M` on the unit ball, the left side `Σ_ε ε₁ ⋯ εₙ F(Σ εⱼ uⱼ, …)` of the polarization identity at `u` in the unit ball has norm at most `2ⁿ · M · nⁿ` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 282 (preparation): dominated convergence step for the operator into ℓ² (2026-11-24, not sent)

Clients: Problem 89, second question, separable spaces (`Funktor/ScottishBook89OtherSpaces.lean`); client files unchanged. In `Analysis/Normed/Lp/SeparableToL2.lean` the proof of `StrongDual.tendsto_toLp2` 33 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `lp.norm_rpow_two_eq_tsum` | in `ℓ²` (any index type and fibres), `‖v‖ ^ 2 = Σ' k, ‖v k‖ ^ 2` |
| `tendsto_zero_of_tendsto_norm_rpow_two` | in a seminormed group, `‖f n‖ ^ 2 → 0` along any filter implies `f n → 0` |
| `StrongDual.norm_toLp2_apply_rpow_two_le` | for `‖x‖ ≤ 1`, the `k`-th coordinate of `toLp2 g hg x` satisfies `‖·‖ ^ 2 ≤ (1/4)ᵏ` |
| `StrongDual.tendsto_toLp2_apply_rpow_two` | if `g k (u n) → 0` along a filter, then `‖toLp2 g hg (u n) k‖ ^ 2 → 0` |

Build and axioms as for PR 271; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 283 (preparation): Gluing circle lifts from lemmas on lifts and open covers (2026-11-24, not sent)

Clients: `Funktor.ScottishBook46`, `Funktor.ScottishBook123`, `Funktor.ScottishBook135` (Problems 46, 123 and 135 of the Scottish Book); client files unchanged. In `Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.exists_lift_of_isOpen_union` 33 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `SphereLift.sub_eq_sub_of_exp_eq` | two continuous lifts through `Circle.exp` of the same map on a preconnected set differ by a constant there |
| `SphereLift.continuous_piecewise_of_isOpen` | if `X = U ∪ V` with `U`, `V` open and `g₁`, `g₂` continuous on `U`, `V` agree on `U ∩ V`, then `U.piecewise g₁ g₂` is continuous |

Build `--wfail` of the module and its clients (one build for PRs 283–294: the 12 changed modules and every module of the repository that imports them, 24 modules, 9262 jobs, 0 warnings; client axioms: all 164 theorems of the 12 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 51 declarations.

## PR 284 (preparation): Weyl's criterion on the torus from closure properties of good functions (2026-11-24, not sent)

Clients: `Funktor.ScottishBook152` (Problem 152 of the Scottish Book, lattice points in a moving disc); client files unchanged. In `Analysis/Fourier/WeylTorus.lean` the proof of `TorusWeyl.tendsto_avg` 33 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TorusWeyl.zero_mem_good` | the zero function is good (averages converge to the integral) along every sequence |
| `TorusWeyl.add_mem_good` | the sum of two good functions is good |
| `TorusWeyl.smul_mem_good` | a complex multiple of a good function is good |
| `TorusWeyl.closure_charAlg` | the span of the characters is dense in `C(𝕋 × 𝕋, ℂ)` (Stone–Weierstrass) |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 285 (preparation): Hankel form bound from a trilinear Cauchy–Schwarz estimate (2026-11-24, not sent)

Clients: `Funktor.ScottishBook88` (Problem 88 of the Scottish Book); client files unchanged. In `Analysis/Fourier/DiscreteHankel.lean` the proof of `IsPrimitiveRoot.abs_hankel_le` 33 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.norm_sum_mul_mul_le` | if `‖A t‖ ≤ B` on `s`, then `‖∑_{t ∈ s} A_t U_t V_t‖ ≤ B ‖U‖₂ ‖V‖₂` (triangle and Cauchy–Schwarz inequalities) |
| `IsPrimitiveRoot.sqrt_sum_norm_dft_sq` | `√(∑_{t<L} ‖∑_{m<M} u_m ω^{tm}‖²) = √L ‖u‖₂` for `M ≤ L` (square root of discrete Parseval) |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 286 (preparation): finite-range lower bounds for the next radius in the countable embedding (2026-11-24, not sent)

Clients: `Funktor/Open/P58/NotScattered.lean` (Scottish Book Problem 58, in a triple `A p B p C` with `B` countable the set `C` is scattered); client files unchanged. In `Topology/MetricSpace/CountableEmbedding.lean` the proof of `Real.CountableEmbedding.exists_radSpec` 32 → 3 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.CountableEmbedding.exists_pos_le_of_finite_range` | a positive real function with finite range is bounded below by a positive number |
| `Real.CountableEmbedding.exists_pos_le_dist_of_finite_range` | the distinct values of a map with finite range to a metric space are at distance at least some `ε > 0` from each other |
| `Real.CountableEmbedding.exists_radSpec_of_finite_range` | if the pairs `(F' x, F x)` take finitely many values and `dist (F' x) (F x) < r` with `r > 0`, some radius `ρ` satisfies `RadSpec F' F r ρ` |
| `Real.CountableEmbedding.finite_range_apx_succ_prod` | under the invariant of level `n`, the pairs of values of the maps of levels `n + 1` and `n` take finitely many values (they depend only on the sides of the first `n + 1` cut points) |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 52 declarations.

## PR 287 (preparation): equicontinuity from finite uniform approximation by continuous functions (2026-11-24, not sent)

Clients: `Funktor/ScottishBook159.lean` (Scottish Book Problem 159, no universal power series with bounded index, and Mazur's criterion); client files unchanged. In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `equicontinuousOn_of_exists_powerSeries_partialSums` 32 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `equicontinuousWithinAt_of_forall_exists_fin_dist_lt` | a family of functions to a pseudometric space which, for every `ε > 0`, is uniformly `ε`-close on `S` to finitely many functions continuous within `S` at `x₀ ∈ S` is equicontinuous within `S` at `x₀` |
| `equicontinuousOn_of_forall_exists_fin_dist_lt` | the same with functions continuous on `S` gives equicontinuity on `S` |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 288 (preparation): continuity on a comeagre set from preimages agreeing with open sets (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean` (through it `ThreeHomomorphisms.lean`, `NilpotentByCountable.lean` and `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Three.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`: Scottish Book Problem 45); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `exists_mem_residual_continuousOn_of_mk_le_continuum` 32 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_isOpen_forall_mem_preimage_iff_of_pairwise_disjoint` | in a complete metric space with `#X ≤ 𝔠`, if preimages of open sets under `f` have the Baire property, the preimages of a pairwise disjoint family of open sets agree with a family of open sets off a single meagre set |
| `continuousOn_of_forall_mem_preimage_iff_isOpen` | if `V m k` are covers of a pseudometric space with uniformly vanishing mesh as `m` grows and on `C` each `f ⁻¹' V m k` agrees with an open set, then `f` is continuous on `C` |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 289 (preparation): finitely many point masses via disjoint singletons (2026-11-24, not sent)

Clients: Problem 10 (`Funktor/ScottishBook10.lean`, Banach–Mazur: sequentially continuous linear functionals on `ℝ^H`, `H` countable, are finite combinations of evaluations); client files unchanged. In `Topology/Algebra/Module/SeqContinuousPi.lean` the proof of `LinearMap.finite_setOf_apply_single_ne_zero` 32 → 6 lines; the statement is unchanged; the module docstring names the new lemmas. `LinearMap.not_forall_apply_indicator_ne_zero` moves above it (statement and proof unchanged), so the weighted series `∑ₖ (k + 1) / g (e_{tₖ}) • e_{tₖ}` is replaced by its case `Pₖ = {tₖ}`.

| Declaration | Content |
|---|---|
| `Function.Injective.pairwise_disjoint_singleton` | the singletons `{f i}` of an injective family are pairwise disjoint |
| `LinearMap.not_forall_apply_single_ne_zero` | for sequentially continuous `g` and injective `tₖ`, the values `g (e_{tₖ})` are not all nonzero |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 42 declarations.

## PR 290 (preparation): three homomorphisms into a discrete group, twisted local constancy (2026-11-24, not sent)

Clients: `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45 for three homomorphisms of a complete metric group with small open normal subgroups); client files unchanged. In `Topology/Algebra/Group/ThreeHomomorphisms.lean` the proof of `MonoidHom.eventually_mul_mul_eq_of_residual` 32 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MonoidHom.eventually_twist_mul_mul_eq_iff` | the triple twisted at `x₀` is eventually constant along `r * y` iff the triple is eventually constant along `x₀ * r * y` (any filter) |
| `MonoidHom.eventually_nhds_one_mul_mul_eq_of_residual` | a product locally constant relative to a comeagre `R` is locally constant in the whole group at every point of `R` |
| `MonoidHom.exists_subgroup_isNilpotent_of_residual` | at a point `r` of `R` there are an open normal `Q` and a nilpotent `E` containing the images of `Q` under the second and third twisted homomorphisms |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 291 (preparation): real reduction to three variables by chaining reductions (2026-11-24, not sent)

Clients: `Funktor/Open/P20_1/RealMain.lean` (Scottish Book Problem 20.1 over `ℝ`: `k_n = 3` for `n ≥ 3`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/RealStep.lean` the proof of `Bertini.exists_real_linear_to_three` 32 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.irreducible_cplx_rename` | renaming variables along an equivalence preserves irreducibility of `a + i b` |
| `Bertini.exists_real_linear_of_equiv` | renaming along an equivalence is a real linear homomorphism keeping `a + i b` irreducible and `a`, `b` independent |
| `Bertini.exists_real_linear_comp` | such reductions compose: a reduction of `a`, `b` followed by a reduction of every admissible pair is a reduction of `a`, `b` |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 292 (preparation): absolute irreducibility of the pencil fibre via the function field degree (2026-11-24, not sent)

Clients: `RingTheory/MvPolynomial/Bertini/Chart.lean`, through it `Bertini/Upper.lean`, `Bertini/RealStep.lean` and Problem 20.1 (`Funktor/Open/P20_1/Main.lean`, `Funktor/Open/P20_1/RealMain.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/AffinePencil.lean` the proof of `Bertini.irreducible_substHom_algebraicClosure` 32 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.finrank_funField` | the function field `Q[y]/(g)` of a monic `g` over `K[x_i]` has degree `deg_y g` over the fraction field `Q` |
| `Bertini.eval₂_root_map_substHom` | the root `y` of `g` in its function field is a root of the fibre `g(z, s₂, (s₁ + c s₂) - c s₂, y)` over `K(s₁ + c s₂)`, mapped into `Q` along `evQ` |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 35 declarations.

## PR 293 (preparation): sublevel sets of the distribution function in the probability integral transform (2026-11-24, not sent)

Clients: `Probability/CantorDistribution.lean` (through it `Probability/CantorDistribution/SelfSimilar.lean`, `Funktor/ScottishBook185.lean` and `Funktor/Open/P185/Main.lean`, Scottish Book Problem 185 (Saks)) and `Funktor/ScottishBook191Separable.lean` (the separable case of Scottish Book Problem 191); client files unchanged. In `Probability/CDF/IntegralTransform.lean` the proof of `ProbabilityTheory.map_cdf_eq_of_continuous` 32 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ProbabilityTheory.cdf_preimage_Iic_of_neg` | for `t < 0` no point satisfies `cdf ρ y ≤ t` |
| `ProbabilityTheory.cdf_preimage_Iic_of_one_le` | for `1 ≤ t` every point satisfies `cdf ρ y ≤ t` |
| `ProbabilityTheory.measure_cdf_preimage_Iic` | for a continuous `cdf ρ` and `t ∈ [0, 1)` the sublevel set `{y | cdf ρ y ≤ t}` has `ρ`-measure `t` |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 294 (preparation): the off-`S` part of a signed atom as an intersection (2026-11-24, not sent)

Clients: `Funktor/P13/Rudin.lean` (through it `Funktor/ScottishBook13CH.lean`, Problem 13, nontrivial automorphism of `P(ℕ)/fin` under CH); client files unchanged. In `Order/BooleanAlgebra/PowersetNatModFinite.lean` the proof of `PowersetNatModFinite.atomOff_eq` 32 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `PowersetNatModFinite.mem_atomOff_iff` | `n ∈ atomOff S l z` iff `n ∈ z` when some entry of `l` outside `S` has sign `true` and `n ∉ z` when some entry outside `S` has sign `false` |
| `PowersetNatModFinite.atomOff_eq_ite_inter_ite` | `atomOff S l z` is `(z or univ) ∩ (zᶜ or univ)`, according to whether entries outside `S` with sign `true`, resp. `false`, occur |

Build and axioms as for PR 283; `#lint` on a copy of the file: 0 errors in 72 declarations.

## PR 295 (preparation): split the separated-multiples proof (2026-11-24, not sent)

Clients: `Funktor/Open/P56/Strong.lean` (Scottish Book Problem 56); client files unchanged. In `NumberTheory/DiophantineApproximation/Separated.lean` the proof of `Irrational.exists_nat_half_le_abs_sub_mul_le` 32 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Irrational.exists_nat_nat_abs_mul_sub_pos_le` | for irrational `r > 0` and `δ ∈ (0, 1]` there are natural `j`, `k > 0` with `0 < \|k r - j\| ≤ δ` |
| `abs_natCast_mul_sub_natCast_mul_mul` | `\|J j - (J k) r\| = J \|k r - j\|` for natural `J`, `j`, `k` |

Build `--wfail` of the module and its clients (one build for PRs 295–316: the 22 changed modules and every module of the repository that imports them, 41 modules, 9266 jobs, 0 warnings; client axioms: all 178 theorems of the 19 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 5 declarations.

## PR 296 (preparation): split the choice of null-wall cuts (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/OxtobyUlam/Phase.lean` (through `Construct`, `Compare` and `Euclid`: `Funktor/ScottishBook170Main.lean`, `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean`, Scottish Book Problems 170 and 139); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Step.lean` the proof of `OxtobyUlam.Valid.exists_succ_null_walls` 32 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.exists_update_of_length_eq` | if every word of length `K` admits a value with property `P`, a function on words can be redefined on length `K` to satisfy `P` there and unchanged elsewhere |
| `OxtobyUlam.Valid.succ_of_agree` | cuts agreeing with valid cuts below level `K` and lying in the middle third at level `K` are valid up to level `K + 1` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 297 (preparation): split the continuity of the half-space measure (2026-11-24, not sent)

Clients: `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123); client files unchanged. In `MeasureTheory/Measure/HamSandwich.lean` the proof of `MeasureTheory.continuousAt_halfSpaceMeasure` 32 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.Measure.ae_inner_ne` | for an additive Haar measure, almost every `x` satisfies `⟪v, x⟫ ≠ c` when `v ≠ 0` or `c ≠ 0` |
| `Set.norm_indicator_one_inter_le` | `‖1_{s ∩ t}(x)‖ ≤ 1_s(x)` |
| `MeasureTheory.continuousAt_indicator_inter_setOf_inner_lt` | for `⟪v, x⟫ ≠ c`, `p ↦ 1_{A ∩ {⟪p.1, ·⟫ < p.2}}(x)` is locally constant, hence continuous, at `(v, c)` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 298 (preparation): split the proof of `MeasurableSet.of_countable_sections_right` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook99.lean` (Scottish Book Problem 99); client files unchanged. In `MeasureTheory/MeasurableSpace/Rao.lean` the proof of `MeasurableSet.of_countable_sections_right` 32 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.exists_forall_eq_range_of_countable` | a family of countable sets in a nonempty type has a simultaneous enumeration: each nonempty `t i` is the range of some `e i : ℕ → β` |
| `Set.exists_eq_iUnion_graph_of_countable_sections` | a subset of `α × β` with countable sections `{y \| (x, y) ∈ s}` is a countable union of graphs of maps `α → β` restricted to the set of `x` with nonempty section |
| `MeasurableSet.graph_inter_prod_univ_of_discrete` | over a discrete `α` and with measurable diagonal in `β`, the graph of any `f : α → β` cut down to `D ×ˢ univ` is measurable |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 7 declarations.

## PR 299 (preparation): split the proof of `integral_eq_integral_haarMeasure_of_stationary` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook116.lean` (Scottish Book Problem 116, Schreier and Ulam); client files unchanged. In `MeasureTheory/Group/StationaryMeasure.lean` the proof of `MeasureTheory.integral_eq_integral_haarMeasure_of_stationary` 32 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.continuous_integral_comp_mul_right` | on a compact, locally compact, first countable topological magma, `g ↦ ∫ x, u (x * g) ∂ν` is continuous for continuous `u` and finite `ν` |
| `MeasureTheory.integral_comp_mul_right_eq_sum_of_stationary` | for a stationary `ν`, `∫ x, u (x * g) ∂ν = ∑ i, w i * ∫ x, u (x * (a i * g)) ∂ν` (mean value property of the translate average) |
| `MeasureTheory.integral_integral_comp_mul_right` | Fubini: for finite left-invariant `μ` and probability `ν`, `∫ g, ∫ x, u (x * g) ∂ν ∂μ = ∫ x, u x ∂μ` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 300 (preparation): split the proof of `MeasureTheory.mk_analyticSet_le` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook168.lean` (Scottish Book Problem 168); client files unchanged. In `MeasureTheory/Constructions/Polish/CardAnalytic.lean` the proof of `MeasureTheory.mk_analyticSet_le` 32 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Dense.mk_continuous_le` | for `D` dense in `X` and `α` Hausdorff, `#{f : X → α // Continuous f} ≤ #(D → α)` |
| `MeasureTheory.mk_analyticSet_le_mk_option_continuous` | `#{s : Set α // AnalyticSet s} ≤ #(Option {f : (ℕ → ℕ) → α // Continuous f})` (an analytic set is empty or a continuous image of `ℕ^ℕ`) |
| `Cardinal.mk_arrow_le_continuum` | for countable `D` and `#α ≤ 𝔠`, `#(D → α) ≤ 𝔠` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 4 declarations.

## PR 301 (preparation): permutations of ℕ from prefix chains of lists in Mathlib-style steps (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/LevySteinitz.lean` (behind `Funktor/ScottishBook106FiniteDim.lean`, Scottish Book Problem 106 in finite dimensions, Lévy–Steinitz) and `Funktor/P28/Greedy.lean` (Scottish Book Problem 28, rearrangements of `C₁`-summable series); client files unchanged. In `Logic/Equiv/PrefixChain.lean` the proof of `Equiv.Perm.exists_of_prefix_chain` 32 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Equiv.Perm.isPrefix_of_prefix_chain` | in a chain of lists, each a prefix of the next, `l n` is a prefix of `l m` for `n ≤ m` |
| `Equiv.Perm.getElem_eq_of_prefix_chain` | in such a chain any two lists with a `j`-th entry agree there |
| `Equiv.Perm.bijective_of_prefix_chain` | a map `ℕ → ℕ` agreeing with every list of a chain without duplicates, the `n`-th list containing every `k < n`, is bijective |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 302 (preparation): the height of the stacked slabs from a geometric series bound (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10_1.lean` (Scottish Book entry 10.1, the sack of potatoes theorem); client files unchanged. In `Geometry/BoxPacking/Cubes.lean` the proof of `BoxPacking.tsum_layers_le` 32 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoxPacking.tsum_ofReal_le_mul_add_two_mul` | if `a j ≤ c W j + d 2⁻ʲ` with `c, d ≥ 0`, `W ≥ 0` and `∑ W ≤ V` in `ℝ≥0∞`, then `∑ a ≤ c V + 2 d` in `ℝ≥0∞` |
| `BoxPacking.mul_mul_inv_two_pow_le` | `n ≤ A (2ʲ⁺¹ / s) W + B + 1` with `s > 0` gives `n · s 2⁻ʲ ≤ 2 A W + (B + 1) s 2⁻ʲ` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 303 (preparation): strong Cesàro convergence from statistical convergence by splitting at a threshold (2026-11-24, not sent)

Clients: `Funktor/P5/Statistical.lean` (Scottish Book Problem 5, asymptotic convergence and strong Cesàro means); client files unchanged. In `Data/Set/DensityConvergence.lean` the proof of `Nat.tendsto_cesaro_of_hasDensity_zero` 32 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.sum_range_le_mul_add_mul_card` | if `f k ≤ C` and `δ ≥ 0`, then `∑_{k<n} f k ≤ n δ + C · #{k < n ∣ δ ≤ f k}` |
| `Nat.mul_lt_mul_of_div_lt_div_add_one` | `c / n < δ / (C + 1)` with `C, c ≥ 0`, `n > 0` gives `C c < n δ` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 304 (preparation): the antipodal neighbour of a happy boundary simplex (2026-11-24, not sent)

Clients: `Topology/BorsukUlam.lean`, through it `MeasureTheory/Measure/HamSandwich.lean` and Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`); client files unchanged. In `Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.card_ant` 32 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.image_lab_image_neg` | for a labelling antipodal on the boundary and a simplex in an outer facet of the grid, the labels of `-σ` are the flipped labels of `σ` |
| `Tucker.image_neg_mem_happy` | the negation of a happy simplex lying in an outer facet of the grid is happy |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 41 declarations.

## PR 305 (preparation): one task at a time for functional labellings (2026-11-24, not sent)

Clients: `Funktor/ScottishBook47.lean` and `Funktor/ScottishBook47Four.lean` (Problem 47, products of axial permutations of `ℕ × ℕ`, and its variant `four`); client files unchanged. In `Combinatorics/BackAndForth.lean` the proof of `BackAndForth.exists_spread_labelling` 32 → 13 lines; the statement is unchanged; the module docstring names the new lemmas. The proof of `BackAndForth.exists_bijective_labelling_avoid` (statement unchanged) now also uses `exists_mem_of_task`, and `exists_spread_labelling` reuses `exists_label_of_chain`.

| Declaration | Content |
|---|---|
| `BackAndForth.exists_mem_of_task` | a sequence of finite sets of pairs meeting the tasks for a surjection `e : ℕ → X` labels every point at some stage |
| `BackAndForth.step_point_isFunc` | a functional finite set of pairs extends to a functional one labelling a given point |
| `BackAndForth.exists_isFunc_task` | a functional finite set of pairs extends to a functional one meeting the `n`-th task, when all classes of `p` and `q` are infinite |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 306 (preparation): the dominant term of a sum of powers times logarithms (2026-11-24, not sent)

Clients: `Funktor/ScottishBook109.lean` (Problem 109, Kaczmarz–Turowicz: rational expressions are not closed under antiderivatives); client files unchanged. In `Analysis/SpecialFunctions/Log/AlgebraicIndependence.lean` the proof of `LogIndependence.not_eventually_sum_eq_zero` 32 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.exists_max_of_min_image` | a nonempty finite set in a linear order has an element minimising `k` that is the largest of the minimisers of `k` |
| `LogIndependence.sum_pow_sub_mul_mul_inv` | in a field, for `t ≠ 0` and `k₀ ≤ k_j`: `∑ t^(k_j - k₀) w_j L^j / L^js = (∑ t^k_j w_j L^j) · t^(-k₀) L^(-js)` |
| `LogIndependence.tendsto_sum_dominated` | `∑ (x - a)^(k_j - k_js) v_j(x) log(x - a)^j / log(x - a)^js → v_js(a)` as `x → a⁺` for `v_j` continuous at `a` and `js` minimising `k`, largest among the minimisers |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 307 (preparation): the Landau mass bound from a constant lower bound on a short interval (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LandauKernelContDiff.lean` and `Funktor/P14/Polynomial.lean` (through `Funktor/P14/Approx.lean`, Scottish Book Problem 14, Schauder and Mazur: averages against a general kernel); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `LandauKernel.mass_ge` 32 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LandauKernel.three_div_four_le_profile` | Bernoulli: if `t ∈ [-1, 1]` and `N t² ≤ 1/4`, then `3/4 ≤ (1 - t²)ᴺ = profile N t` |
| `LandauKernel.indicator_Icc_const_le_profile` | if `a ≤ 1` and `N a² ≤ 1/4`, the indicator of `[-a, a]` times `3/4` is at most `profile N` |
| `integral_indicator_Icc_neg_const` | for `0 ≤ a`, the integral of the constant `c` over `[-a, a]` is `2 a c` |

Build and axioms as for PR 295; `#lint` on a copy of the file: 0 errors in 34 declarations.

## PR 308 (preparation): finite-rank operators as finite sums of rank-one maps, and the vanishing trace (2026-11-24, not sent)

Clients: `Funktor/Goose/NoAP.lean`, bonus X1 of Problem 153 of the Scottish Book (Mazur; Enflo's theorem with Davie's data); client files unchanged. In `Analysis/Normed/Module/ApproximationProperty.lean` the proof of `ApproximationProperty.tsum_apply_eq_zero_of_finiteDimensional` 32 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousLinearMap.exists_eq_sum_smul_of_finiteDimensional_range` | a continuous linear map `T : X →L[𝕜] Y` of finite rank is `T x = ∑ₖ φₖ(x) uₖ` for finitely many continuous functionals `φₖ` and vectors `uₖ` |
| `ApproximationProperty.hasSum_apply_mul_apply` | for `‖wₚ‖ ≤ B`, `∑ ‖yₚ‖ < ∞` and a functional `φ`, the series `∑ₚ φ(wₚ) yₚ(u)` converges to `φ(∑ₚ yₚ(u) wₚ)` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 309 (preparation): a lift supported in a window is the periodic extension of its restriction (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Short.lean` (through `Circle/Main.lean` and `Circle/Simple.lean`, `Funktor/ScottishBook29Circle.lean`, Scottish Book Problem 29 for the circle); client files unchanged. In `Topology/Homeomorph/Circle/Commutator.lean` the proof of `HomeoCircle.AL.anderson_L` 31 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.AL.apply_left_right_eq_self` | a lift supported in `(c, d) + ℤ`, with `α < c`, `d < β` and `β ≤ α + 1`, fixes `α` and `β` |
| `HomeoCircle.AL.extHom_restr` | a lift fixing `α`, `β` and every point outside `(α, β) + ℤ` is the periodic extension (`extHom`) of its restriction to `(α, β)` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 310 (preparation): enumerating finite nets and serving a family through its nets (2026-11-24, not sent)

Clients: `Funktor/ScottishBook159.lean` (Scottish Book Problem 159, no universal power series with bounded index, and Mazur's criterion); client files unchanged. In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `exists_powerSeries_partialSums_of_equicontinuousOn` 31 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.exists_seq_pair_eq` | finitely many values `g j k`, `k : Fin (K j)`, for every `j : ℕ` form one sequence `t` with `t (Nat.pair j k) = g j k` whose other terms are a default `d`; every term has any property shared by `d` and all `g j k` |
| `forall_exists_le_abs_sub_lt_of_nets` | if `Φ` has a finite `1/(j+1)`-net `g j` on `S` for every `j` and each `g j k` is within `1/(j+1)` of a term `P (n j k)`, then for every `ε > 0` every `f ∈ Φ` is within `ε` on `S` of one of `P 0, …, P N` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 311 (preparation): subadditivity and superadditivity of the positive part of a functional (2026-11-24, not sent)

Clients: `Analysis/Normed/Module/ContinuousMapCountableDual.lean`, used by `Funktor/ScottishBook49iii.lean` (Problem 49 (iii), no universal space for spaces with separable dual); client files unchanged. In `Topology/ContinuousMap/JordanDecomposition.lean` the proof of `ContinuousMap.posSup_add` 31 → 3 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `sub_inf_mem_Icc_of_mem_Icc_add` | Riesz decomposition in a lattice-ordered commutative group: `0 ≤ g ≤ a + b` and `0 ≤ b` give `g - g ⊓ a ∈ [0, b]` |
| `ContinuousMap.posSup_add_le` | `posSup φ (f₁ + f₂) ≤ posSup φ f₁ + posSup φ f₂` on the positive cone |
| `ContinuousMap.add_posSup_le` | `posSup φ f₁ + posSup φ f₂ ≤ posSup φ (f₁ + f₂)` on the positive cone |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 312 (preparation): reduction to closed separable subgroups through countable sets (2026-11-24, not sent)

Clients: `Topology/Algebra/Group/NilpotentByCountable.lean`, `Topology/Algebra/Group/ThreeHomomorphisms.lean` and `Funktor/Open/P45/Baire.lean` (with `Funktor/Open/P45/NilpotentByCountable.lean` and `Funktor/Open/P45/Three.lean` behind the first two: Problem 45, continuity of pointwise products of homomorphisms with the Baire property); client files unchanged. In `Topology/Algebra/Group/BaireProduct.lean` the proof of `continuous_of_baireMeasurable_of_forall_separable_subgroup` 31 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Subgroup.isSeparable_topologicalClosure_closure` | the closure of the subgroup generated by a countable set in a topological group is separable |
| `continuous_of_forall_countable_exists_continuousOn` | a map on a sequential space is continuous if every countable set lies in a set on which the map is continuous |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 313 (preparation): extending a restriction by correcting with bumps (2026-11-24, not sent)

Clients: `Order/Hom/RealSchreier.lean`, through `Topology/Order/UnitIntervalSchreier.lean` used by `Funktor/ScottishBook111.lean` (Problem 111, homeomorphisms of the interval); client files unchanged. In `Order/Hom/PiecewiseAffine.lean` the proof of `OrderIso.exists_supportedOn_eqOn` 31 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OrderIso.exists_supportedOn_eqOn_of_inv_mul` | if `B` is supported on `s` and some automorphism supported on `s` agrees with `B⁻¹ * f` on `I`, then some automorphism supported on `s` agrees with `f` on `I` (any linear order) |
| `OrderIso.exists_supportedOn_Icc_eqOn_of_apply_eq` | an automorphism fixing `c` and `d` agrees on `[c, d]` with an automorphism supported on `[c, d]` (any linear order) |
| `OrderIso.exists_supportedOn_eqOn_of_apply_left_eq` | an automorphism of `ℝ` fixing `c`, with `c < d < b` and `u d < b`, agrees on `[c, d]` with an automorphism supported on `[c, b]` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 40 declarations.

## PR 314 (preparation): triangle inequality through approximants in `L^p` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook87.lean` (Scottish Book Problem 87, Banach, nonlinear interpolation between `L^β` and `L^α`); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of `MeasureTheory.eLpNorm_sub_le_of_forall_approx` 31 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub` | three-point triangle inequality: for `1 ≤ p`, `‖f - h‖_p ≤ ‖f - g‖_p + ‖g - h‖_p` |
| `MeasureTheory.eLpNorm_sub_le_add_two_mul_of_approx` | for `1 ≤ γ`, `‖f - u‖_γ ≤ K ‖x - w‖_γ` and `‖g - u‖_γ ≤ K ‖y - w‖_γ` give `‖f - g‖_γ ≤ K ‖x - y‖_γ + 2K ‖y - w‖_γ` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 9 declarations.

## PR 315 (preparation): split the proof of the Clements–Lindström bound (2026-11-24, not sent)

Clients: `Funktor/ScottishBook118.lean` (Scottish Book Problem 118, Hadamard's bound and the asymptotics of `log Δ(n)`) and `Funktor/P86/Walsh.lean`, used by `Funktor/ScottishBook86.lean` (Scottish Book Problem 86); client files unchanged. In `LinearAlgebra/Matrix/WalshLeading.lean` the proof of `Matrix.three_mul_pow_lt_four_pow_mul_det_walshLeading_sq` 31 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.exists_eq_two_pow_add_of_one_lt` | every `n > 1` is `2 ^ k + j` with `1 ≤ j ≤ 2 ^ k` |
| `Int.three_mul_add_pow_lt_four_pow_mul` | for `0 < M`, `0 < j` and `(3j) ^ j < D`, `(3 (M + j)) ^ (M + j) < 4 ^ (M + j) M ^ M D` (via weighted AM-GM) |
| `Matrix.det_walshLeading_two_pow_add_sq` | for `j ≤ 2 ^ k`, `det (walshLeading (2 ^ k + j)) ^ 2 = (2 ^ k) ^ 2 ^ k · 4 ^ j · det (walshLeading j) ^ 2` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 316 (preparation): split the full case of the Kuhn pseudomanifold lemma (2026-11-24, not sent)

Clients: `Combinatorics/Tucker/Labels.lean`, through `Combinatorics/Tucker/Lemma.lean`, `Topology/BorsukUlam.lean` and `MeasureTheory/Measure/HamSandwich.lean` used by `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Kuhn.lean` the proof of `Tucker.IsKSimplex.card_cofacets_full` 31 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.IsKSimplex.card_filter_lt_eq_of_sz_eq` | two points `u`, `w` of a Kuhn simplex with `S w = S u + k` differ in exactly `k` coordinates |
| `Tucker.IsKSimplex.cofacets_full` | if every box coordinate is spread, the simplex misses only the size `S lo + s` and `u`, `w ∈ σ` have sizes `S lo + s ∓ 1`, the extensions in the box are exactly `u + eᵢ` with `u i < w i` |

Build and axioms as for PR 307; `#lint` on a copy of the file: 0 errors in 65 declarations.

## PR 317 (preparation): Weierstrass approximation in the variable `xⁿ` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook159.lean` (Scottish Book Problem 159, no universal power series with bounded index, and Mazur's criterion); client files unchanged. In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `exists_powerSeries_block_near` 31 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Polynomial.coeff_comp_X_pow_of_coeff_zero_eq_zero` | if `q` has zero constant term, `q.comp (X ^ n)` has no coefficients below `n` (any commutative semiring) |
| `exists_polynomial_near_comp_pow_of_continuousOn` | for `h` continuous on `[0, 1]` and `n ≠ 0`, some polynomial `p` has `\|p (xⁿ) - h x\| < δ` on `[0, 1]` |
| `exists_polynomial_coeff_zero_near_sub_comp_pow` | the same with `p` of zero constant term approximating `h x - h 0` |

Build `--wfail` of the module and its clients (one build for PRs 317–356: the 40 changed modules and every module of the repository that imports them, 66 modules, 9288 jobs, 0 warnings; client axioms: all 206 theorems of the 26 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 318 (preparation): count the neighbours of a happy simplex by size (2026-11-24, not sent)

Clients: `Topology/BorsukUlam.lean`, through it `MeasureTheory/Measure/HamSandwich.lean` and Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`, the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.card_adj` 31 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.card_filter_or_or` | for predicates `p`, `q`, `r` pairwise exclusive on `s`, `#(s.filter (p ∨ q ∨ r)) = #(s.filter p) + #(s.filter q) + #(s.filter r)` |
| `Finset.card_filter_or_or_of_rank` | the same when the elements satisfying `p`, `q`, `r` have rank `k + 1`, `k - 1` and `k` for some `f : α → ℕ` |
| `Tucker.Up.card_eq` | an up neighbour of `σ` has `#σ + 1` points |
| `Tucker.Ant.card_eq` | an antipodal neighbour of `σ` has `#σ` points |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 45 declarations.

## PR 319 (preparation): the tail of the Landau kernel through a cover by cylinders (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LandauKernelContDiff.lean` and `Funktor/P14/Polynomial.lean` (through `Funktor/P14/Approx.lean`, Scottish Book Problem 14, Schauder and Mazur: averages against a general kernel); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `LandauKernel.integral_tail_kernel_le` 31 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.indicator_le_sum_indicator_of_subset_biUnion` | if `t ⊆ ⋃ i ∈ s, u i` and `0 ≤ f`, then `t.indicator f x ≤ ∑ i ∈ s, (u i).indicator f x` (any ordered additive monoid) |
| `exists_le_norm_apply_of_le_pi_norm` | if `0 < d ≤ ‖z‖` for the sup norm on a finite product, then `d ≤ ‖z i‖` for some `i` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 320 (preparation): almost norming vectors in the separable dual argument (2026-11-24, not sent)

Clients: `Analysis/Normed/Module/Reflexive.lean` (through `Analysis/Normed/Module/SzlenkLp.lean` used by `Funktor/ScottishBook49i.lean`, Scottish Book Problem 49 (i), no universal space for separable reflexive spaces) and `Analysis/Normed/Module/ContinuousMapCountableDual.lean` (used by `Funktor/ScottishBook49iii.lean`, Scottish Book Problem 49 (iii), no universal space for spaces with separable dual); client files unchanged. In `Analysis/Normed/Module/SeparableDual.lean` the proof of `NormedSpace.separableSpace_of_separableSpace_strongDual` 31 → 17 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousLinearMap.exists_norm_lt_one_and_opNorm_div_two_le` | every continuous linear map `f` between normed spaces over a densely normed field has `x` with `‖x‖ < 1` and `‖f‖ / 2 ≤ ‖f x‖` |
| `ContinuousLinearMap.opNorm_le_three_mul_norm_sub_of_apply_eq_zero` | if `g x = 0`, `‖x‖ ≤ 1` and `‖f‖ / 2 ≤ ‖f x‖`, then `‖g‖ ≤ 3 ‖f - g‖` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 6 declarations.

## PR 321 (preparation): split the transfinite selection of pairs for Bernstein sets (2026-11-24, not sent)

Clients: `Topology/MetricSpace/KuleszaSpace.lean`, used by `Funktor/P127/Kulesza.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `Topology/MetricSpace/Bernstein.lean` the proof of `exists_pairs_of_two_le_mk_diff` 30 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `WellFoundedLT.exists_forall_of_forall_exists` | choice along a well-founded order: if every `α` and every assignment `h` of values below `α` admit some `b` with `p α h b`, then some `F : I → β` satisfies `p α (F below α) (F α)` for all `α` |
| `exists_pair_ne_of_two_le_mk_diff` | if `κ` is infinite and `K` keeps two points after removing any set of size `< κ`, then for fewer than `κ` given pairs there are distinct `p.1, p.2 ∈ K` with `p.1` avoiding all second and `p.2` all first coordinates |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 322 (preparation): split the approximate fixed points of the Schauder–Tychonoff theorem (2026-11-24, not sent)

Clients: `Funktor/ScottishBook42.lean` (Scottish Book Problem 42, continuous maps of convex bodies have a fixed point) and `Funktor/ScottishBook54.lean` (Scottish Book Problem 54, locally convex variant); client files unchanged. In `Topology/FixedPoint/Tychonoff.lean` the proof of `Brouwer.exists_approx_fixedPoint` 30 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Brouwer.exists_finset_sum_schauderWeight_pos` | for an open convex `W ∋ 0` and compact `K`, finitely many translates `x + W`, `x ∈ K`, cover `K`, so their Schauder weights have positive sum on `K` |
| `Brouwer.exists_schauderCoeff_comp_eq` | if the Schauder weights of finitely many `x i ∈ K` have positive sum on a nonempty compact convex `K` and `f` is a continuous self-map of `K`, then `l ↦ schauderCoeff W x (f (∑ l i • x i))` has a fixed point in the standard simplex (Brouwer) |
| `Brouwer.sum_schauderCoeff_smul_sub_mem` | for a symmetric open convex `W ∋ 0`, the Schauder combination `∑ schauderCoeff W x z i • x i` lies in `z + W` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 323 (preparation): split the cube form of the Borsuk–Ulam theorem (2026-11-24, not sent)

Clients: `MeasureTheory/Measure/HamSandwich.lean`, used by `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, the ham sandwich theorem); client files unchanged. In `Topology/BorsukUlam.lean` the proof of `BorsukUlam.exists_zero_of_odd_on_boundary` 30 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsCompact.exists_pos_forall_le_norm` | a map into a normed group, continuous and nowhere zero on a compact set `K`, has norm at least some `ε > 0` on `K` |
| `BorsukUlam.exists_dist_le_two_mul_le_dist_of_odd_on_boundary` | if `g` is odd on the boundary of `[-1, 1]ⁿ` and `ε ≤ ‖g‖` on the cube with `ε > 0`, then for every `m ≥ 1` two points of the cube at sup distance `≤ 1 / m` have images at sup distance `≥ 2ε` (Tucker's lemma) |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 324 (preparation): split the count of separable Gδ sets (2026-11-24, not sent)

Clients: `Topology/Algebra/Group/BaireProduct.lean`, through `Topology/Algebra/Group/NilpotentByCountable.lean` and `Topology/Algebra/Group/ThreeHomomorphisms.lean`, used by `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/NilpotentByCountable.lean` and `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45, products with the Baire property); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `Cardinal.mk_setOf_isGδ_isSeparable_le_continuum` 30 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Cardinal.mk_arrow_nat_le_continuum` | a type with at most `𝔠` elements has at most `𝔠` sequences |
| `TopologicalSpace.IsSeparable.exists_seq_isGδ_image_val_eq` | in a nonempty pseudometric space a separable `Gδ` set is the image of a `Gδ` subset of the closure of the range of some sequence |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 325 (preparation): split Pettis' lemma via residual equality and nonemptiness (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/AutomaticContinuity.lean` (used by `Funktor/Open/P45/Main.lean`, Scottish Book Problem 45, and through `PolishOpenMapping` and `PermNat` by `Funktor/P96/`, Scottish Book Problem 96); client files unchanged. In `Topology/Algebra/Group/Pettis.lean` the proof of `BaireMeasurableSet.inv_mul_mem_nhds_one` 30 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Filter.EventuallyEq.nonempty_of_residual_of_not_isMeagre` | if `A =ᵇ O` and `A` is not meagre, then `O` is nonempty |
| `Filter.EventuallyEq.nonempty_of_residual_of_isOpen` | in a Baire space, if `A =ᵇ U` with `U` open and nonempty, then `A` is nonempty |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 4 declarations.

## PR 326 (preparation): split the reduction to closed separable subgroups (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean` (used by `Funktor/Open/P45/Baire.lean`, `Funktor/Open/P45/Three.lean`, `Funktor/Open/P45/NilpotentByCountable.lean`) and `Funktor/Open/P45/Borel.lean`, all Scottish Book Problem 45 (Banach, Borel products of homomorphisms); client files unchanged. In `Topology/Algebra/Group/BorelProduct.lean` the proof of `continuous_of_measurable_of_forall_separable_subgroup` 30 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TopologicalSpace.IsSeparable.subgroupClosure` | the subgroup generated by a separable subset of a topological group is separable |
| `Measurable.exists_mem_residual_continuousOn_restrict` | the restriction of a Borel map on a complete metric space to a closed separable subset is continuous on a comeagre subset of it |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 327 (preparation): split lemma L1' of the Bertini argument (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/RingTheory/MvPolynomial/Bertini/Zariski.lean` and `FormalConjecturesForMathlib/RingTheory/MvPolynomial/Bertini/Real.lean` (the Bertini chain behind Scottish Book Problem 20.1, e.g. `Funktor/Open/P20_1/RealMain.lean` through `Bertini/RealStep.lean`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Transcendental.lean` the proof of `Bertini.mem_range_of_isAlgebraic` 30 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.sum_C_coeff_mul_pow_eq_zero_of_aeval_div_aeval_eq_zero` | for `τ` algebraically independent over `L ⊇ K` and `q(τ) ≠ 0`, if `p(τ) / q(τ)` is a root of `B` over `K` of degree at most `D`, then `∑_{j ≤ D} b_j p^j q^(D - j) = 0` in `L[T]` |
| `Bertini.aeval_div_aeval_eq_algebraMap_of_eq_C_mul` | if `p = c q` with `c` constant and `q(τ) ≠ 0`, then `p(τ) / q(τ) = c` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 23 declarations.

## PR 328 (preparation): split strict monotonicity of half-space measures on a ball (2026-11-24, not sent)

Clients: `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, Steinhaus' ham sandwich question); client files unchanged. In `MeasureTheory/Measure/HamSandwich.lean` the proof of `MeasureTheory.halfSpaceMeasure_ball_lt` 30 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.measureReal_lt_measureReal_of_isOpen_subset_diff` | for a measure positive on open sets, if `S ⊆ T`, `S` is measurable, `μ T < ∞` and `T \ S` contains a nonempty open set, then `μ S < μ T` |
| `Metric.nonempty_ball_inter_setOf_inner_mem_Ioo` | for a unit vector `v` and `-R ≤ c < c' ≤ R`, the ball of radius `R` meets the slab `{x | ⟪v, x⟫ ∈ (c, c')}` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 31 declarations.

## PR 329 (preparation): split Orlicz's shift bound in nonlinear Lipschitz interpolation (2026-11-24, not sent)

Clients: `Funktor/ScottishBook87.lean` (Scottish Book Problem 87, Banach's question on nonlinear interpolation between `L^β` and `L^α`); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of `MeasureTheory.NonlinearInterpolation.shift_bound` 30 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.NonlinearInterpolation.memLp_and_eLpNorm_le_of_inv_smul` | if `s > 0`, `s⁻¹ • f ∈ L^p` and `‖s⁻¹ • f‖_p ≤ C a`, then `f ∈ L^p` and `‖f‖_p ≤ s C a` |
| `MeasureTheory.NonlinearInterpolation.memLp_smul_shift` | if `U` maps `L^p` to `L^p` and `y ∈ L^p`, so does `x ↦ c • (U (x + y) - U y)` |
| `MeasureTheory.NonlinearInterpolation.eLpNorm_inv_smul_shift_sub_le` | if `U` is Lipschitz in `L^p` with constant `M ≤ s`, `s > 0`, and `y ∈ L^p`, then `x ↦ s⁻¹ • (U (x + y) - U y)` is `1`-Lipschitz in `L^p` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 330 (preparation): split the orthogonality of Walsh–Sylvester rows (2026-11-24, not sent)

Clients: `Funktor/ScottishBook118.lean` (Scottish Book Problem 118, Hadamard's bound and the asymptotics of `log Δ(n)`) and `Funktor/P86/Walsh.lean`, used by `Funktor/ScottishBook86.lean` (Scottish Book Problem 86); client files unchanged. In `LinearAlgebra/Matrix/WalshLeading.lean` the proof of `Nat.sum_walshSign_mul` 30 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.div_two_pow_lt_two` | if `r < 2 ^ (k + 1)`, the leading binary digit `r / 2 ^ k` is `< 2` |
| `Nat.one_add_neg_one_pow_add_of_lt_two` | for `a, b < 2`, `1 + (-1) ^ (a + b)` is `2` if `a = b` and `0` otherwise, in any ring |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 25 declarations.

## PR 331 (preparation): split the diagonal union of density-zero tails (2026-11-24, not sent)

Clients: `Funktor/P5/Statistical.lean`, through `Funktor/P5/Bounded.lean` used by `Funktor/ScottishBook5.lean` (Scottish Book Problem 5, asymptotic convergence and strong Cesàro means); client files unchanged. In `Data/Set/DensityConvergence.lean` the proof of `Nat.exists_hasDensity_zero_iUnion_inter_Ici` 30 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.exists_forall_ge_card_div_lt_inv` | if every `A m` has natural density `0`, there are `N₀ m` with `#{k < n | k ∈ A m} / n < 1 / (m + 1)` for `n ≥ N₀ m` |
| `Nat.le_findGreatest_and_apply_lt` | if `m ≤ N m` for all `m` and `N M < n`, then `m₀ = Nat.findGreatest (N · < n) n` has `M ≤ m₀` and `N m₀ < n` |
| `Nat.mem_findGreatest_of_mem_iUnion_inter_Ici` | for monotone `A` and `m ≤ N m`, every `k < n` in `⋃ m, A m ∩ [N m, ∞)` lies in `A (Nat.findGreatest (N · < n) n)` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 332 (preparation): split the flat case of the Kuhn pseudomanifold lemma (2026-11-24, not sent)

Clients: `Combinatorics/Tucker/Labels.lean`, through `Combinatorics/Tucker/Lemma.lean`, `Topology/BorsukUlam.lean` and `MeasureTheory/Measure/HamSandwich.lean` used by `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Kuhn.lean` the proof of `Tucker.IsKSimplex.cofacets_flat` 30 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.IsKSimplex.apply_eq_lo_of_mem_box` | if the simplex lies in the box and every box direction other than `j` is spread, a point of the box agrees with the simplex on every constant coordinate other than `j` |
| `Tucker.IsKSimplex.eq_lo_sub_single_or_eq_hi_add_single` | for a simplex with `d + 1` points constant in coordinate `j`, a new point that extends it and agrees with it on the other constant coordinates is `lo - e_j` or `hi + e_j` |
| `Tucker.IsKSimplex.notMem_and_isKSimplex_insert_of_eq_or_eq` | if the simplex is constant in coordinate `j`, the points `lo - e_j` and `hi + e_j` are new and extend it |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 68 declarations.

## PR 333 (preparation): split the counting step of the Steinitz lemma (2026-11-24, not sent)

Clients: `Analysis/Normed/LevySteinitz.lean`, used by `Funktor/ScottishBook106FiniteDim.lean` (Scottish Book Problem 106 in finite dimensions, the Lévy–Steinitz theorem); client files unchanged. In `Analysis/Normed/Steinitz.lean` the proof of `Steinitz.exists_eq_zero_of_card_filter_le` 30 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.sum_eq_card_filter_not_add_sum_filter` | if `f j = 1` whenever `p j` fails, then `∑_{j ∈ s} f j = #{j ∈ s ∣ ¬ p j} + ∑_{j ∈ s, p j} f j` |
| `Finset.card_sub_card_filter_lt_sum` | if `f > 0` on `s`, `f j = 1` whenever `p j` fails and `#{j ∈ s ∣ p j} ≤ k` with `k > 0`, then `#s - k < ∑_{j ∈ s} f j` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 27 declarations.

## PR 334 (preparation): split the c₀ form of the trace obstruction to the approximation property (2026-11-24, not sent)

Clients: `Funktor/Goose/NoAP.lean`, used by `Funktor/ScottishBook153.lean` (Scottish Book Problem 153, Mazur's goose, bonus X1: Enflo's theorem that `c₀` has a closed subspace without the approximation property); client files unchanged. In `Analysis/Normed/Module/ApproximationProperty.lean` the proof of `ApproximationProperty.exists_c0_subspace_not_of_trace` 30 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ApproximationProperty.tsum_tsum_mul_mul_eq_tsum_prod` | for `W` absolutely summable on `Γ × P` and `M` bounded, `∑ₚ (∑_γ W γ p M γ b) M a p = ∑_{(γ, p)} W γ p M a p M γ b` |
| `ApproximationProperty.exists_c0_columns_weightC0` | for `e : ℕ ≃ Γ`, a bounded matrix `M` with rows and columns tending to `0` uniformly and absolutely summable weights `W` give a null sequence `vₚ ∈ c₀` with `‖vₚ‖ ≤ B`, `vₚ(n) = M (e n) p`, and functionals `xₚ` with `∑ ‖xₚ‖ < ∞` and `xₚ(v_b) = ∑_γ W γ p M γ b` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 335 (preparation): split the stretching map of the Dvoretzky–Rogers lemma (2026-11-24, not sent)

Clients: `Funktor/ScottishBook122.lean` (Scottish Book Problem 122, through the Dvoretzky–Rogers theorem `DvoretzkyRogers.exists_summable_not_summable_norm`); client files unchanged. In `Analysis/Normed/DvoretzkyRogers.lean` the proof of `DvoretzkyRogers.exists_stretch` 30 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Orthonormal.inner_right_sum_eq_zero_of_notMem` | for an orthonormal family `v` and `i ∉ s`, `⟪v i, ∑_{j ∈ s} l j • v j⟫ = 0` |
| `OrthonormalBasis.toLin_diagonal_ite_apply` | the linear map with diagonal matrix `if p i then α else β` in an orthonormal basis `b` sends `x` to `α • ∑_{p i} ⟪b i, x⟫ • b i + β • ∑_{¬ p i} ⟪b i, x⟫ • b i` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 336 (preparation): split the Fourier expansion of the discrete Hankel form (2026-11-24, not sent)

Clients: `Funktor/ScottishBook88.lean` (Scottish Book Problem 88, negative answer through the Hankel form bound `IsPrimitiveRoot.abs_hankel_le`); client files unchanged. In `Analysis/Fourier/DiscreteHankel.lean` the proof of `IsPrimitiveRoot.sum_dft_mul_eq_hankel` 30 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsPrimitiveRoot.sum_sum_mul_pow_sub_add` | for a primitive `L`-th root of unity `ω` and `j < L`, `∑_{t<L} ∑_{s<L} c_s ω^{t(L-s+j)} = L c_j` |
| `Finset.sum_mul_pow_mul_sum_mul_pow_mul_sum_mul_pow` | in a commutative semiring, `(∑_s a_s ω^{t(L-s)}) (∑_m u_m ω^{tm}) (∑_n v_n ω^{tn}) = ∑_{m,n,s} a_s u_m v_n ω^{t(L-s+(m+n))}` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 337 (preparation): Frink's theorem, symmetry and neighbourhoods of the Frink relations (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/KuleszaSpace.lean` (metrizability of Kulesza's space), used by `Funktor/P127/Kulesza.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `Topology/Metrizable/Frink.lean` the proof of `TopologicalSpace.metrizableSpace_of_frink` 29 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `TopologicalSpace.swap_mem_frinkRel` | the relations `frinkRel V g n` are symmetric |
| `TopologicalSpace.nhds_eq_comap_frinkRel` | if `g` witnesses Frink's condition for decreasing neighbourhood bases `V x`, then `𝓝 x = comap (Prod.mk x) (⨅ n, 𝓟 (frinkRel V g n))` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 338 (preparation): Kulesza's space, Lemma 1.3.1 near a point and open covers from neighbourhoods (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.exists_isOpen_coneIn` 29 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_isOpen_cover_of_forall_eventually` | if every point of `s` has a neighbourhood on which `p j` holds for some `j`, then `s` is covered by open sets `W j` on which `p j` holds (any topological space, any index type) |
| `KuleszaSpace.exists_eventually_coneIn` | for a countable open cover `U` of `E3`, a list `q` outside `B` and `b ∈ B` with uncountably many points labelled `(q.length, b)`, some `U j` contains a cone on an uncountably full set over `q ++ [x]` for all `x` near `b` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 87 declarations.

## PR 339 (preparation): isotopy of descended lifts, convex combinations of lifts (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Simple.lean`, used by `Funktor/ScottishBook29Circle.lean` (Scottish Book Problem 29 for the circle, simplicity of the group of homeomorphisms of the circle isotopic to the identity); client files unchanged. In `Topology/Homeomorph/Circle/Descent.lean` the proof of `HomeoCircle.Desc.iso_desc` 29 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Desc.one_sub_mul_add_mul_add_one` | if `F (x + 1) = F x + 1`, then `x ↦ (1 - t) x + t F x` has the same property |
| `HomeoCircle.Desc.IsLift.exists_isLift_one_sub_mul_add_mul` | for a lift `F` and `t ∈ [0, 1]`, `x ↦ (1 - t) x + t F x` is again a lift |
| `HomeoCircle.Desc.bijective_of_comp_p_eq` | a map `H` of `S¹` with `H (p x) = p (G x)` for a lift `G` is bijective (it is `desc G`) |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 35 declarations.

## PR 340 (preparation): Brouwer B6, uniformly continuous extension from a convex set (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/FixedPoint/BrouwerConvex.lean` and `FormalConjecturesForMathlib/Topology/FixedPoint/Kakutani.lean`, used by `Funktor/ScottishBook36.lean` (Scottish Book Problem 36, retraction of the Hilbert ball onto its sphere), and through `Topology/FixedPoint/Tychonoff.lean` by `Funktor/ScottishBook42.lean` (Problem 42, fixed points of convex bodies) and `Funktor/ScottishBook54.lean` (Problem 54, locally convex variant); client files unchanged. In `Topology/FixedPoint/Brouwer.lean` the proof of `Brouwer.exists_contDiff_approx_on_closedBall` 29 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `eq_of_norm_sub_eq_iInf_of_mem` | in a normed group, a nearest point of a set `K` to a point `x ∈ K` is `x` itself |
| `UniformContinuousOn.exists_uniformContinuous_eqOn` | a map uniformly continuous on a nonempty complete convex set `K` of a real inner product space agrees on `K` with a uniformly continuous map on the whole space (composition with the nearest-point map) |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 341 (preparation): split the dependent case of the real descent (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/RingTheory/MvPolynomial/Bertini/RealStep.lean`, used by `Funktor/Open/P20_1/RealMain.lean` (Scottish Book Problem 20.1 over the real numbers); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Real.lean` the proof of `Bertini.dvd_conjP_of_not_indep` 29 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.conjP_C_mul_toC` | conjugating `z p` with `p` real gives `z̄ p` |
| `Bertini.C_mul_toC_dvd_conjP` | for `z ≠ 0` and `p` real, `z p` divides its conjugate |
| `Bertini.cplx_eq_C_mul_toC_of_eq_C_mul` | if `b = c a` with `c` real, then `a + i b = (1 + i c) a` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 43 declarations.

## PR 342 (preparation): split the exponential expansion of a product of sines (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Probability/Lacunary/CharFun.lean` (through `Probability/Lacunary/Law.lean`, used by `Funktor/ScottishBook161.lean`, Scottish Book Problem 161, Kac's theorem) and `Funktor/P130/CosProd.lean` (through `Funktor/P130/System.lean`, used by `Funktor/ScottishBook130.lean`, Scottish Book Problem 130); client files unchanged. In `Probability/Lacunary/Riesz.lean` the proof of `Lacunary.prod_sin_eq` 29 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Complex.prod_exp_div_const` | `∏_{k ∈ s} e^{f k} / c = (1 / c)^{#s} e^{∑_{k ∈ s} f k}` |
| `Complex.prod_neg_exp_div_const` | `∏_{k ∈ s} -e^{f k} / c = (-1 / c)^{#s} e^{∑_{k ∈ s} f k}` |
| `Lacunary.exp_sum_mul_exp_neg_sum` | `e^{i ∑_T θ_k} e^{-i ∑_U θ_k} = e^{2π i m x}` for `θ_k = 2π r_k x` and the integer `m = ∑_T r_k - ∑_U r_k` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 343 (preparation): split the limit of the lacunary characteristic functions (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Probability/Lacunary/Law.lean`, used by `Funktor/ScottishBook161.lean` (Scottish Book Problem 161, Kac's theorem); client files unchanged. In `Probability/Lacunary/CharFun.lean` the proof of `Lacunary.tendsto_integral_exp` 29 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Lacunary.tendsto_mul_inv_sqrt_add_mul_inv` | `K / √n + L / n → 0` as `n → ∞` |
| `Lacunary.abs_le_sqrt_of_ceil_lt` | if `⌈t²⌉₊ < n`, then `\|t\| ≤ √n` |
| `Lacunary.norm_integral_exp_sub_le_inv_sqrt` | the bound of `norm_integral_exp_sub_le` rewritten as `K / √n + (t² m / 4) / n` with `K = \|t\| m + 2 \|t\|³ + e^{t²/2} t² / 4` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 344 (preparation): split von Neumann's countable chain condition (2026-11-24, not sent)

Clients: `Funktor/ScottishBook163.lean` (Scottish Book Problem 163, von Neumann's conditions (5) and (6) are necessary for a measure); client files unchanged. In `Order/BooleanAlgebra/CountablyAdditive.lean` the proof of `IsCountablyAdditive.countableChainCondition` 29 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsCountablyAdditive.card_mul_le_of_pairwiseDisjoint` | for nonnegative `μ`, a finite subfamily `F` of a pairwise disjoint family with `μ ≥ δ` on `F` has `#F · δ ≤ μ ⊤` |
| `IsCountablyAdditive.finite_setOf_lt_of_pairwiseDisjoint` | for nonnegative `μ` and `δ > 0`, a pairwise disjoint family has finitely many members with `δ < μ a` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 345 (preparation): split the dominated convergence step for the Phragmén–Mikusiński test functions (2026-11-24, not sent)

Clients: `Funktor/ScottishBook124.lean` (Scottish Book Problem 124); client files unchanged. In `MeasureTheory/Integral/PhragmenMikusinski.lean` the proof of `PhragmenMikusinski.tendsto_integral_mul_testFun` 29 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `PhragmenMikusinski.continuous_testFun` | `t ↦ 1 - exp(-e^{n(x - t)})` is continuous |
| `PhragmenMikusinski.abs_mul_testFun_le` | `|ψ t · testFun n x t| ≤ |ψ t|`, since `testFun n x t ∈ [0, 1]` |
| `PhragmenMikusinski.tendsto_testFun_of_lt` | for `t < x`, `testFun n x t → 1` as `n → ∞` |
| `PhragmenMikusinski.tendsto_testFun_of_gt` | for `x < t`, `testFun n x t → 0` as `n → ∞` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 346 (preparation): split the equidistribution criterion for random walks on compact groups (2026-11-24, not sent)

Clients: `Funktor/ScottishBook116.lean` (Scottish Book Problem 116, Schreier and Ulam); client files unchanged. In `MeasureTheory/Group/StationaryMeasure.lean` the proof of `MeasureTheory.tendsto_empirical_of_tendsto_avg` 29 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.ProbabilityMeasure.integral_eq_of_mapClusterPt_empirical` | if the averages `(∑ k < n, v (x k)) / n` of a bounded continuous `v` tend to `c`, every cluster point `ν` of the empirical measures of `x` has `∫ v dν = c` |
| `MeasureTheory.integral_eq_integral_sum_of_mapClusterPt_empirical` | if the averages of `u - P u` along `x` tend to `0` for every continuous `u`, every cluster point of the empirical measures is stationary: `∫ u dν = ∫ ∑ i, w i * u (y * a i) dν(y)` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 16 declarations.

## PR 347 (preparation): split the splitting step of the Cantor scheme for Borel maps with non-separable range (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/BorelProduct.lean` and `FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartition.lean`, through them `Topology/Baire/KuratowskiPartitionContinuum.lean`, `Topology/Algebra/Group/BaireProduct.lean`, `NilpotentByCountable.lean`, `ThreeHomomorphisms.lean` and `Funktor/Open/P45/` (Scottish Book Problem 45, continuity of products of homomorphisms); client files unchanged. In `MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of `splitting` (private) 29 → 21 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.nontrivial_image_condensation` | if `h '' C` is uncountable (second-countable source), the condensation points of `C` (all neighbourhoods meet `C` in a set with uncountable image) have at least two distinct images |
| `Metric.exists_mem_nhds_isClosed_subset_ediam_le` | in a pseudometric space every neighbourhood of `x` contains a closed neighbourhood of `x` of diameter at most `ε`, for `ε > 0` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 348 (preparation): split the class-3 nilpotency step for three homomorphisms (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean`, through it `Funktor/Open/P45/Three.lean` (Scottish Book Problem 45, continuity of products of three homomorphisms); client files unchanged. In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.lowerCentralSeries_three_le_ker` 29 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Subgroup.upperCentralSeries_three_eq_top_of_commute` | if every `⁅⁅a, b⁆, c⁆` is central in `G`, then `upperCentralSeries G 3 = ⊤` |
| `MonoidHom.lowerCentralSeries_top_le_ker_of_surjective` | for surjective `f : Q →* R`, if `γ_n(R) = ⊥` then `γ_n(Q) ≤ ker f` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 53 declarations.

## PR 349 (preparation): split the level-zero description of permutations fixing outside `evenZero` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook111Perm.lean` (Scottish Book Problem 111, Schreier: countable sets of permutations lie in finitely generated subgroups); client files unchanged. In `GroupTheory/Perm/CountableFG.lean` the proof of `Equiv.Perm.CountableFG.exists_eq_onZero` 29 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Equiv.Perm.CountableFG.FixOn.inv` | if `a` fixes every point of `X`, so does `a⁻¹` |
| `Equiv.Perm.CountableFG.fst_apply_zero_of_fixOn` | a permutation fixing everything outside `evenZero` maps level `0` to level `0` |
| `Equiv.Perm.CountableFG.mk_snd_apply_zero_of_fixOn` | for such `b`, `⟨0, (b ⟨0, m⟩).2⟩ = b ⟨0, m⟩` |
| `Equiv.Perm.CountableFG.eq_onZero_of_snd_apply` | such `a` equals `onZero p` whenever `(a ⟨0, m⟩).2 = p m` for all `m` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 58 declarations.

## PR 350 (preparation): split the positive-measure case of `f (n x)` through the unit circle (2026-11-24, not sent)

Clients: `Funktor/ScottishBook162.lean` (Scottish Book Problem 162, Banach: `f (n x)` for periodic `f`); client files unchanged. In `Dynamics/Ergodic/NatMulPeriodic.lean` the proof of `Real.ae_frequently_natCast_mul_mem` 29 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `UnitAddCircle.exists_measurableSet_coe_mem_iff` | a measurable `1`-periodic `E ⊆ ℝ` is the preimage of a measurable `A ⊆ ℝ/ℤ` |
| `UnitAddCircle.volume_eq_volume_inter_Icc` | if `A` measurable has preimage `E` in `ℝ`, then `volume A = volume (E ∩ [0, 1])` |
| `UnitAddCircle.ae_frequently_nsmul_coe_mem` | if `volume A ≠ 0`, then for a.e. `x : ℝ`, `n • x ∈ A` for infinitely many `n` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 17 declarations.

## PR 351 (preparation): split the one-step Szlenk embedding inclusion (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkContinuousMap.lean` and `FormalConjecturesForMathlib/Analysis/Normed/Module/SzlenkLp.lean`, through them `Funktor/ScottishBook49iii.lean` and `Funktor/ScottishBook49i.lean` (Scottish Book Problem 49 (iii) and (i), no universal space for spaces with separable dual, resp. for separable reflexive spaces); client files unchanged. In `Analysis/Normed/Module/Szlenk.lean` the proof of `WeakDual.Szlenk.derivation_image_subset` 29 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `WeakDual.Szlenk.notMem_derivation_of_forall_norm_sub_le_half` | if near `x` all points of `A` are within `ε / 2` of some `c`, then `x ∉ derivation ε A` |
| `WeakDual.Szlenk.exists_mem_nhds_norm_sub_le_of_notMem_image_derivation` | for `R` continuous and `M`-Lipschitz, `K` compact and `e ∉ R '' derivation δ K`, near `e` every `R y`, `y ∈ K`, is within `M * δ` of `e` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 54 declarations.

## PR 352 (preparation): split one step of the infinite-dimensional chain for the Hamel rank (2026-11-24, not sent)

Clients: `Funktor/Open/P56/GeneralMain.lean` and `Funktor/Open/P56/CardBanach.lean` (Scottish Book Problem 56, discontinuous functionals of degree `2` on infinite-dimensional Banach spaces); client files unchanged. In `Analysis/Normed/Module/HamelRank.lean` the proof of `HamelRank.step_chain` 29 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HamelRank.exists_mem_norm_eq_one` | a nonzero submodule of a real normed space contains a unit vector |
| `HamelRank.exists_strongDual_apply_eq_one` | for `‖e‖ = 1` there is a continuous functional `g` with `g e = 1` (Hahn-Banach) |
| `HamelRank.le_inf_ker_sup_span` | over a field, if `f e = 1` with `e ∈ V`, then `V ≤ (V ⊓ ker f) ⊔ span {e}` |
| `HamelRank.fg_of_fg_inf_ker` | over a field, if `f e = 1` with `e ∈ V` and `V ⊓ ker f` is finitely generated, so is `V` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 11 declarations.

## PR 353 (preparation): split the connectivity step of the Lipschitz curve construction (2026-11-24, not sent)

Clients: `Funktor/ScottishBook93.lean` (Scottish Book Problem 93); client files unchanged. In `Analysis/BoundedVariation/LipschitzCurve.lean` the proof of `LipschitzCurve.exists_adjacent` 29 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LipschitzCurve.subset_biUnion_ball_union_biUnion_ball` | if `W` is an `ε`-net of `R`, the `ε`-balls around `A` and around `W \ A` cover `R` |
| `IsPreconnected.exists_dist_lt_of_subset_biUnion_ball` | if a preconnected set meeting `A` and `B` is covered by the `ε`-balls around `A` and `B`, some point of `A` is at distance `< 2ε` from some point of `B` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 354 (preparation): split the type multiset of the fibre of a splitting (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/L2Splitting/Cancellation.lean`, used by `Funktor/ScottishBook77Compact.lean` (Scottish Book Problem 77 (b) for compact spaces); client files unchanged. In `Topology/MetricSpace/L2Splitting/Restrict.lean` the proof of `Metric.L2Splitting.typeMultiset_fibre` 28 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.L2Splitting.isAtom_extend_iff` | the extension of a splitting of the fibre of `p` is an atom iff the splitting is |
| `Metric.L2Splitting.diamSq_extend` | the extension of a splitting of the fibre of `p` has the same squared diameter |
| `Metric.L2Splitting.fibreType_extend` | the extension of a splitting of the fibre of `p` has the same fibre type |
| `Metric.L2Splitting.filter_largeAtoms_le_eq_map` | the large atoms below `p` are the extensions of the large atoms of the fibre of `p` |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 37 declarations.

## PR 355 (preparation): split the large subsums of a non-summable nonnegative family (2026-11-24, not sent)

Clients: `Funktor/P28/Small.lean`, used by `Funktor/P28/SmallTerms.lean`, `Funktor/P28/Dense.lean` and `Funktor/P28/Bounded.lean` (Scottish Book Problem 28); client files unchanged. In `Topology/Algebra/InfiniteSum/NonnegSubsums.lean` the proof of `exists_disjoint_sum_gt_of_not_summable` 28 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `summable_ite_mem_finset_zero_iff` | setting a family to zero on a finite set of indices does not change its summability |
| `exists_lt_sum_of_not_summable` | a non-summable family of nonnegative reals has finite subsums exceeding any bound |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 4 declarations.

## PR 356 (preparation): split the non-meagreness of the intersection of the preimages (2026-11-24, not sent)

Clients: `Funktor/Open/P45/NilpotentByCountable.lean` (Scottish Book Problem 45 for nilpotent-by-countable groups); client files unchanged. In `Topology/Algebra/Group/NilpotentByCountable.lean` the proof of `MonoidHom.not_isMeagre_iInf_comap` 28 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_not_isMeagre_preimage_singleton` | in a nonempty Baire space some fibre of a map to a countable type is not meagre |
| `IsMeagre.preimage_mul_left` | a left translate of a meagre subset of a topological group is meagre |

Build and axioms as for PR 317; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 357 (preparation): integrals of polynomials in `x - a(y)` against a weight (2026-11-24, not sent)

Clients: `Analysis/SpecialFunctions/LandauKernelContDiff.lean` and `Funktor/P14/Polynomial.lean`, through them `Funktor/P14/Approx.lean` and Problem 14 (`Funktor/ScottishBook14.lean`, Schauder and Mazur, density of polynomials in Sobolev-type spaces on the cube); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `MvPolynomial.exists_eval_eq_integral` 31 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MvPolynomial.integrableOn_mul_eval_comp` | for `h` integrable on a compact `S` and `f` continuous, `y ↦ h y * K(f y)` is integrable on `S` (any index type `σ`, any T2 measure space) |
| `MvPolynomial.setIntegral_mul_eval_add` | `∫_S h · (p + q)(f y) = ∫_S h · p(f y) + ∫_S h · q(f y)` under the same hypotheses |
| `MvPolynomial.setIntegral_mul_eval_sub_mul_X` | `∫_S h · (p Xᵢ)(x - a y) = xᵢ ∫_S h · p(x - a y) - ∫_S h aᵢ · p(x - a y)` for continuous `a` |

Build `--wfail` of the module and its clients (one build for PRs 357–396: the 40 changed modules and every module of the repository that imports them, 71 modules, 9282 jobs, 0 warnings; client axioms: all 422 theorems of the 31 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 358 (preparation): down neighbours of a happy simplex are erasures (2026-11-24, not sent)

Clients: `Topology/BorsukUlam.lean`, through it `MeasureTheory/Measure/HamSandwich.lean` and Problem 123 (`Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`, the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.card_down` 30 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.up_iff_exists_erase` | `τ` is a down neighbour of `σ` iff `τ = σ.erase v` for some `v ∈ σ` with the signs of `σ` among the labels of `σ.erase v` |
| `Tucker.erase_mem_happy` | removing a point from a happy simplex leaves a happy simplex if the rest is nonempty and still carries the signs of the whole |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 359 (preparation): the Borsuk–Ulam step of the ham sandwich theorem (2026-11-24, not sent)

Clients: `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, Steinhaus, the ham sandwich theorem); client files unchanged. In `MeasureTheory/Measure/HamSandwich.lean` the proof of `MeasureTheory.exists_bisecting_hyperplane_of_measurableSet` 29 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.bisectionDefect_neg_one_sub_norm` | for a linear map `e` and `‖x‖ = 1`, the defect at `(e (-x), 1 - ‖-x‖)` is minus the defect at `(e x, 1 - ‖x‖)` |
| `MeasureTheory.exists_bisecting_hyperplane_of_forall_measure_eq_zero` | in a nontrivial space, any family of null sets is bisected by a hyperplane `{⟪v, x⟫ = 0}`, `v ≠ 0` |
| `MeasureTheory.exists_forall_bisectionDefect_eq_zero` | for injective linear `e : ℝⁿ →L V` and `n` measurable sets of finite measure, some `x` makes all defects at `(e x, 1 - ‖x‖)` vanish (Borsuk–Ulam on the cube) |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 34 declarations.

## PR 360 (preparation): `σ * oddSwap` is a conjugate of `oddSwap` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook111Perm.lean` (Scottish Book Problem 111, Schreier, second question: countable sets of permutations lie in finitely generated subgroups); client files unchanged. In `GroupTheory/Perm/CountableFG.lean` the proof of `Equiv.Perm.CountableFG.exists_eq_commutator_oddSwap` 29 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Equiv.Perm.CountableFG.exists_mul_oddSwap_eq_conj` | for an involution `σ` of `ℕ` fixing the odd numbers, `σ * oddSwap = H * oddSwap * H⁻¹` for some permutation `H` |
| `Equiv.Perm.CountableFG.mul_oddSwap_mul_mul_oddSwap` | if `j` fixes the odd numbers, `i * oddSwap * (j * oddSwap) = i * j` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 60 declarations.

## PR 361 (preparation): constancy of integer-valued continuous paths from preconnectedness (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Simple.lean` and through it `Funktor/ScottishBook29Circle.lean` (Scottish Book Problem 29 for the circle); client files unchanged. In `Topology/Homeomorph/Circle/Descent.lean` the proof of `HomeoCircle.Desc.int_valued_const` 28 → 3 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Continuous.exists_continuous_intCast_comp_eq` | a continuous real function taking only integer values is `(↑) ∘ g` for a continuous `g : X → ℤ` |
| `PreconnectedSpace.eq_of_continuous_of_forall_exists_int` | on a preconnected space a continuous integer-valued real function is constant: `f a = f b` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 37 declarations.

## PR 362 (preparation): staged construction and its diagonal for Mazur's power series (2026-11-24, not sent)

Clients: `Funktor/ScottishBook159.lean` (Scottish Book Problem 159, Mazur's addendum: families served by the partial sums of one power series); client files unchanged. In `Topology/ContinuousMap/PowerSeriesPartialSums.lean` the proof of `exists_powerSeries_partialSums_near` 28 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Nat.exists_stages_of_extend` | iterating a lengthening step `ext` from `s₀` gives stages `S 0 = s₀`, `S (j + 1) = ext j (S j)` with lengths at least `j + s₀.1` |
| `Nat.exists_stages_diag_of_extend` | if each step also keeps the entries below the current length and `0 < s₀.1`, one sequence `a` (the diagonal) agrees with every stage below its positive length |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 363 (preparation): continuity and oddness of the hemisphere map in Borsuk–Ulam (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/MeasureTheory/Measure/HamSandwich.lean` and through it `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123, the ham sandwich theorem); client files unchanged. In `Topology/BorsukUlam.lean` the proof of `BorsukUlam.exists_eq_neg_of_sphere` 28 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BorsukUlam.toSphere_neg` | for `‖x‖∞ = 1`, `toSphere (-x) = -toSphere x` |
| `BorsukUlam.continuous_sub_comp_toSphere` | for `f` continuous on the unit sphere of `ℝⁿ⁺¹` (any codomain with continuous subtraction), `x ↦ f (toSphere x) - f (-toSphere x)` is continuous on `ℝⁿ` |
| `BorsukUlam.sub_comp_toSphere_neg_of_mem_Icc` | this map is odd at every point of the cube `[-1, 1]ⁿ` with a coordinate `±1` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 364 (preparation): base case, difference step and degree drop for maps polynomial along cosets (2026-11-24, not sent)

Clients: `Funktor/Open/P45/NilpotentByCountable.lean` and through it `Funktor/Open/P45/NilpotentByCountableExample*.lean` (Scottish Book Problem 45, continuity of products of homomorphisms, nilpotent-by-countable targets); client files unchanged. In `Topology/Algebra/Group/NilpotentByCountable.lean` the proof of `Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual` 28 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Group.continuous_of_coset_const_of_continuousOn_residual` | a map constant along the left cosets of a non-meagre subgroup of a first-countable group and continuous on a comeagre set is continuous |
| `Group.continuous_of_continuous_diff_of_continuousOn_residual` | a map into a topological group whose differences `x ↦ (φ x)⁻¹ * φ (x * h)`, `h ∈ S` (non-meagre), are continuous and which is continuous on a comeagre set is continuous |
| `Group.isPolynomialMapOfDegreeLE_coset_diff` | if `s ↦ φ (c * s)` has degree at most `d + 1` on `S` for all `c`, the differences `s ↦ (φ (c * s))⁻¹ * φ (c * s * h)`, `h ∈ S`, have degree at most `d` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 365 (preparation): normalising the leading coefficient in the real Bertini step (2026-11-24, not sent)

Clients: `Funktor/Open/P20_1/RealMain.lean` (Scottish Book Problem 20.1 over the real numbers, `k_n = 3` for `n ≥ 3`); client files unchanged. In `RingTheory/MvPolynomial/Bertini/RealStep.lean` the proof of `Bertini.finite_bad_shear_hyperplane` 28 → 12 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Bertini.isUnit_C_C_inv` | over a field, `C (C z⁻¹)` is a unit of `(MvPolynomial σ K)[X]` when `z ≠ 0` |
| `Bertini.monic_C_C_inv_mul` | a polynomial over `MvPolynomial σ K` with leading coefficient the nonzero constant `C z` becomes monic after multiplication by `C (C z⁻¹)` |
| `Bertini.irreducible_C_C_inv_mul_optionEquivLeft` | an irreducible polynomial in `Option σ` variables, viewed as a polynomial in `x₀` and multiplied by `C (C z⁻¹)`, stays irreducible |
| `Bertini.irreducible_hyperAlgHom_of_irreducible_map` | if the coefficientwise restriction of `C (C z⁻¹) p` to the hyperplane `x₁ = t₀ x₂ - c x₃` is irreducible, so is `hyperAlgHom a₀ c t₀ p` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 32 declarations.

## PR 366 (preparation): signed sums dominated by one term (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Probability/Lacunary/CharFun.lean` (via `Lacunary/Law.lean`: `Funktor/ScottishBook161.lean`, Scottish Book Problem 161, Kac's theorem) and `Funktor/P130/CosProd.lean` (Scottish Book Problem 130, a lacunary bounded orthonormal system without the Sidon property); client files unchanged. In `Probability/Lacunary/Riesz.lean` the proof of `Lacunary.signed_sum_ne_zero` 28 → 5 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.sum_le_sum_erase_of_subset` | for nonnegative `f`, `t ⊆ s` and `a ∉ t`: `∑_{t} f ≤ ∑_{s.erase a} f` (any ordered additive monoid) |
| `Lacunary.sum_sub_sum_sdiff_ne_zero` | if `M ∈ S` and `f M > ∑_{S \ {M}} f ≥ 0`, then `∑_{T} f - ∑_{S \ T} f ≠ 0` for every `T ⊆ S` |
| `Lacunary.SuperInc.sum_erase_max'_lt` | on a super-increasing set, the largest element of a nonempty subset `S` exceeds the sum of the others |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 367 (preparation): `L¹` bound from an `L²` bound for lacunary cosine sums (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Probability/Lacunary/Law.lean` and through it `Funktor/ScottishBook161.lean` (Scottish Book Problem 161, Kac's theorem); client files unchanged. In `Probability/Lacunary/CharFun.lean` the proof of `Lacunary.integral_abs_sum_cos_le` 28 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Lacunary.abs_le_add_sq_div_two_mul_sqrt` | AM-GM: `\|y\| ≤ (a + y²) / (2 √a)` for `a > 0` |
| `Lacunary.integral_abs_le_add_integral_sq_div` | for continuous `g` and `a > 0`: `∫₀¹ \|g\| ≤ (a + ∫₀¹ g²) / (2 √a)` |
| `Lacunary.add_div_two_mul_sqrt_le` | `(a + b) / (2 √a) ≤ √a` for `0 < a` and `b ≤ a` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 368 (preparation): divergent Fatou's lemma for the infinite-variance step (2026-11-24, not sent)

Clients: `Funktor/ScottishBook126.lean` (Scottish Book Problem 126, `(∫₀¹ e^{i f / √n})ⁿ → 0` when `f ∉ L²`); client files unchanged. In `Probability/InfiniteVariance.lean` the proof of `ProbabilityTheory.InfiniteVariance.tendsto_mul_one_sub_norm_sq_φ` 28 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.tendsto_lintegral_nhds_top_of_le_liminf` | Fatou's lemma, divergent form: if `h ≤ liminf gₙ` pointwise and `∫⁻ h = ∞`, then `∫⁻ gₙ → ∞` |
| `ProbabilityTheory.InfiniteVariance.ofReal_mul_one_sub_norm_sq_φ` | for `a ≥ 0`, `a (1 - ‖φ_f(s)‖²)` equals the lower integral of `a (1 - cos (s (f x - f y)))` over `Ω × Ω` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 369 (preparation): children of a box and the glued pullback in the Oxtoby-Ulam step (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/MeasureTheory/Measure/OxtobyUlam/Phase.lean` (through `Construct`, `Compare` and `Euclid` used by `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean` and `Funktor/ScottishBook170Main.lean`: Scottish Book Problems 139 and 170, the Oxtoby-Ulam theorem on homeomorphic measures in the cube); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Step.lean` the proof of `OxtobyUlam.glue_preimage_box_cons` 28 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.box_cons_false_set_eq_inter` | in a valid tree, the child `false :: s` of a box of level `< K` is the part of the box below its cut |
| `OxtobyUlam.box_cons_true_set_eq_inter` | in a valid tree, the child `true :: s` of a box of level `< K` is the part of the box above its cut |
| `OxtobyUlam.glue_preimage_box_inter` | inside a box of level `K`, the glued map pulls back `box ∩ S` to `box ∩ (g t)⁻¹ S` for every set `S` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 370 (preparation): Lipschitz bounds from simple base points in nonlinear interpolation (2026-11-24, not sent)

Clients: `Funktor/ScottishBook87.lean` (Scottish Book Problem 87, Orlicz's nonlinear interpolation between `L^β` and `L^α`, positive answer); client files unchanged. In `MeasureTheory/Function/NonlinearInterpolation/Lipschitz.lean` the proof of `MeasureTheory.NonlinearInterpolation.lipschitz_bound` 28 → 23 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.MemLp.of_sub_of_mono_exponent` | on a finite measure space, `f - g ∈ L^p` and `g ∈ L^q` with `p ≤ q` give `f ∈ L^p` |
| `MeasureTheory.eLpNorm_sub_le_of_forall_simpleFunc` | on a finite measure space with `1 ≤ γ < ∞`, `‖U (z + w) - U w‖_γ ≤ K ‖z‖_γ` for all simple `w` implies `‖U x - U y‖_γ ≤ K ‖x - y‖_γ` on `L^γ` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 371 (preparation): number of doublings and enumeration of Kazarian's packets (2026-11-24, not sent)

Clients: `Funktor/P86/Kazarian.lean` (Scottish Book Problem 86, Kazarian's theorem on uniformly bounded orthonormal systems, used by `Funktor/ScottishBook86.lean`); client files unchanged. In `MeasureTheory/Function/L2Space/BoundedOrthonormal.lean` the proof of `BoundedOrthonormal.exists_orthonormal_ae_abs_le` 28 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoundedOrthonormal.exists_one_le_bound_le` | for `K ≥ 0` and any `A`, some `r ≥ 1` has `bound A K r ≤ 1 + (1 + √2) K` |
| `BoundedOrthonormal.infinite_sigma_fin_two_pow` | the index type `Σ n, Fin (2 ^ k n)` of all packets is infinite |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 34 declarations.

## PR 372 (preparation): Fubini on a box for the weak derivative of ACL functions (2026-11-24, not sent)

Clients: `Funktor/P14/Average.lean` (Scottish Book Problem 14, Schauder and Mazur, the averaging operators; used through `Funktor/P14/Convergence.lean` by `Funktor/ScottishBook14.lean`); client files unchanged. In `MeasureTheory/Function/AbsolutelyContinuousOnLines/WeakDeriv.lean` the proof of `MeasureTheory.AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg_succ` 28 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.setIntegral_Icc_mul_eq_integral_integral_insertNth` | for `f` integrable on the box `[a, b]` and `g` continuous vanishing off it, `∫_[a,b] f g` is the iterated integral over the lines parallel to the `i`-th axis |
| `Fin.insertNth_notMem_Icc` | if `p` lies outside the face of the box `[q₁, q₂]` opposite to coordinate `i`, then `i.insertNth x p ∉ [q₁, q₂]` for every `x` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 373 (preparation): split the determinant recursion of the Walsh leading blocks (2026-11-24, not sent)

Clients: `Funktor/ScottishBook118.lean` (Scottish Book Problem 118, the Clements–Lindström bound) and `Funktor/P86/Walsh.lean` (Scottish Book Problem 86); client files unchanged. In `LinearAlgebra/Matrix/WalshLeading.lean` the proof of `Matrix.det_walshLeading_add` 28 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Matrix.walshLeading_mul_inv_smul_transpose` | `(2 ^ k)⁻¹ • Hᵀ` is a right inverse of the Walsh–Sylvester matrix `H` of order `2 ^ k` |
| `Matrix.neg_walshLeading_sub_schur` | the Schur complement of `H` in the reindexed leading block of order `2 ^ k + j` is `-2 • walshLeading j` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 27 declarations.

## PR 374 (preparation): split the telescoping bound for translates in invariant means (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/MeasureTheory/OuterMeasure/InvariantExtension.lean` and `FormalConjecturesForMathlib/Analysis/InnerProductSpace/PlaneIsometryMean.lean`, both imported by `Funktor/ScottishBook169.lean` (Scottish Book Problem 169); client files unchanged. In `GroupTheory/InvariantMean.lean` the proof of `LeftInvariantMean.upper_translate_sub_le` 28 → 4 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `le_zero_of_forall_le_div_natCast_add_one` | in an archimedean ordered field, `a ≤ C / (n + 1)` for all `n : ℕ` implies `a ≤ 0` |
| `LeftInvariantMean.Avg.powers` | the averaging family `1, c, c², …, cⁿ` (an `abbrev`) |
| `LeftInvariantMean.avg_powers_translate_sub` | the average of `x ↦ f (c x) - f x` along `1, c, …, cⁿ` telescopes to `(f (cⁿ⁺¹ x) - f x) / (n + 1)` |
| `LeftInvariantMean.upper_translate_sub_le_div` | if `\|f\| ≤ C`, then `upper (x ↦ f (c x) - f x) ≤ 2C / (n + 1)` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 68 declarations.

## PR 375 (preparation): split the upper extension of a Kuhn simplex (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Combinatorics/Tucker/Labels.lean`, through `Tucker/Lemma.lean`, `Topology/BorsukUlam.lean` and `MeasureTheory/Measure/HamSandwich.lean` used by `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean` (Scottish Book Problem 123); client files unchanged. In `Combinatorics/Tucker/Kuhn.lean` the proof of `Tucker.IsKSimplex.eq_hi_add_single_of_insert` 28 → 5 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Tucker.eq_add_single_of_forall_ne` | if `p` agrees with `q` off `j` and `p j = q j + 1`, then `p = q + e_j` (any index type) |
| `Tucker.IsKSimplex.apply_eq_hi_of_insert` | a new point above `hi` agreeing with the simplex on its constant coordinates other than `j` equals `hi` off `j` |
| `Tucker.IsKSimplex.apply_eq_hi_add_one_of_insert` | a new point above `hi` that equals `hi` off a constant coordinate `j` has `p j = hi j + 1` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 71 declarations.

## PR 376 (preparation): split the rescaling step of the separation bound (2026-11-24, not sent)

Clients: `Funktor/ScottishBook41.lean` (Scottish Book Problem 41, Mazur's question on spaces containing all 2-dimensional spaces); client files unchanged. In `Analysis/Normed/Module/SeparatedFamily.lean` the proof of `NormedSpace.le_mul_of_forall_le_sub_one` 28 → 20 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LinearMap.norm_le_norm_inv_smul_apply` | if `a ‖x‖ ≤ ‖T x‖` for all `x` and `0 < a`, then `‖x‖ ≤ ‖(a⁻¹ • T) x‖` |
| `LinearMap.norm_inv_smul_apply_le` | if `‖T x‖ ≤ b ‖x‖` for all `x` and `0 < a`, then `‖(a⁻¹ • T) x‖ ≤ (b / a) ‖x‖` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 13 declarations.

## PR 377 (preparation): sign-flip involution for the vanishing polarization coefficient (2026-11-24, not sent)

Clients: `Funktor/ScottishBook73.lean` (Scottish Book Problem 73, Martin's polarization bound); client files unchanged. In `Analysis/Normed/Module/Multilinear/Polarization.lean` the proof of `ContinuousMultilinearMap.sum_boolSign_mul_prod_eq_zero` 28 → 10 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousMultilinearMap.involutive_update_not` | flipping coordinate `j` of a boolean function `ε : α → Bool` is an involution |
| `ContinuousMultilinearMap.prod_boolSign_update_not` | flipping coordinate `j` negates `Π_i boolSign (ε i)` |
| `ContinuousMultilinearMap.sum_eq_zero_of_update_not_eq_neg` | a real sum over `α → Bool` whose summand changes sign under the flip of one coordinate vanishes |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 378 (preparation): norm bound of the weighted coordinate operator into ℓ² (2026-11-24, not sent)

Clients: `Funktor/ScottishBook89OtherSpaces.lean` (Scottish Book Problem 89, second question, separable spaces); client files unchanged. In `Analysis/Normed/Lp/SeparableToL2.lean` the proof of `StrongDual.toLp2` 28 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `StrongDual.tsum_norm_half_pow_mul_apply_rpow_two_le` | for functionals `g k` of norm `≤ 1`, `Σₖ ‖(1/2)ᵏ g k x‖² ≤ 4/3 · ‖x‖²` |
| `StrongDual.norm_le_two_mul_of_forall_apply_eq` | a vector `v ∈ ℓ²` with coordinates `(1/2)ᵏ g k x` has `‖v‖ ≤ 2 ‖x‖` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 379 (preparation): bounded geometric sums in Weyl's estimate for one character (2026-11-24, not sent)

Clients: `Funktor/ScottishBook152.lean` (Scottish Book Problem 152, lattice points in a moving disc); client files unchanged. In `Analysis/Fourier/WeylTorus.lean` the proof of `TorusWeyl.tendsto_avg_chi` 28 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `norm_geom_sum_le_of_norm_le_one` | in a normed division ring, `‖r‖ ≤ 1`, `r ≠ 1` give `‖Σ_{n<N} rⁿ‖ ≤ 2 / ‖r - 1‖` |
| `tendsto_inv_natCast_mul_of_norm_le` | over `RCLike 𝕜`, a bounded sequence `s` satisfies `s N / N → 0` |
| `TorusWeyl.tendsto_avg_of_forall_eq_one` | the Cesàro averages of a function identically `1` tend to `1` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 39 declarations.

## PR 380 (preparation): increasing or reflected homeomorphisms in Schreier's property for [0, 1] (2026-11-24, not sent)

Clients: `Funktor/ScottishBook111.lean` (Scottish Book Problem 111, homeomorphisms of the interval); client files unchanged. In `Topology/Order/UnitIntervalSchreier.lean` the proof of `unitInterval.exists_finite_closure_of_countable` 27 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `unitInterval.exists_realHom_eq_or_eq_mul_symm` | every homeomorphism `h` of `[0, 1]` is `realHom e` or `realHom e * symmHomeomorph` for some `e : ℝ ≃o ℝ` |
| `Subgroup.mem_closure_image_union_singleton` | if `φ g = h` or `φ g = h * ρ` with `g ∈ closure s`, then `h ∈ closure (φ '' s ∪ {ρ})` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 8 declarations.

## PR 381 (preparation): split the proof that the midpoint lies in every metric center set (2026-11-24, not sent)

Clients: `Funktor/ScottishBook69.lean` (Scottish Book Problem 69, metric centers and the hyperbolic plane); client files unchanged. In `Topology/MetricSpace/MetricCenter.lean` the proof of `Metric.midpoint_mem_centerSets` 27 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.add_sub_mem_centerSets` | in a normed group each set `Rₙ` of the pair `(a, b)` is invariant under the reflection `x ↦ a + b - x` (an isometry swapping `a` and `b`) |
| `Metric.midpoint_mem_centerSets_zero` | the midpoint of `a, b` lies on the metric segment `R₀` |
| `Metric.dist_midpoint_le_diam_div_two` | if a bounded set contains `x` and `a + b - x`, the midpoint of `a, b` is within half its diameter of `x` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 29 declarations.

## PR 382 (preparation): split the proof of cancellation of squares for compact metric spaces (2026-11-24, not sent)

Clients: `Funktor/ScottishBook77Compact.lean` (Scottish Book Problem 77 (b) for compact spaces, Lytchak's Theorem A for `n = 2`); client files unchanged. In `Topology/MetricSpace/L2Splitting/Cancellation.lean` the proof of `Metric.L2Splitting.nonempty_isometryEquiv_of_sq` 27 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.L2Splitting.eventually_dist_toGHSpace_range_approx_lt` | for `ε → 0⁺` the fibre of `approx ε` is eventually within Gromov-Hausdorff distance `η` of the space |
| `Metric.L2Splitting.toGHSpace_eq_of_typeMultiset_eq` | nonempty compact metric spaces with equal type multisets at all levels have the same Gromov-Hausdorff class |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 18 declarations.

## PR 383 (preparation): split the proof of Kulesza's Lemma 1.3.1 for open covers (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space `E3`); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.exists_uncountablyFull_V_subset` 27 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `KuleszaSpace.map_range_conc_append_singleton` | the first `|p| + 1 + t` values of the sequence `p ++ [b]` followed by `d` are `p ++ b :: (d 0, …, d (t - 1))` |
| `KuleszaSpace.exists_preimage_V_subset` | for an open cover of `E3`, every sequence has a basic neighbourhood `V t σ` inside some member |
| `KuleszaSpace.preimage_V_subset_of_map_range_eq` | if `σ` agrees with `τ` on the first `s ≥ t` indices and `V t τ ⊆ W`, then `V s σ ⊆ W` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 90 declarations.

## PR 384 (preparation): split the proof that the unit square has covering dimension above 1 (2026-11-24, not sent)

Clients: no client in `Funktor/` (library result, imported only by `FormalConjecturesForMathlib.lean`; background for the dimension-theory cluster in `blueprint/TEORIE.md`, no Scottish Book problem directly); client files unchanged. In `Topology/LebesgueCoveringDimensionSquare.lean` the proof of `unitInterval.not_hasLebesgueCoveringDimensionLE_square_one` 27 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Metric.dist_lt_add_of_subset_ball` | two points of a set contained in a ball of radius `r` are at distance `< r + r` |
| `Set.Finite.card_filter_toFinset_le_of_encard_le` | for a finite set `s`, `{x ∈ s | P x}.encard ≤ n` gives `(s.toFinset.filter P).card ≤ n` |
| `HasLebesgueCoveringDimensionLE.exists_finset_dist_lt` | a compact pseudometric space of covering dimension `≤ n` has, for each `ε > 0`, a finite open cover by sets of diameter `< ε` of order `≤ n + 1` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 33 declarations.

## PR 385 (preparation): split the 2πℤ constancy lemma in SphereLift (2026-11-24, not sent)

Clients: `Funktor/ScottishBook46.lean`, `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook135.lean` (Scottish Book Problems 46, 123 and 135); client files unchanged. In `Topology/Homotopy/SphereLift.lean` the proof of `SphereLift.eq_of_two_pi_int` 27 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsPreconnected.apply_eq_of_mapsTo_of_exists_notMem` | a function continuous on a preconnected set with values in a set `T ⊆ ℝ` that misses a point strictly between any two of its elements is constant there |
| `SphereLift.exists_mem_Ioo_ne_int_mul_two_pi` | if `n · 2π < m · 2π` (`n m : ℤ`), then `n · 2π + π` lies strictly between them and is not an integer multiple of `2π` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 53 declarations.

## PR 386 (preparation): split the fragmentation lemma for circle lifts (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Homeomorph/Circle/Simple.lean`, imported by `Funktor/ScottishBook29Circle.lean` (Scottish Book Problem 29); client files unchanged. In `Topology/Homeomorph/Circle/Main.lean` the proof of `HomeoCircle.Frag.frag` 27 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.F1.exists_cutoff_Ioo` | for an order automorphism `σ` of `(a, b)` and a point `z`, some order automorphism of `(a, b)` equals `σ` up to `z` and the identity from some point `S` on (`F1.exists_cutoff` conjugated by `(a, b) ≃o ℝ`) |
| `HomeoCircle.Frag.exists_mem_L_eqOn_suppIn` | a lift fixing `α` (and `α + 1`) agrees on `[α, z]`, `z ∈ (α, α + 1)`, with a lift supported in `(α, s) + ℤ` for some `s < α + 1` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 387 (preparation): split the weak Banach–Saks theorem for `c` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook48.lean` (Scottish Book Problem 48); client files unchanged. In `Topology/ContinuousMap/OnePointNatCesaro.lean` the proof of `ContinuousMap.exists_strictMono_cesaro_tendsto_zero` 27 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `tendsto_natCast_inv_smul_zero_of_norm_le` | if `‖u k‖ ≤ C` for all `k` in a real normed space, then `k⁻¹ • u k → 0` |
| `StrictMono.sum_range_one_half_pow_le_two` | for strictly increasing `ψ : ℕ → ℕ`, `∑ i < k, (1/2)^(ψ i) ≤ 2` |
| `ContinuousMap.exists_lt_abs_le_of_far_from_infty` | for a pointwise null sequence `g n` in `C(ℕ ∪ {∞}, ℝ)` and tolerances `ε m > 0`, every `a` has some `n > a` with `|g n ∞| ≤ ε a` and `|g n p| ≤ ε a` wherever some `g m`, `m ≤ a`, is more than `ε m` away from `g m ∞` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 388 (preparation): split clopen separation by countable clopen covers (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/MetricSpace/KuleszaSpace.lean`, `Funktor/ScottishBook127.lean`, `Funktor/P127/ClopenSeparation.lean` (both used by `Funktor/P127/Kulesza.lean`) (Scottish Book Problem 127); client files unchanged. In `Topology/ClopenSeparation.lean` the proof of `exists_isClopen_of_countable_cover` 27 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.preimage_nat_find_singleton` | for a countable cover `c : ℕ → Set α`, the fiber over `n` of the first-index function `x ↦ Nat.find (x ∈ c ·)` is `c n \ ⋃ j < n, c j` |
| `isLocallyConstant_nat_find_of_isClopen` | the first-index function of a countable clopen cover is locally constant |
| `IsLocallyConstant.exists_isClopen_of_mem` | a locally constant choice `k` with `x ∈ c (k x)` of members of a cover, each missing `F` or missing `G`, yields a clopen set containing `F` and missing `G` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 389 (preparation): split the continuum bound on the closure of a countable set (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib.Topology.Algebra.Group.BaireProduct` (and through it `Topology.Algebra.Group.NilpotentByCountable`, `Topology.Algebra.Group.ThreeHomomorphisms`, `Funktor.Open.P45.Baire`, `Funktor.Open.P45.NilpotentByCountable`, `Funktor.Open.P45.Three`; Scottish Book Problem 45); client files unchanged. In `Topology/Baire/KuratowskiPartitionContinuum.lean` the proof of `continuum_le_mk_image_closure_inter` 27 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `dense_preimage_val_closure` | a set `D` is dense in its closure (as a subtype) |
| `isNowhereDense_preimage_val_inter_preimage_singleton` | if `D ⊆ s`, `h` is continuous on `s` and near every point of `D` there is a point of `D` with a different value of `h`, then in `closure D` the fibres of `h` meet the trace of `s` in nowhere dense sets |
| `Set.Countable.polishSpace_closure` | the closure of a countable set in a complete metric space is a Polish space |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 390 (preparation): split the step from n+1 to n variables in the Bertini theorem (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.RealStep` and `Funktor.Open.P20_1.Main` (and through `RealStep` `Funktor.Open.P20_1.RealMain`; Scottish Book Problem 20.1); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Upper.lean` the proof of `Bertini.exists_linear_step` 27 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Polynomial.irreducible_C_mul_iff_of_isUnit` | multiplying a polynomial by a constant unit does not change its irreducibility |
| `Bertini.exists_irreducible_hyperplane_of_leadingCoeff_eq_C` | an irreducible polynomial in `y` whose leading coefficient is a non-zero constant stays irreducible under `hyperHom a₀ c t₀` for some `c, t₀` (over an algebraically closed field of characteristic zero) |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 12 declarations.

## PR 391 (preparation): split the choice of a direction of top degree (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Upper` (and through it `Bertini.RealStep`, `Funktor.Open.P20_1.Main`, `Funktor.Open.P20_1.RealMain`; Scottish Book Problem 20.1); client files unchanged. In `RingTheory/MvPolynomial/Bertini/Monic.lean` the proof of `Bertini.exists_lineHom_coeff_ne_zero_of_infinite` 27 → 9 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MvPolynomial.exists_forall_mem_eval_ne_zero` | a nonzero multivariate polynomial over a domain does not vanish at some point with all coordinates in a given infinite set |
| `Bertini.sum_monomial_filter_totalDegree_ne_zero` | the part of top degree `f.totalDegree` of a nonzero polynomial `f` is nonzero |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 20 declarations.

## PR 392 (preparation): split the decomposition of a signed atom of P(ℕ)/fin (2026-11-24, not sent)

Clients: `Funktor.P13.Rudin` (and through it `Funktor.ScottishBook13CH`; Scottish Book Problem 13, a nontrivial automorphism of `P(ℕ)/fin` under CH); client files unchanged. In `Order/BooleanAlgebra/PowersetNatModFinite.lean` the proof of `PowersetNatModFinite.setOf_forall_mem_eq_biUnion` 27 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `PowersetNatModFinite.biUnion_lev_inter` | the union of `lev c N t ∩ A` over patterns `t` satisfying `P` is the set of points of `A` whose own pattern satisfies `P` |
| `PowersetNatModFinite.compat_pat_iff` | the pattern of `n` is compatible with `l` iff `n ∈ c (idx f q.1) ↔ q.2 = true` for every entry `q` of `l` in `range f` with index `< N` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 74 declarations.

## PR 393 (preparation): lemmas for the generic direction in Oxtoby-Ulam cuts (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Step` (and through `Phase` and `Euclid` the Oxtoby-Ulam theorem behind Scottish Book Problems 139 and 170); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.exists_generic` 27 → 19 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.abs_sub_lt_of_mem_ball` | if `w ∈ ball c r` in `ι → ℝ`, then `|w j - c j| < r` for every coordinate `j` |
| `OxtobyUlam.abs_div_le_two_mul_of_half_lt` | if `1 / 2 < b` and `|a| ≤ s`, then `|a / b| ≤ 2 * s` |
| `OxtobyUlam.measure_add_dotProduct_eq_eq_zero` | if all level sets of `x ↦ w ⬝ᵥ x` are `m`-null and `w i ≠ 0`, so are those of `x ↦ x i + v ⬝ᵥ x` with `v = w / w i`, `v i = 0` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 50 declarations.

## PR 394 (preparation): lemmas for Rao's theorem on products of discrete σ-algebras (2026-11-24, not sent)

Clients: `Funktor.ScottishBook99` (Scottish Book Problem 99, Rao's theorem under CH); client files unchanged. In `MeasureTheory/MeasurableSpace/Rao.lean` the proof of `DiscreteMeasurableSpace.prod_of_mk_le_aleph_one` 27 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.sep_le_union_sep_lt` | for maps `f g` into a linear order, `{p ∈ s | f p ≤ g p} ∪ {p ∈ s | g p < f p} = s` |
| `DiscreteMeasurableSpace.prod_of_countable_setOf_le` | if `α`, `β` are discrete and countably separated and map into a linear order by `φ`, `ψ` with countable sublevel sets, then the product σ-algebra on `α × β` is discrete |
| `Cardinal.exists_injective_countable_setOf_le_of_mk_le_aleph_one` | a type of cardinality at most `ℵ₁` injects into `(ℵ₁).ord.ToType` with countable sublevel sets `{x | φ x ≤ t}` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 10 declarations.

## PR 395 (preparation): lemmas for separable ranges of Borel maps on Polish spaces (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib.Topology.Baire.KuratowskiPartition` and `FormalConjecturesForMathlib.Topology.Algebra.Group.BorelProduct` (through them `Funktor/Open/P45/Borel.lean` and `Funktor/Open/P45/Baire.lean`, Scottish Book Problem 45); client files unchanged. In `MeasureTheory/Constructions/Polish/SeparableRange.lean` the proof of `Measurable.isSeparable_range_of_polishSpace` 27 → 16 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Set.exists_forall_apply_eq_of_subset_range` | if `D ⊆ range f`, then `f` has a right inverse `c` on `D` with `c y = x₀` for `y ∉ D` |
| `Set.not_countable_range_comp_of_forall_apply_eq` | if `f (c y) = y` on an uncountable set `D`, then `range (c ∘ f)` is uncountable |
| `Metric.measurableSet_preimage_of_pairwise_le_dist` | in a metric space, a map constant off an `ε`-separated set (`ε > 0`) has measurable preimages of all sets |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 396 (preparation): character sums for the Sylvester-Hadamard matrix (2026-11-24, not sent)

Clients: `Funktor.P130.NonSidon` (Scottish Book Problem 130, via `Funktor/ScottishBook130.lean`); client files unchanged. In `LinearAlgebra/Matrix/Sylvester.lean` the proof of `Matrix.sylvester_mul_self` 27 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Matrix.sylvester_apply_mul_sylvester_apply` | `sylvester q R a c * sylvester q R c b = sylvester q R (a + b) c` |
| `Matrix.sum_sylvester_apply` | orthogonality of characters of `(ZMod 2) ^ q`: `∑ c, sylvester q R d c = if d = 0 then 2 ^ q else 0` |

Build and axioms as for PR 357; `#lint` on a copy of the file: 0 errors in 15 declarations.

## PR 397 (preparation): split the proof of `OxtobyUlam.Inv.step` (2026-11-24, not sent)

Clients: `OxtobyUlam.Phase` imports this file directly; through `Construct`, `Compare` and `Euclid` it reaches `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean` (Scottish Book Problem 139) and `Funktor/ScottishBook170Main.lean` (Scottish Book Problem 170, the Oxtoby-Ulam theorem); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Step.lean` the proof of `OxtobyUlam.Inv.step` 149 → 45 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `List.forall_length_le_add_one` | a property of all words of length at most `K + 1` follows from the words of length at most `K` and the words `b :: t` with `t` of length `K` |
| `Homeomorph.symm_trans_image` | `(G.symm.trans χ) '' S = χ '' (G ⁻¹' S)` |
| `OxtobyUlam.mul_div_mem_Ioo_of_add_eq` | for `A, r₁, r₂ > 0` and `B = r₁ + r₂`, the share `A r₁ / B` lies in `Ioo 0 A` |
| `OxtobyUlam.cst_add_le_cst_succ` | `cst K + 2 (1/2)^(K+3) cst K ≤ cst (K + 1)` |
| `OxtobyUlam.ratio_step_children_cst` | `ratio_step_children` with error `(1/2)^(K+3)` and ratio bounds `cst K` → `cst (K + 1)` |
| `OxtobyUlam.measure_image_box_cons_bdry_null` | the boundary of a child is null when the parent's boundary and the wall are null |
| `OxtobyUlam.exists_homeomorph_split_boxes` | a homeomorphism fixing the complement of the open cube keeps the boxes of level at most `K` and their boundaries, and pulls the children of each box of level `K` back to two sets with null common wall that share the box's mass, the first within `ζ t` of `α t` |
| `OxtobyUlam.Inv.succ_of_children` | the invariant at level `K + 1` follows from the invariant at `K`, the kept cells and boundaries of level at most `K`, null walls, and the ratio bound `cst (K + 1)` on the children |

Build `--wfail` of the module and its clients (one build for PRs 397–413: the 17 changed modules and every module of the repository that imports them, 27 modules, 9261 jobs, 0 warnings; client axioms: all 111 theorems of the 11 client modules in `Funktor/` standard); standard axioms; `#lint` on a copy of the file: 0 errors in 47 declarations.

## PR 398 (preparation): approximate cut assembled from sweep and strip lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/MeasureTheory/Measure/OxtobyUlam/Step.lean` and through it (`Phase`, `Construct`, `Compare`, `Euclid`) `Funktor/ScottishBook170Main.lean`, `Funktor/ScottishBook139CompactGroup.lean`, `Funktor/ScottishBook139Sequence.lean` (Scottish Book Problems 170, Oxtoby–Ulam type theorem, and 139, von Neumann's theorem); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.exists_cut` 127 → 40 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.continuous_measureReal_inter_le` | if `L` has no atoms under a finite `m`, then `t ↦ m.real (S ∩ {L ≤ t})` is continuous for every `S` |
| `OxtobyUlam.exists_generic_abs_dotProduct_le` | a direction `v` with `v i = 0`, `\|v ⬝ᵥ x\| ≤ s` on the slab `lo ≤ x ≤ hi` (off `i`), and all hyperplanes `{x i + v ⬝ᵥ x = t}` `m`-null |
| `OxtobyUlam.measureReal_inter_add_dotProduct_le_le` | if `\|v ⬝ᵥ x\| ≤ s` on `T ⊆ S` and `t + s ≤ u`, then `m(T ∩ {x i + v ⬝ᵥ x ≤ t}) ≤ m(S ∩ {x i ≤ u})` |
| `OxtobyUlam.measureReal_le_add_add_of_abs_dotProduct_le` | if `\|v ⬝ᵥ x\| ≤ s` on `B`, `f ≤ 1`, `u ≤ t - s`: `m(B) ≤ m(B ∩ {f = 1} ∩ {x i + v ⬝ᵥ x ≤ t}) + m(B ∩ {f < 1}) + m(B ∩ {u ≤ x i})` |
| `OxtobyUlam.sub_dotProduct_mem_Ioo_of_kappa_pos` | if `\|v ⬝ᵥ x\| ≤ s` on the slab and `lo i + s < t < hi i - s`, then `t - v ⬝ᵥ x ∈ (lo i, hi i)` wherever `κ x > 0` |
| `OxtobyUlam.exists_strip_collar_lt` | in a box with null boundary there are arbitrarily small `δ > 0` with all face strips of width `δ` and the collar `{κ < 1}` of mass `< ε` |
| `OxtobyUlam.measureReal_le_cutFun_mem_Icc` | the mass below the graph lies between `m(B ∩ {κ = 1} ∩ {x i + v ⬝ᵥ x ≤ t})` and that plus `m(B ∩ {κ < 1})` |
| `OxtobyUlam.exists_pos_le_four_mul_le` | for `0 < ζ` and `0 < α < M` there is `0 < z ≤ ζ` with `4z ≤ α` and `4z ≤ M - α` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 58 declarations.

## PR 399 (preparation): split the dimension count for separated families of subspaces (2026-11-24, not sent)

Clients: `Funktor/ScottishBook41.lean` (Scottish Book, Problem 41, Mazur: does some `3`-dimensional space contain all `2`-dimensional ones); client files unchanged. In `Analysis/Normed/Module/SeparatedFamily.lean` the proof of `NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt` 106 → 37 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `dimH_le_finrank_of_dist_le_mul` | if `dist a b ≤ K * dist (g a) (g b)` on `s` with `g` into a finite-dimensional real normed space `G`, then `dimH s ≤ finrank ℝ G` |
| `dimH_le_of_forall_dimH_fiber_le` | if every fiber `{t ∈ s \| f t = i}` of a map to a countable type has `dimH ≤ m`, then `dimH s ≤ m` |
| `Submodule.finrank_continuousLinearMap_of_isCompl` | for complements `V`, `U` of `W`: `finrank (U →L[𝕜] W) = finrank V * (finrank E - finrank V)` |
| `Submodule.norm_projection_apply_sub_self_le` | for complements `V`, `V'` of `W` with graph maps `A, A' : U → W`, and `v ∈ V`: `‖P_{V'} v - v‖ ≤ ‖π_U‖ * dist A A' * ‖v‖` |
| `Submodule.dimH_le_of_isCompl_of_norm_projection_sub_le` | `k`-dimensional complements `V t` of `W` whose parameter satisfies `dist a b ≤ C * ε` when the projection onto `V b` moves `V a` by `≤ ε` have `dimH ≤ k * (finrank E - k)` |
| `NormedSpace.le_mul_of_norm_sub_le_of_forall_le_sub_one` | a linear map moving one isometric copy by `≤ ε` into another, plus Banach–Mazur separation `c * D ≤ μ - 1` and `D ≤ 2`, gives `D ≤ (4 / c + 4) * ε` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 19 declarations.

## PR 400 (preparation): split the invariant additive extension of an outer measure (2026-11-24, not sent)

Clients: `Funktor/ScottishBook169.lean` (Scottish Book Problem 169, invariant finitely additive extension of a measure); client files unchanged. In `MeasureTheory/OuterMeasure/InvariantExtension.lean` the proof of `MeasureTheory.OuterMeasure.exists_invariant_additive_extension` 84 → 13 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MeasureTheory.OuterMeasure.measurePreserving_toMeasure_of_forall_image_eq` | a permutation preserving an outer measure `μ` preserves `μ.toMeasure` on the Carathéodory σ-algebra |
| `MeasureTheory.indicator_one_mem_boundedFiniteSupport_of_lt_top` | the indicator of a set of finite outer measure lies in `boundedFiniteSupport ν` |
| `MeasureTheory.indicatorExtension` (def) | the set function `A ↦ M (1_A)` if `ν A < ∞`, `∞` otherwise, for `M : boundedFiniteSupport ν →+ ℝ` |
| `MeasureTheory.indicatorExtension_empty` | the induced set function vanishes on `∅` |
| `MeasureTheory.indicatorExtension_union` | for positive `M` the induced set function is finitely additive |
| `MeasureTheory.indicatorExtension_image` | for `M` invariant under a measure-preserving permutation `σ`, the set function is `σ`-invariant |
| `MeasureTheory.indicatorExtension_of_measurableSet` | if `M` agrees with the integral on integrable functions, the set function equals `ν` on measurable sets |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 30 declarations.

## PR 401 (preparation): split the induction step of the box packing into cubes (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10_1.lean` (Scottish Book problem 10.1, the "sack of potatoes": convex bodies of bounded diameter and total volume fit disjointly into a cube), via `BoxPacking.exists_cube`; client files unchanged. In `Geometry/BoxPacking/Cubes.lean` the proof of `BoxPacking.cubePacking_succ` 81 → 40 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoxPacking.exists_lt_and_le_add_one` | if `b j n ≤ X j` with `X j ≥ 0`, then some `N j` satisfies `b j n < N j` and `N j ≤ X j + 1` (namely `⌊X j⌋₊ + 1`) |
| `BoxPacking.exists_stack_slabs` | `N j` slabs of height `s 2⁻ʲ` of total height `≤ H` stack by next fit into columns `[0, 2s)` with indices `≤ H / s`, disjointly within each column |
| `BoxPacking.le_div_mul_add_of_mul_le` | for `s > 0`, `s x ≤ a V + b s` implies `x ≤ (a / s) V + b` |
| `BoxPacking.cons_nonneg_and_add_le` | `Fin.cons a τ` puts a box with sides `r` into `[0, c]ᵏ⁺¹` if `[a, a + h] ⊆ [0, c]`, `r 0 ≤ h` and `τ` puts `Fin.tail r` into `[0, c]ᵏ` |
| `BoxPacking.disjoint_box_cons_of_le` | boxes `cons a τ`, `cons b σ` are disjoint if `[a, a + h)`, `[b, b + h')` (with `h, h'` at least the first sides) are disjoint or the cross sections are disjoint |
| `BoxPacking.disjoint_box_of_pos` | two boxes are disjoint if they are disjoint whenever both have a positive `j`-th side |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 36 declarations.

## PR 402 (preparation): split the concentration of the Landau kernel (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LandauKernelContDiff.lean` and `Funktor/P14/Polynomial.lean` (through `Funktor/P14/Approx.lean`, imported by `Funktor/ScottishBook14.lean`, Scottish Book Problem 14); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `LandauKernel.tendsto_tailMass_div` 29 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `tendsto_natCast_mul_pow_add_pow_of_abs_lt_one` | for `|q| < 1`, `N qᴺ + qᴺ → 0` |
| `LandauKernel.tailMass_div_mass_le` | for `0 ≤ e ≤ 1`, `tailMass N e / mass N ≤ 8/3 (N qᴺ + qᴺ)` with `q = 1 - e²` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 41 declarations.

## PR 403 (preparation): split Martin's bound for symmetric multilinear maps (2026-11-24, not sent)

Clients: `Funktor/ScottishBook73.lean` (Scottish Book Problem 73); client files unchanged. In `Analysis/Normed/Module/Multilinear/Polarization.lean` the proof of `ContinuousMultilinearMap.opNorm_le_of_forall_norm_apply_diag_le` 28 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `ContinuousMultilinearMap.norm_apply_le_of_forall_norm_le_one` | if `‖F u‖ ≤ C` whenever all `‖uᵢ‖ ≤ 1`, then `‖F m‖ ≤ C · Π ‖mᵢ‖` for `m` with nonzero coordinates |
| `ContinuousMultilinearMap.opNorm_le_of_forall_norm_le_one` | a real continuous multilinear map bounded by `C ≥ 0` on the product of unit balls has `‖F‖ ≤ C` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 404 (preparation): split the isometry invariance of the metric center sets (2026-11-24, not sent)

Clients: `Funktor/ScottishBook69.lean` (Scottish Book Problem 69); client files unchanged. In `Topology/MetricSpace/MetricCenter.lean` the proof of `IsometryEquiv.centerSets_image` 27 → 7 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `IsometryEquiv.image_setOf_dist_add_dist_eq` | an isometry maps the metric segment between `p, q` onto the metric segment between `φ p, φ q` |
| `IsometryEquiv.image_setOf_forall_dist_le` | `φ '' {x ∈ s | ∀ y ∈ s, d(x, y) ≤ r} = {x ∈ φ '' s | ∀ y ∈ φ '' s, d(x, y) ≤ r}` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 405 (preparation): split the central commutation step for three homomorphisms (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean` (imported by `Funktor/Open/P45/Three.lean`, Scottish Book Problem 45); client files unchanged. In `GroupTheory/ThreeHomomorphisms.lean` the proof of `MonoidHom.mul_mul_eq_one_and_commute_of_commute` 27 → 11 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `MonoidHom.commute_of_eventually_inv_mul_mul_eq` | if `(c x)⁻¹ w (c x) = k` for `l`-many `x` (`l` nontrivial, right-invariant), then `k` commutes with the range of `c` |
| `MonoidHom.eventually_inv_mul_mul_eq_of_commute` | if `a * b * c = 1` on a large set and `a g` commutes with the range of `a`, then `(c x)⁻¹ (b g) (c x) = (a g)⁻¹ (c g)⁻¹` for `l`-many `x` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 55 declarations.

## PR 406 (preparation): inserting disjoint points into a finset and the up neighbours of a happy simplex (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Topology/BorsukUlam.lean` (Borsuk–Ulam theorem), imported by `FormalConjecturesForMathlib/MeasureTheory/Measure/HamSandwich.lean` and through it `Funktor/ScottishBook123.lean`, `Funktor/ScottishBook123General.lean`, Problem 123 of the Scottish Book (the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Lemma.lean` the proof of `Tucker.card_up` 27 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Finset.card_image_insert_of_disjoint` | if `t` is disjoint from `s`, the finsets `insert p s` for `p ∈ t` are pairwise distinct, so there are `#t` of them |
| `Tucker.filter_up_eq_image` | for `σ` in the grid, the happy up neighbours of `σ` are exactly the simplices `insert p σ` for the grid points `p ∉ σ` such that `insert p σ` is a Kuhn simplex whose signs are among the labels of `σ` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 49 declarations.

## PR 407 (preparation): the bottom extension `lo - e_j` of a Kuhn simplex (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Combinatorics/Tucker/Labels.lean`, through it `Combinatorics/Tucker/Lemma.lean` (Tucker's lemma), `Topology/BorsukUlam.lean` and `MeasureTheory/Measure/HamSandwich.lean`, used by `Funktor/ScottishBook123.lean` and `Funktor/ScottishBook123General.lean`, Problem 123 of the Scottish Book (the ham sandwich theorem); client files unchanged. In `Combinatorics/Tucker/Kuhn.lean` the proof of `Tucker.IsKSimplex.eq_lo_sub_single_of_insert` 27 → 5 lines; the statement is unchanged; the module docstring names the new lemmas (mirroring the existing `hi + e_j` case).

| Declaration | Content |
|---|---|
| `Tucker.eq_sub_single_of_forall_ne` | if `p` agrees with `q` off `j` and `p j = q j - 1`, then `p = q - e_j` |
| `Tucker.IsKSimplex.apply_eq_lo_of_insert` | a point `p ≤ lo` extending a Kuhn simplex and agreeing with it on its constant coordinates other than `j` agrees with `lo` off `j` |
| `Tucker.IsKSimplex.apply_eq_lo_sub_one_of_insert` | a new point `p ≤ lo` extending a Kuhn simplex and agreeing with `lo` off a constant coordinate `j` satisfies `p j = lo j - 1` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 74 declarations.

## PR 408 (preparation): limits of `v(x) log(x - a)^j / log(x - a)^js` as `x → a⁺` (2026-11-24, not sent)

Clients: `Funktor/ScottishBook109.lean`, Problem 109 of the Scottish Book (algebraic independence of `log(x - a₀), …, log(x - a_{m-1})`); client files unchanged. In `Analysis/SpecialFunctions/Log/AlgebraicIndependence.lean` the proof of `LogIndependence.tendsto_dominated_term` 27 → 15 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LogIndependence.tendsto_mul_log_pow_mul_inv_self` | if `v → c` as `x → a⁺`, then `v(x) log(x - a)^j / log(x - a)^j → c` |
| `LogIndependence.tendsto_mul_log_pow_mul_inv_of_lt` | if `v → c` as `x → a⁺` and `j < js`, then `v(x) log(x - a)^j / log(x - a)^js → 0` |
| `LogIndependence.tendsto_pow_mul_mul_log_pow_mul_inv` | if `v → c` as `x → a⁺` and `e ≠ 0`, then `(x - a)^e v(x) log(x - a)^j / log(x - a)^js → 0` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 21 declarations.

## PR 409 (preparation): linearly independent sums of geometric series in a Banach space (2026-11-24, not sent)

Clients: `Funktor/Open/P56/GeneralMain.lean` and `Funktor/Open/P56/CardBanach.lean`, Problem 56 of the Scottish Book (counterexamples in every infinite-dimensional Banach space of cardinality at most the continuum); client files unchanged. In `Analysis/Normed/Module/HamelRank.lean` the proof of `continuum_le_rank_of_not_finiteDimensional` 27 → 6 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HamelRank.summable_pow_smul_of_norm_eq_one` | in a Banach space, if `|r| < 1` and every `e n` is a unit vector, then `∑ rⁿ e n` converges |
| `HamelRank.evalSeq_tsum_smul` | if `f n (e k) = 0` for `n < k`, the functionals `f m` map a convergent series `∑ aₙ e n` to the lower triangular transform of `a` with coefficients `f m (e n)` |
| `HamelRank.linearIndependent_tsum_pow_smul` | for unit vectors `e n` and functionals with `f n (e n) = 1`, `f n (e k) = 0` for `n < k`, the vectors `∑ rⁿ e n`, `0 < r < 1`, are linearly independent |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 410 (preparation): split the discrete Parseval identity (2026-11-24, not sent)

Clients: `Funktor/ScottishBook88.lean` (Scottish Book Problem 88, negative answer via an explicit sequence); client files unchanged. In `Analysis/Fourier/DiscreteHankel.lean` the proof of `IsPrimitiveRoot.sum_norm_dft_sq` 27 → 8 lines; the statement is unchanged; the module docstring names the new lemmas. The proof of `IsPrimitiveRoot.sum_sum_mul_pow_sub_add` now reuses `sum_sum_mul_pow_sub_add_of_le` (statement unchanged).

| Declaration | Content |
|---|---|
| `IsPrimitiveRoot.mul_conj_sum_mul_pow` | for `M ≤ L`, `(∑_m c_m ω^{tm}) · conj(∑_m c_m ω^{tm}) = ∑_{m,m'} c_m conj(c_{m'}) ω^{t(L-m'+m)}` |
| `IsPrimitiveRoot.sum_sum_mul_pow_sub_add_of_le` | orthogonality on a shorter range: for `M ≤ L`, `j < M`, `∑_{t<L} ∑_{s<M} c_s ω^{t(L-s+j)} = L c_j` |
| `IsPrimitiveRoot.sum_sum_sum_mul_pow_sub_add` | for `M ≤ L`, `∑_{t<L} ∑_{m,m'<M} d_{m,m'} ω^{t(L-m'+m)} = L ∑_{m<M} d_{m,m}` (only the diagonal survives) |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 14 declarations.

## PR 411 (preparation): split Kulesza's Lemma 1.3.2 step (2026-11-24, not sent)

Clients: `Funktor/P127/Kulesza.lean` and through it `Funktor/P127/ClopenSeparation.lean` (Scottish Book Problems 127 and 133, negative answers via Kulesza's space); client files unchanged. In `Topology/MetricSpace/KuleszaSpace.lean` the proof of `KuleszaSpace.exists_step` 26 → 22 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `exists_notMem_forall_mem_of_inter_nonempty` | if every nonempty open set meets `Bᶜ`, two meeting open sets `W true`, `W false` have a common point outside `B` |
| `mem_apply_of_mem_union_of_eq_empty` | a point of `W true ∪ W false` lies in every `W j` with `j ≠ j₀` when `W j₀ = ∅` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 92 declarations.

## PR 412 (preparation): split the contraction of an open interval (2026-11-24, not sent)

Clients: `Topology/Homeomorph/Circle/Main.lean`, `Topology/Homeomorph/Circle/Simple.lean` and `Funktor/ScottishBook29Circle.lean` (Scottish Book Problem 29, the circle case); client files unchanged. In `Topology/Homeomorph/Circle/Short.lean` the proof of `HomeoCircle.Shrinker.exists_orderIso_Ioo_contract` 26 → 8 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `HomeoCircle.Shrinker.exists_pos_lt_add_mul_sub_and_add_mul_sub_lt` | for `x < x' < c < y' < y` there is `λ > 0` with `x' < c + λ(x - c)` and `c + λ(y - c) < y'` |
| `HomeoCircle.L2.lt_conjE_symm_apply_iff` | `y < (conjE e).symm τ x ↔ e y < τ (e x)` |
| `HomeoCircle.L2.conjE_symm_apply_lt_iff` | `(conjE e).symm τ x < y ↔ τ (e x) < e y` |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 28 declarations.

## PR 413 (preparation): split step B4 of the Brouwer chain (2026-11-24, not sent)

Clients: `Topology/FixedPoint/Brouwer.lean`, then `Topology/FixedPoint/BrouwerConvex.lean`, `Topology/FixedPoint/Kakutani.lean`, `Topology/FixedPoint/Tychonoff.lean`, `Topology/LebesgueCoveringDimensionSquare.lean`, and `Funktor/ScottishBook36.lean`, `Funktor/ScottishBook42.lean`, `Funktor/ScottishBook54.lean` (Scottish Book Problems 36, 42 and 54); client files unchanged. In `Topology/FixedPoint/NoRetraction.lean` the proof of `Brouwer.integral_det_eq_measure_ball` 26 → 14 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Brouwer.det_id_add_smul_pos_of_norm_le` | `0 < det (id + t • A)` for `0 ≤ t`, `‖A‖ ≤ C`, `t C < 1` |
| `Brouwer.hasFDerivWithinAt_id_add_smul_of_contDiffOn` | for `g` `C¹` on open `U` and `x ∈ U`, `x ↦ x + t • g x` has derivative `id + t • Dg x` within any set |
| `Brouwer.injOn_add_smul_ball` | for `g` `C¹` near the closed unit ball with `‖Dg‖ ≤ C`, `0 ≤ t`, `t C < 1`, `x ↦ x + t • g x` is injective on the open unit ball |

Build and axioms as for PR 397; `#lint` on a copy of the file: 0 errors in 24 declarations.

## PR 414 (preparation): shorten the proofs of `OxtobyUlam.Inv.step`, `OxtobyUlam.exists_homeomorph_split_boxes` and `OxtobyUlam.Inv.succ_of_children` (2026-11-24, not sent)

Clients: `OxtobyUlam.Phase` imports this file directly; through `Construct`, `Compare` and `Euclid` it reaches `Funktor/ScottishBook139Sequence.lean`, `Funktor/ScottishBook139CompactGroup.lean` (Scottish Book Problem 139) and `Funktor/ScottishBook170Main.lean` (Scottish Book Problem 170, the Oxtoby-Ulam theorem); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Step.lean` the proof of `OxtobyUlam.Inv.step` 45 → 22 lines; the proof of `OxtobyUlam.exists_homeomorph_split_boxes` 37 → 25 lines; the proof of `OxtobyUlam.Inv.succ_of_children` 32 → 25 lines; the statements are unchanged; the module docstring names the new lemmas. The choice of the local cuts in `exists_homeomorph_split_boxes` now reuses `exists_update_of_length_eq` (with `SplitData.trivial` as the default value) instead of an inline `choose`. The longest declaration of the file is now 25 lines.

| Declaration | Content |
|---|---|
| `OxtobyUlam.le_cst_mul_of_length_le_add_one` | a bound `f s ≤ cst s.length * g s` on the words of length at most `K + 1` follows from the bound on the words of length at most `K` and the bound with `cst (K + 1)` on the words `b :: t` with `t` of length `K` |
| `OxtobyUlam.measure_image_box_bdry_null_succ` | the boundaries of the boxes of level at most `K + 1` are null (through `χ`) when those of level at most `K` and the walls of level `K` are |
| `OxtobyUlam.nullSingletonClass_map_symm` | the image `ρ.map χ.symm` of a measure without atoms under a homeomorphism has no atoms |
| `OxtobyUlam.measureReal_map_symm_apply` | `(ρ.map χ.symm).real S = ρ.real (χ '' S)` |
| `OxtobyUlam.glue_apply_eq_self_of_notMem_cubeIoo` | the glued map is the identity off the open cube |
| `OxtobyUlam.glue_preimage_box_set` | the glued map pulls every box of level at most `K` back to itself |
| `OxtobyUlam.glue_preimage_box_bdry` | the glued map pulls the boundary of every box of level at most `K` back to itself |
| `OxtobyUlam.measureReal_glue_preimage_box_cons` | if the local map of a box of level `K` is an approximate cut with null graph, the glued map pulls the first child back to a set of the mass of the part below the graph, the two children back to sets sharing the mass of the box, and the wall back to a null set |
| `OxtobyUlam.exists_homeomorph_ratio_children` | for positive masses `r`, additive over children, with the boxes of level `K` within the factor `cst K` of `r`, some homeomorphism fixing the complement of the open cube keeps the boxes of level at most `K` and their boundaries, pulls the walls of level `K` back to null sets and the children back to sets within the factor `cst (K + 1)` of `r` |

Build: `lake --wfail build` of the five changed modules and their nine `Funktor/` clients (9238 jobs, 0 warnings); axioms of all 250 theorems in these modules: propext, Classical.choice, Quot.sound only; `#lint` on a copy of the file: 0 errors in 56 declarations.

## PR 415 (preparation): approximate cut via sweep, level perturbation and graph-mass lemmas (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/MeasureTheory/Measure/OxtobyUlam/Step.lean` and through it (`Phase`, `Construct`, `Compare`, `Euclid`) `Funktor/ScottishBook170Main.lean`, `Funktor/ScottishBook139CompactGroup.lean`, `Funktor/ScottishBook139Sequence.lean` (Scottish Book Problems 170, Oxtoby–Ulam type theorem, and 139, von Neumann's theorem); client files unchanged. In `MeasureTheory/Measure/OxtobyUlam/Cut.lean` the proof of `OxtobyUlam.exists_cut` 40 → 24 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `OxtobyUlam.exists_mem_Icc_measureReal_inter_add_dotProduct_le_eq` | sweep: if `\|v ⬝ᵥ x\| ≤ s` on `B`, hyperplanes `{x i + v ⬝ᵥ x = t}` are `m`-null and `f ≤ 1`, every `β` between `m(B ∩ {x i ≤ u})` (`a + s ≤ u`) and `m(B) - m(B ∩ {f < 1}) - m(B ∩ {u' ≤ x i})` (`u' ≤ b - s`) equals `m(B ∩ {f = 1} ∩ {x i + v ⬝ᵥ x ≤ t})` for some `t ∈ [a, b]` |
| `OxtobyUlam.abs_measureReal_le_cutFun_sub_le` | `\|m(B ∩ {x i ≤ cutFun}) - α\| ≤ \|m(B ∩ {κ = 1} ∩ {x i + v ⬝ᵥ x ≤ t}) - α\| + m(B ∩ {κ < 1})` |
| `OxtobyUlam.exists_mem_Ioo_measure_cutGraph_eq_zero` | near any level `t₀ ∈ [a, b]` there is `t ∈ (a, b)` whose cut graph over `{κ > 0}` is `m`-null and whose half-space mass over `{κ = 1}` is within `ε` of that at `t₀` |

Build and axioms as for PR 414; `#lint` on a copy of the file: 0 errors in 61 declarations.

## PR 416 (preparation): place the boxes on the stacked slabs in a separate lemma (2026-11-24, not sent)

Clients: `Funktor/ScottishBook10_1.lean` (Scottish Book problem 10.1, the "sack of potatoes": convex bodies of bounded diameter and total volume fit disjointly into a cube), via `BoxPacking.exists_cube`; client files unchanged. In `Geometry/BoxPacking/Cubes.lean` the proof of `BoxPacking.cubePacking_succ` 40 → 18 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `BoxPacking.exists_packing_of_pos` | boxes with a nonpositive `j₀`-th side are empty, so a packing of the boxes with a positive `j₀`-th side (cube indices `≤ M`, positions in `[0, c]ᵏ`) extends to a packing of all boxes (the empty ones go to cube `0` at the origin) |
| `BoxPacking.exists_packing_cons_of_slabs` | if the cross sections `ρ j` of each class `j` are packed into cubes `[0, c]ᵏ` with indices `bin j < N j`, and the slabs `(j, b)`, `b < N j`, of height `h j ≥` the first sides are stacked disjointly in columns `col j b ≤ M` inside `[0, c]`, then the boxes placed at `Fin.cons (z j (bin j n)) (τ j n)` form a packing into cubes `[0, c]ᵏ⁺¹` with indices `≤ M` |

Build and axioms as for PR 414; `#lint` on a copy of the file: 0 errors in 38 declarations.

## PR 417 (preparation): charts of all subspaces and projections onto isometric images for separated families (2026-11-24, not sent)

Clients: `Funktor/ScottishBook41.lean` (Scottish Book, Problem 41, Mazur: does some `3`-dimensional space contain all `2`-dimensional ones); client files unchanged. In `Analysis/Normed/Module/SeparatedFamily.lean` the proof of `NormedSpace.not_forall_nonempty_linearIsometry_of_separated_of_lt` 37 → 25 lines; the statement is unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `Real.dimH_inter_ball_of_mem_interior` | if `x ∈ interior S` in a finite-dimensional real normed space `E` and `0 < r`, then `dimH (S ∩ ball x r) = finrank ℝ E` |
| `Submodule.dimH_le_of_norm_projection_sub_le` | `k`-dimensional subspaces `V t`, `t ∈ s`, such that `dist a b ≤ C * ε` whenever the projection onto `V b` along some complement moves `V a` by `≤ ε` have `dimH s ≤ k * (finrank E - k)` (finitely many charts of complements spanned by basis vectors) |
| `NormedSpace.le_mul_of_norm_projection_sub_le_of_forall_le_sub_one` | for linear isometries `e`, `e'` onto `V`, `V'` and a complement `W` of `V'`: if the projection onto `V'` along `W` moves `V` by `≤ ε`, Banach–Mazur separation `c * D ≤ μ - 1` and `D ≤ 2` give `D ≤ (4 / c + 4) * ε` |

Build and axioms as for PR 414; `#lint` on a copy of the file: 0 errors in 22 declarations.

## PR 418 (preparation): split the tail bound and the one-kernel estimate of the Landau kernel (2026-11-24, not sent)

Clients: `FormalConjecturesForMathlib/Analysis/SpecialFunctions/LandauKernelContDiff.lean` and `Funktor/P14/Polynomial.lean` (through `Funktor/P14/Approx.lean`, imported by `Funktor/ScottishBook14.lean`, Scottish Book Problem 14); client files unchanged. In `Analysis/SpecialFunctions/LandauKernel.lean` the proof of `LandauKernel.tailMass_le` 27 → 7 lines and the proof of `LandauKernel.norm_conv_sub_le` 27 → 14 lines; the statements are unchanged; the module docstring names the new lemmas.

| Declaration | Content |
|---|---|
| `LandauKernel.profile_le_pow_of_le_abs` | for `0 ≤ e ≤ 1` and `e ≤ \|t\|`, `profile N t ≤ (1 - e²)ᴺ` |
| `LandauKernel.indicator_le_abs_profile_le` | for `0 ≤ e ≤ 1`, `1_{e ≤ \|t\|} · profile N ≤ 1_{[-1, 1]} · (1 - e²)ᴺ` |
| `MeasureTheory.integral_smul_sub_const_of_integral_eq_one` | if `∫ K = 1` and `K • g` is integrable, `∫ K • (g - c) = ∫ K • g - c` |
| `LandauKernel.integrable_kernel_smul_comp_sub` | for continuous bounded `ψ`, `z ↦ kernel R N z • ψ (x - z)` is integrable |
| `LandauKernel.integral_mul_kernel_add_tail_le` | for `0 ≤ M`, `∫ (ε K + 2 M K 1_{d ≤ ‖z‖}) ≤ ε + 2 M n · tailMass N (d / R) / mass N` |

Build and axioms as for PR 414; `#lint` on a copy of the file: 0 errors in 46 declarations.

## Consistency check of this plan against the repository (2026-11-24)

A script (no build; it reads the `.lean` files and tracks `namespace`/`section`/`end`) checked every PR table above
against `FormalConjecturesForMathlib/`, `Funktor/` and `FormalConjectures/` at commit `a746546f`.

- **Declaration names.** All 1439 names in the "Declaration(s)" columns of PRs 1–418 exist. The 13 tokens the
  script could not resolve on their own are shorthands, all checked by hand: the suffixes `_mem`, `_of_left`,
  `_of_right`, `_of_bottom`, `_of_top` of `vecFst`/`vecSnd` (PR 20) and `_of_mem`, `_of_notMem`, `_apply_of_mem`,
  `_apply_of_forall_notMem` of `OrderIso.fisherPiece`/`fisherAut` (PR 29) exist as written; `NullSingletonClass`
  (PR 31) is the Mathlib class of the instance; `simp` (PRs 44, 46) is an attribute; and
  `Fintype.sum_surjective_eq_sum_perm` (PR 252) is generated by `@[to_additive]` from
  `Fintype.prod_surjective_eq_prod_perm`. Six short names in PRs 5, 11 and 12 (`image_ball_eq_ball`, `c`, `seg`,
  `exists_block`, `exists_step`, `coeff`) have several homonyms in the repository; the namespace given in the
  surrounding text (`Brouwer`, `LevySteinitz`, `PhragmenMikusinski`) identifies the intended one, which exists.
- **Line counts "old → new".** Of the 340 distinct declarations with such a claim (taking the last claim for each),
  332 have exactly the stated new length today (counting from the declaration line to the last line of the proof).
  The other eight are not errors in the code:
  - PRs 97, 98, 99, 104 (`Metric.exists_open_cover_of_inter_trans` 11, `ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_not_memLp` 16,
    `Tucker.tucker_of_one_le` 16, `HomeoCircle.F1.exists_cutoff` 17) count only the lines after `:= by`; today
    17, 20, 19 and 19 lines with the statement, unchanged since the PR.
  - PRs 34 and 49 (`TorusWeyl.tendsto_freq` "2", `intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero` "5", both
    term proofs) used yet another count; today 5 and 8 lines with the statement (1 and 3 lines of proof term),
    unchanged since the PR.
  - PR 403 (`ContinuousMultilinearMap.opNorm_le_of_forall_norm_apply_diag_le` "6"): 7 lines with the statement
    (3 of proof) both at the PR commit `156d06c1` and today; the "6" is an off-by-one in the description.
  - PR 182 (`BackAndForth.exists_bijective_labelling_avoid` "18"): 18 lines at the PR commit `885dd147`, 16 today,
    because a later commit (`6cebc4f0`, `exists_spread_labelling` 32 → 13) factored out `exists_mem_of_task`, which
    this proof now also uses; statement unchanged.
  The numbers in the PR sections above are left as written (they describe each PR at the time it was prepared).
