/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import FormalConjecturesForMathlib.Topology.MetricSpace.ImageBall
public import FormalConjecturesForMathlib.LinearAlgebra.Matrix.DetInterpolation
public import FormalConjecturesForMathlib.MeasureTheory.Function.IntegralDetImage

/-!
# No `C¹` retraction of the closed ball onto the sphere

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 5, first step). This is the analytic
(Milnor–Rogers) route to Brouwer's fixed point theorem, steps B1–B5 of the Brouwer chain, collected
in one file with precise imports (computed with `#min_imports`) instead of `import Mathlib`.

Main result: `not_exists_C1_retraction`: there is no `C¹` map `r` defined near the closed unit ball
of a finite-dimensional real inner product space with `‖r‖ = 1` on the ball and `r = id` on the
sphere. Still to do before a PR: replace B1 by the PR 1 draft, the image-of-ball step by PR 3 and
the integral of the Jacobian by PR 4, rename into Mathlib namespaces, split long proofs.

Step B3 (`image_ball_eq_ball`) combines `mapsTo_ball_add_smul_sub` (the homotopy maps the open
ball into itself) with `isOpen_image_add_smul` (by the inverse function theorem, the image of an
open set under `x ↦ x + t • g x` is open for small `t`). Step B5a
(`integral_det_fderiv_eq_measure_ball`) writes `det Dr` as a combination of the determinants
`det (1 + t j • D(r - id))` (`det_fderiv_eq_sum_of_det_weights`), whose weights sum to one
(`sum_eq_one_of_det_weights`) and which are integrable on the ball
(`integrableOn_det_id_add_smul_fderiv`). Step B4 (`integral_det_eq_measure_ball`) is the change of
variables formula, with the hypotheses supplied by `hasFDerivWithinAt_id_add_smul_of_contDiffOn`
(the derivative of the homotopy), `injOn_add_smul_ball` (its injectivity on the ball) and
`det_id_add_smul_pos_of_norm_le` (its Jacobian is positive).
-/

@[expose] public section

namespace Brouwer


/-- **B1'.** The same identity for linear maps of a finite-dimensional space. -/
theorem exists_det_weights_linearMap (E : Type*) [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (t : Fin (Module.finrank ℝ E + 1) → ℝ) (ht : Function.Injective t) :
    ∃ w : Fin (Module.finrank ℝ E + 1) → ℝ, ∀ A : E →ₗ[ℝ] E,
      LinearMap.det (1 + A) = ∑ j, w j * LinearMap.det (1 + t j • A) := by
  obtain ⟨w, hw⟩ := Matrix.exists_det_one_add_eq_sum_of_le
    (n := Fin (Module.finrank ℝ E)) (Fintype.card_fin _).le t ht
  refine ⟨w, fun A ↦ ?_⟩
  let b := Module.finBasis ℝ E
  have key : ∀ c : ℝ, LinearMap.det (1 + c • A) = (1 + c • LinearMap.toMatrix b b A).det := by
    intro c
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_one]
  calc LinearMap.det (1 + A) = (1 + LinearMap.toMatrix b b A).det := by simpa using key 1
    _ = _ := by rw [hw]; simp only [key]

/-- **B1'** for continuous linear maps. -/
theorem exists_det_weights_continuousLinearMap (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (t : Fin (Module.finrank ℝ E + 1) → ℝ)
    (ht : Function.Injective t) :
    ∃ w : Fin (Module.finrank ℝ E + 1) → ℝ, ∀ A : E →L[ℝ] E,
      (ContinuousLinearMap.id ℝ E + A).det =
        ∑ j, w j * (ContinuousLinearMap.id ℝ E + t j • A).det := by
  obtain ⟨w, hw⟩ := exists_det_weights_linearMap E t ht
  exact ⟨w, fun A ↦ hw A⟩

/-- Weights as in `exists_det_weights_continuousLinearMap` sum to one (take `A = 0`). -/
theorem sum_eq_one_of_det_weights {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousConstSMul ℝ E] {ι : Type*} [Fintype ι] {w t : ι → ℝ}
    (hw : ∀ A : E →L[ℝ] E, (ContinuousLinearMap.id ℝ E + A).det =
      ∑ j, w j * (ContinuousLinearMap.id ℝ E + t j • A).det) : ∑ j, w j = 1 := by
  have := hw 0
  simp only [add_zero, smul_zero] at this
  rw [show (ContinuousLinearMap.id ℝ E).det = 1 from LinearMap.det_id] at this
  simpa using this.symm

/-- Weights as in `exists_det_weights_continuousLinearMap` express the Jacobian determinant of a
map `r` differentiable at `x` through the homotopy `id + t • (r - id)`:
`det Dr x = ∑ j, w j * det (1 + t j • D(r - id) x)`. -/
theorem det_fderiv_eq_sum_of_det_weights {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} [Fintype ι] {w t : ι → ℝ}
    (hw : ∀ A : E →L[ℝ] E, (ContinuousLinearMap.id ℝ E + A).det =
      ∑ j, w j * (ContinuousLinearMap.id ℝ E + t j • A).det)
    {r : E → E} {x : E} (hr : DifferentiableAt ℝ r x) :
    (fderiv ℝ r x).det =
      ∑ j, w j * (ContinuousLinearMap.id ℝ E + t j • fderiv ℝ (fun y ↦ r y - y) x).det := by
  have hgx : fderiv ℝ (fun y ↦ r y - y) x = fderiv ℝ r x - ContinuousLinearMap.id ℝ E :=
    (hr.hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
  rw [← hw, hgx, add_sub_cancel]


open Metric Set Filter Topology

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

/-- If `‖r‖ = 1` on a neighbourhood of `x`, the derivative of `r` at `x` is singular. -/
theorem det_fderiv_eq_zero_of_norm_eq_one {r : F → F} {x : F} {r' : F →L[ℝ] F}
    (hr : HasFDerivAt r r' x) (hnorm : ∀ᶠ y in 𝓝 x, ‖r y‖ = 1) : r'.det = 0 := by
  have h1 : HasFDerivAt (‖r ·‖ ^ 2) (2 • (innerSL ℝ (r x)).comp r') x := hr.norm_sq
  have h2 : HasFDerivAt (‖r ·‖ ^ 2) (0 : F →L[ℝ] ℝ) x := by
    refine (hasFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq ?_
    filter_upwards [hnorm] with y hy
    simp [hy]
  have h3 := h1.unique h2
  have horth : ∀ v, inner ℝ (r x) (r' v) = 0 := by
    intro v
    have := congrArg (fun L : F →L[ℝ] ℝ ↦ L v) h3
    simpa using this
  by_contra hdet
  have hunit : IsUnit (r' : F →ₗ[ℝ] F) :=
    (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
  obtain ⟨v, hv⟩ := ((Module.End.isUnit_iff _).1 hunit).2 (r x)
  have hx : ‖r x‖ = 1 := hnorm.self_of_nhds
  have : inner ℝ (r x) (r x) = (0 : ℝ) := by
    have h := horth v
    rwa [show r' v = r x from hv] at h
  rw [real_inner_self_eq_norm_sq, hx] at this
  norm_num at this

omit [FiniteDimensional ℝ F] in
/-- `id + t • A` is injective when `|t| ‖A‖ < 1`. -/
lemma injective_id_add_smul {A : F →L[ℝ] F} {t : ℝ} (h : |t| * ‖A‖ < 1) :
    Function.Injective (ContinuousLinearMap.id ℝ F + t • A) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hv' : v = -(t • A v) := by
    change v + t • A v = 0 at hv
    exact eq_neg_of_add_eq_zero_left hv
  have h1 : ‖v‖ ≤ |t| * ‖A‖ * ‖v‖ := by
    calc ‖v‖ = ‖t • A v‖ := by rw [hv', norm_neg]; simp [← hv']
      _ = |t| * ‖A v‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ |t| * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (abs_nonneg t)
      _ = |t| * ‖A‖ * ‖v‖ := by ring
  have : ‖v‖ = 0 := by nlinarith [norm_nonneg v]
  exact norm_eq_zero.1 this

/-- `det (id + t • A) ≠ 0` when `|t| ‖A‖ < 1`. -/
lemma det_id_add_smul_ne_zero {A : F →L[ℝ] F} {t : ℝ} (h : |t| * ‖A‖ < 1) :
    (ContinuousLinearMap.id ℝ F + t • A).det ≠ 0 := by
  have hinj := injective_id_add_smul h
  have hbij : Function.Bijective ((ContinuousLinearMap.id ℝ F + t • A : F →L[ℝ] F) : F →ₗ[ℝ] F) :=
    ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  have hunit : IsUnit ((ContinuousLinearMap.id ℝ F + t • A : F →L[ℝ] F) : F →ₗ[ℝ] F) :=
    (Module.End.isUnit_iff _).2 hbij
  exact ((LinearMap.isUnit_iff_isUnit_det _).1 hunit).ne_zero

/-- `det (id + t • A) > 0` for `0 ≤ t` with `t ‖A‖ < 1` (connect to `t = 0`). -/
lemma det_id_add_smul_pos {A : F →L[ℝ] F} {t : ℝ} (ht : 0 ≤ t) (h : t * ‖A‖ < 1) :
    0 < (ContinuousLinearMap.id ℝ F + t • A).det := by
  set φ : ℝ → ℝ := fun s ↦ (ContinuousLinearMap.id ℝ F + s • A).det
  have hφ : Continuous φ :=
    ContinuousLinearMap.continuous_det.comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hne : ∀ s ∈ Icc 0 t, φ s ≠ 0 := by
    intro s hs
    refine det_id_add_smul_ne_zero ?_
    rw [abs_of_nonneg hs.1]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs.2 (norm_nonneg A)) h
  have h0 : φ 0 = 1 := by
    simp only [φ, zero_smul, add_zero]
    exact LinearMap.det_id
  by_contra hneg
  replace hneg := not_lt.1 hneg
  obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' ht hφ.continuousOn
    (show (0 : ℝ) ∈ Icc (φ t) (φ 0) from ⟨hneg, by rw [h0]; norm_num⟩)
  exact hne s hs hs0

omit [FiniteDimensional ℝ F] in
/-- `x ↦ x + t • g x` is injective on `s` if `g` is `L`-Lipschitz on `s` and `t L < 1`. -/
lemma injOn_add_smul {g : F → F} {s : Set F} {L : NNReal} (hg : LipschitzOnWith L g s)
    {t : ℝ} (ht : 0 ≤ t) (htL : t * L < 1) : InjOn (fun x ↦ x + t • g x) s := by
  intro x hx y hy hxy
  simp only at hxy
  have h1 : x - y = t • (g y - g x) := by
    rw [smul_sub]; linear_combination (norm := module) hxy
  have h2 : ‖x - y‖ ≤ t * L * ‖x - y‖ := by
    calc ‖x - y‖ = t * ‖g y - g x‖ := by rw [h1, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      _ ≤ t * (L * ‖y - x‖) :=
          mul_le_mul_of_nonneg_left ((lipschitzOnWith_iff_norm_sub_le.1 hg) hy hx) ht
      _ = t * L * ‖x - y‖ := by rw [norm_sub_rev]; ring
  have : ‖x - y‖ = 0 := by nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- **B2.** A `C¹` map on an open set containing the closed unit ball has a bounded derivative on
the ball and is Lipschitz there. -/
theorem exists_fderiv_bound_lipschitz {g : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U) :
    ∃ C : NNReal, (∀ x ∈ closedBall (0 : F) 1, ‖fderiv ℝ g x‖ ≤ C) ∧
      LipschitzOnWith C g (closedBall 0 1) := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : F) 1).exists_bound_of_continuousOn
    ((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU)
  refine ⟨C.toNNReal, fun x hx ↦ (hC x hx).trans (Real.le_coe_toNNReal C), ?_⟩
  refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f' := fderiv ℝ g) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (convex_closedBall 0 1)
  · exact ((hg.differentiableOn one_ne_zero x (hBU hx)).differentiableAt
      (hU.mem_nhds (hBU hx))).hasFDerivAt.hasFDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact (hC x hx).trans (Real.le_coe_toNNReal C)

omit [FiniteDimensional ℝ F] in
/-- For `0 ≤ t < 1`, the homotopy `x ↦ x + t • (r x - x)` maps the open unit ball into itself if
`‖r‖ ≤ 1` on the ball. -/
lemma mapsTo_ball_add_smul_sub {r : F → F} (hle : ∀ x ∈ ball (0 : F) 1, ‖r x‖ ≤ 1) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    MapsTo (fun x ↦ x + t • (r x - x)) (ball 0 1) (ball 0 1) := by
  intro x hx
  have hrx := hle x hx
  rw [mem_ball_zero_iff] at hx ⊢
  have e : x + t • (r x - x) = (1 - t) • x + t • r x := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  change ‖x + t • (r x - x)‖ < 1
  rw [e]
  calc ‖(1 - t) • x + t • r x‖ ≤ ‖(1 - t) • x‖ + ‖t • r x‖ := norm_add_le _ _
    _ = (1 - t) * ‖x‖ + t * ‖r x‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith),
          abs_of_nonneg ht0]
    _ < 1 := by nlinarith [norm_nonneg x]

/-- The image of an open set `s` under `x ↦ x + t • g x` is open if `g` is `C¹` on an open set
containing `s`, `0 ≤ t` and `t ‖Dg‖ ≤ t C < 1` on `s` (inverse function theorem). -/
theorem isOpen_image_add_smul {g : F → F} {U s : Set F} (hU : IsOpen U) (hs : IsOpen s)
    (hsU : s ⊆ U) (hg : ContDiffOn ℝ 1 g U) {C : NNReal} (hC : ∀ x ∈ s, ‖fderiv ℝ g x‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (htC : t * C < 1) : IsOpen ((fun x ↦ x + t • g x) '' s) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨x, hx, rfl⟩
  have hgx : HasStrictFDerivAt g (fderiv ℝ g x) x :=
    (hg.contDiffAt (hU.mem_nhds (hsU hx))).hasStrictFDerivAt one_ne_zero
  have hfx : HasStrictFDerivAt (fun x ↦ x + t • g x)
      (ContinuousLinearMap.id ℝ F + t • fderiv ℝ g x) x :=
    (hasStrictFDerivAt_id x).add (hgx.const_smul t)
  have hinj : Function.Injective (ContinuousLinearMap.id ℝ F + t • fderiv ℝ g x) := by
    refine injective_id_add_smul ?_
    rw [abs_of_nonneg ht0]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hC x hx) ht0) htC
  have hrange : (ContinuousLinearMap.id ℝ F + t • fderiv ℝ g x).range = ⊤ :=
    LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj)
  rw [← hfx.map_nhds_eq_of_surj hrange]
  exact image_mem_map (hs.mem_nhds hx)

/-- **B3.** For small `t`, the homotopy `x ↦ x + t • (r x - x)` maps the open unit ball onto
itself, if `r` is `C¹` near the closed ball, maps it into the closed ball, and fixes the sphere. -/
theorem image_ball_eq_ball {r : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hsph : ∀ x ∈ sphere (0 : F) 1, r x = x) (hle : ∀ x ∈ closedBall (0 : F) 1, ‖r x‖ ≤ 1)
    {C : NNReal} (hC : ∀ x ∈ closedBall (0 : F) 1, ‖fderiv ℝ (fun y ↦ r y - y) x‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (htC : t * C < 1) :
    (fun x ↦ x + t • (r x - x)) '' ball 0 1 = ball 0 1 := by
  have hg : ContDiffOn ℝ 1 (fun y ↦ r y - y) U := hr.sub contDiffOn_id
  refine Metric.image_ball_eq_ball_of_isOpen one_pos
    (continuousOn_id.add ((hg.continuousOn.mono hBU).const_smul t))
    (isOpen_image_add_smul hU isOpen_ball (ball_subset_closedBall.trans hBU) hg
      (fun x hx ↦ hC x (ball_subset_closedBall hx)) ht0 htC)
    (mapsTo_ball_add_smul_sub (fun x hx ↦ hle x (ball_subset_closedBall hx)) ht0 ht1)
    fun x hx ↦ ?_
  rw [hsph x hx, sub_self, smul_zero, add_zero, mem_ball, dist_zero_right, not_lt,
    ← mem_sphere_zero_iff_norm.1 hx]

omit [FiniteDimensional ℝ F] in
/-- A bound on the derivative on the closed ball gives the Lipschitz constant there. -/
lemma lipschitzOnWith_of_fderiv_le {g : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U) {C : NNReal}
    (hC : ∀ x ∈ closedBall (0 : F) 1, ‖fderiv ℝ g x‖ ≤ C) :
    LipschitzOnWith C g (closedBall 0 1) := by
  refine Convex.lipschitzOnWith_of_nnnorm_hasFDerivWithin_le (f' := fderiv ℝ g) (fun x hx ↦ ?_)
    (fun x hx ↦ ?_) (convex_closedBall 0 1)
  · exact ((hg.differentiableOn one_ne_zero x (hBU hx)).differentiableAt
      (hU.mem_nhds (hBU hx))).hasFDerivAt.hasFDerivWithinAt
  · rw [← NNReal.coe_le_coe, coe_nnnorm]
    exact hC x hx

/-- `det (id + t • A) > 0` for `0 ≤ t`, `‖A‖ ≤ C` and `t C < 1` (by `det_id_add_smul_pos`). -/
lemma det_id_add_smul_pos_of_norm_le {A : F →L[ℝ] F} {t C : ℝ} (ht : 0 ≤ t) (hA : ‖A‖ ≤ C)
    (htC : t * C < 1) : 0 < (ContinuousLinearMap.id ℝ F + t • A).det :=
  det_id_add_smul_pos ht ((mul_le_mul_of_nonneg_left hA ht).trans_lt htC)

omit [FiniteDimensional ℝ F] in
/-- If `g` is `C¹` on an open set `U`, then at every point of `U` the map `x ↦ x + t • g x` has
derivative `id + t • Dg x` (within any set). -/
lemma hasFDerivWithinAt_id_add_smul_of_contDiffOn {g : F → F} {U : Set F} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 1 g U) {x : F} (hx : x ∈ U) (t : ℝ) (s : Set F) :
    HasFDerivWithinAt (fun x ↦ x + t • g x) (ContinuousLinearMap.id ℝ F + t • fderiv ℝ g x) s x :=
  ((hasFDerivAt_id x).add
    (((hg.contDiffAt (hU.mem_nhds hx)).differentiableAt one_ne_zero).hasFDerivAt.const_smul
      t)).hasFDerivWithinAt

omit [FiniteDimensional ℝ F] in
/-- If `g` is `C¹` near the closed unit ball with `‖Dg‖ ≤ C` there, `0 ≤ t` and `t C < 1`, then
`x ↦ x + t • g x` is injective on the open unit ball. -/
lemma injOn_add_smul_ball {g : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U) {C : NNReal}
    (hC : ∀ x ∈ closedBall (0 : F) 1, ‖fderiv ℝ g x‖ ≤ C) {t : ℝ} (ht0 : 0 ≤ t)
    (htC : t * C < 1) : InjOn (fun x ↦ x + t • g x) (ball 0 1) :=
  (injOn_add_smul (lipschitzOnWith_of_fderiv_le hU hBU hg hC) ht0 htC).mono
    ball_subset_closedBall

section Measure

open MeasureTheory

variable [MeasurableSpace F] [BorelSpace F] (μ : Measure F) [μ.IsAddHaarMeasure]

/-- **B4.** For small `t`, `∫_{ball} det (id + t Dg) = μ (ball)` (change of variables). -/
theorem integral_det_eq_measure_ball {r : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hsph : ∀ x ∈ sphere (0 : F) 1, r x = x) (hle : ∀ x ∈ closedBall (0 : F) 1, ‖r x‖ ≤ 1)
    {C : NNReal} (hC : ∀ x ∈ closedBall (0 : F) 1, ‖fderiv ℝ (fun y ↦ r y - y) x‖ ≤ C)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) (htC : t * C < 1) :
    ∫ x in ball (0 : F) 1, (ContinuousLinearMap.id ℝ F + t • fderiv ℝ (fun y ↦ r y - y) x).det ∂μ =
      (μ (ball 0 1)).toReal := by
  have hg : ContDiffOn ℝ 1 (fun y ↦ r y - y) U := hr.sub contDiffOn_id
  rw [integral_det_fderiv_eq_addHaar_image μ measurableSet_ball
    (fun x hx ↦ hasFDerivWithinAt_id_add_smul_of_contDiffOn hU hg
      (hBU (ball_subset_closedBall hx)) t _)
    (injOn_add_smul_ball hU hBU hg hC ht0 htC)
    (fun x hx ↦ (det_id_add_smul_pos_of_norm_le ht0 (hC x (ball_subset_closedBall hx)) htC).le),
    image_ball_eq_ball hU hBU hr hsph hle hC ht0 ht1 htC, measureReal_def]

/-- If `g` is `C¹` on an open set containing the closed unit ball, then for every `s` the map
`x ↦ det (1 + s • Dg x)` is integrable on the open unit ball. -/
theorem integrableOn_det_id_add_smul_fderiv {g : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hg : ContDiffOn ℝ 1 g U) (s : ℝ) :
    IntegrableOn (fun x ↦ (ContinuousLinearMap.id ℝ F + s • fderiv ℝ g x).det) (ball 0 1) μ :=
  (ContinuousOn.integrableOn_compact (isCompact_closedBall 0 1)
    (ContinuousLinearMap.continuous_det.comp_continuousOn (continuousOn_const.add
      (((hg.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU).const_smul s)))).mono_set
    ball_subset_closedBall

/-- `N + 1` distinct nodes `τ j / (N + 1)` in `[0, τ]`. -/
lemma exists_nodes (N : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ t : Fin (N + 1) → ℝ, Function.Injective t ∧ (∀ j, 0 ≤ t j) ∧ ∀ j, t j ≤ τ := by
  have hN : (0 : ℝ) < N + 1 := by positivity
  refine ⟨fun j ↦ τ * (j : ℝ) / (N + 1), fun i j hij ↦ ?_, fun j ↦ by positivity, fun j ↦ ?_⟩
  · have h1 := (div_left_inj' hN.ne').1 hij
    have h2 : ((i : ℕ) : ℝ) = (j : ℕ) := mul_left_cancel₀ hτ.ne' h1
    exact Fin.ext (by exact_mod_cast h2)
  · rw [div_le_iff₀ hN]
    have : ((j : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.lt_succ_iff.mp j.isLt
    nlinarith

/-- A step `τ ∈ (0, 1)` with `τ * C < 1`, for a constant `C ≥ 0`. -/
lemma exists_pos_lt_one_mul_lt_one {C : ℝ} (hC : 0 ≤ C) : ∃ τ : ℝ, 0 < τ ∧ τ < 1 ∧ τ * C < 1 := by
  refine ⟨1 / (2 * (C + 1)), by positivity, ?_, ?_⟩
  · rw [div_lt_one (by positivity)]; linarith
  · rw [one_div, inv_mul_lt_iff₀ (by positivity)]; linarith

/-- **B5a.** For a `C¹` map `r`, defined near the closed unit ball, with `‖r‖ ≤ 1` on the ball and
`r = id` on the sphere, the Jacobian determinant of `r` integrates over the open ball to its
volume: `det Dr` is a fixed combination of `det (1 + t • D(r - id))` for small `t ≥ 0`, each of
which integrates to the volume by `integral_det_eq_measure_ball`. -/
theorem integral_det_fderiv_eq_measure_ball {r : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hsph : ∀ x ∈ sphere (0 : F) 1, r x = x) (hle : ∀ x ∈ closedBall (0 : F) 1, ‖r x‖ ≤ 1) :
    ∫ x in ball (0 : F) 1, (fderiv ℝ r x).det ∂μ = (μ (ball 0 1)).toReal := by
  have hg : ContDiffOn ℝ 1 (fun y ↦ r y - y) U := hr.sub contDiffOn_id
  obtain ⟨C, hC, -⟩ := exists_fderiv_bound_lipschitz hU hBU hg
  obtain ⟨τ, hτpos, hτ1, hτC⟩ := exists_pos_lt_one_mul_lt_one C.coe_nonneg
  obtain ⟨t, ht_inj, ht0, htτ⟩ := exists_nodes (Module.finrank ℝ F) hτpos
  obtain ⟨w, hw⟩ := exists_det_weights_continuousLinearMap F t ht_inj
  have hval : ∀ j, ∫ x in ball (0 : F) 1, (ContinuousLinearMap.id ℝ F +
      t j • fderiv ℝ (fun y ↦ r y - y) x).det ∂μ = (μ (ball 0 1)).toReal :=
    fun j ↦ integral_det_eq_measure_ball μ hU hBU hr hsph hle hC (ht0 j) ((htτ j).trans_lt hτ1)
      (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (htτ j) C.coe_nonneg) hτC)
  rw [setIntegral_congr_fun measurableSet_ball fun x hx ↦ det_fderiv_eq_sum_of_det_weights hw
      ((hr.contDiffAt (hU.mem_nhds (hBU (ball_subset_closedBall hx)))).differentiableAt
        one_ne_zero),
    integral_finsetSum _ fun j _ ↦
      (integrableOn_det_id_add_smul_fderiv μ hU hBU hg (t j)).const_mul (w j)]
  simp_rw [integral_const_mul, hval, ← Finset.sum_mul, sum_eq_one_of_det_weights hw, one_mul]

omit [BorelSpace F] [μ.IsAddHaarMeasure] in
/-- **B5b.** If `r` is `C¹` near the closed unit ball and `‖r‖ = 1` on the ball, then the Jacobian
determinant of `r` vanishes on the open ball, so its integral is zero. -/
theorem integral_det_fderiv_eq_zero {r : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hnorm : ∀ x ∈ closedBall (0 : F) 1, ‖r x‖ = 1) :
    ∫ x in ball (0 : F) 1, (fderiv ℝ r x).det ∂μ = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ det_fderiv_eq_zero_of_norm_eq_one
    ((hr.contDiffAt (hU.mem_nhds (hBU (ball_subset_closedBall hx)))).differentiableAt
      one_ne_zero).hasFDerivAt ?_
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy using hnorm y (ball_subset_closedBall hy)

/-- **B5.** There is no `C¹` map `r`, defined near the closed unit ball, with `‖r‖ = 1` on the ball
and `r = id` on the sphere. -/
theorem not_exists_C1_retraction {r : F → F} {U : Set F} (hU : IsOpen U)
    (hBU : closedBall (0 : F) 1 ⊆ U) (hr : ContDiffOn ℝ 1 r U)
    (hnorm : ∀ x ∈ closedBall (0 : F) 1, ‖r x‖ = 1) (hsph : ∀ x ∈ sphere (0 : F) 1, r x = x) :
    False := by
  have hpos : 0 < ((Measure.addHaar : Measure F) (ball (0 : F) 1)).toReal :=
    ENNReal.toReal_pos (measure_ball_pos _ 0 one_pos).ne' measure_ball_lt_top.ne
  linarith [integral_det_fderiv_eq_measure_ball Measure.addHaar hU hBU hr hsph
    fun x hx ↦ (hnorm x hx).le, integral_det_fderiv_eq_zero Measure.addHaar hU hBU hr hnorm]

end Measure

end Brouwer
