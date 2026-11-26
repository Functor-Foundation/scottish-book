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

public import FormalConjecturesForMathlib.Topology.FixedPoint.NoRetraction
public import FormalConjecturesForMathlib.Analysis.InnerProductSpace.ConvexProjection
public import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox

/-!
# Brouwer's fixed point theorem for the closed unit ball

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 5, step 5): steps B6–B8 of
the Brouwer chain, on top of `NoRetraction` (this replaces an earlier version with a
`BallFixedPoint` indirection).

* B7: a `C¹` self-map of the closed unit ball without fixed points gives a `C¹` retraction of a
  neighbourhood of the ball onto the sphere (follow the ray from `q x` through `x`).
* B6: continuous maps on the ball are uniformly approximated by smooth maps; for self-maps of
  the ball the approximations can be taken to be self-maps of the ball
  (`exists_contDiff_mapsTo_approx_on_closedBall`, rescaling by `norm_inv_one_add_smul_le_one`).
  The approximation first extends the map uniformly continuously to the whole space
  (`UniformContinuousOn.exists_uniformContinuous_eqOn`, through the nearest-point map, which fixes
  the set by `eq_of_norm_sub_eq_iInf_of_mem`).
* `IsCompact.exists_pos_forall_le_norm_sub`: a fixed-point-free continuous map on a compact set
  moves every point by at least some `δ > 0`.
* B8: `exists_fixedPoint_closedBall`, Brouwer's theorem for the closed unit ball of a
  finite-dimensional real inner product space.
-/

@[expose] public section

namespace Brouwer

open Metric Set Filter Topology
open scoped ContDiff

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- The point where the ray `t ↦ x + t • v` leaves the closed unit ball has norm one: with
`a = ⟪x, v⟫` and `D = a ² + ‖v‖ ² (1 - ‖x‖ ²) ≥ 0`, the parameter `t = (-a + √D) / ‖v‖ ²` solves
`‖x + t • v‖ = 1`. -/
lemma norm_add_smul_rayExit {x v : F} (hv : v ≠ 0)
    (hD : 0 ≤ inner ℝ x v ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2)) :
    ‖x + ((-inner ℝ x v + √(inner ℝ x v ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2))) / ‖v‖ ^ 2) • v‖ = 1 := by
  set a := inner ℝ x v
  set N := ‖v‖ ^ 2 with hN_def
  set D := a ^ 2 + N * (1 - ‖x‖ ^ 2) with hD_def
  set s := (-a + √D) / N with hs_def
  have hN : 0 < N := pow_pos (norm_pos_iff.2 hv) 2
  have e : s * N = -a + √D := by simp only [hs_def]; field_simp
  have hsq : √D ^ 2 = D := Real.sq_sqrt hD
  have hexp : ‖x + s • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * s * a + s ^ 2 * N := by
    rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have h2 : N * ‖x + s • v‖ ^ 2 = N * 1 := by
    rw [hexp]
    linear_combination (2 * a + (-a + √D) + s * N) * e + hsq
  have h3 : ‖x + s • v‖ ^ 2 = 1 ^ 2 := by rw [one_pow]; exact mul_left_cancel₀ hN.ne' h2
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h3

/-- The discriminant `⟪x, v⟫ ² + ‖v‖ ² (1 - ‖x‖ ²)` of the equation `‖x + t • v‖ = 1` in `t`. -/
noncomputable def rayDisc (x v : F) : ℝ := inner ℝ x v ^ 2 + ‖v‖ ^ 2 * (1 - ‖x‖ ^ 2)

/-- The point where the ray `t ↦ x + t • v`, `t ≥ 0`, leaves the closed unit ball (for `x` in the
ball and `v ≠ 0`). -/
noncomputable def rayExit (x v : F) : F :=
  x + ((-inner ℝ x v + √(rayDisc x v)) / ‖v‖ ^ 2) • v

omit [FiniteDimensional ℝ F] in
theorem norm_rayExit {x v : F} (hv : v ≠ 0) (hD : 0 ≤ rayDisc x v) : ‖rayExit x v‖ = 1 :=
  norm_add_smul_rayExit hv hD

omit [FiniteDimensional ℝ F] in
/-- On the sphere, if the direction `v` points outwards (`⟪x, v⟫ ≥ 0`), the ray leaves the ball at
`x` itself. -/
theorem rayExit_eq_self {x v : F} (hx : ‖x‖ = 1) (ha : 0 ≤ inner ℝ x v) : rayExit x v = x := by
  simp [rayExit, rayDisc, hx, Real.sqrt_sq ha]

omit [FiniteDimensional ℝ F] in
/-- The discriminant is positive inside the open ball for `v ≠ 0`, and on the sphere when
`⟪x, v⟫ > 0`. -/
theorem rayDisc_pos {x v : F} (hx : ‖x‖ ≤ 1) (hv : v ≠ 0) (ha : ‖x‖ = 1 → 0 < inner ℝ x v) :
    0 < rayDisc x v := by
  rcases hx.lt_or_eq with hlt | heq
  · have h1 : 0 < ‖v‖ ^ 2 := pow_pos (norm_pos_iff.2 hv) 2
    have h2 : 0 < 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    rw [rayDisc]
    nlinarith [sq_nonneg (inner ℝ x v), mul_pos h1 h2]
  · have := ha heq
    rw [rayDisc, heq]
    simp only [one_pow, sub_self, mul_zero, add_zero]
    positivity

omit [FiniteDimensional ℝ F] in
/-- For `x` on the unit sphere and `y ≠ x` in the closed unit ball, `⟪x, x - y⟫ > 0`. -/
theorem real_inner_sub_pos_of_norm_eq_one {x y : F} (hx : ‖x‖ = 1) (hy : ‖y‖ ≤ 1)
    (hxy : x ≠ y) : 0 < inner ℝ x (x - y) := by
  have h1 : 0 < ‖x - y‖ ^ 2 := pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hxy)) 2
  rw [norm_sub_sq_real, hx] at h1
  rw [inner_sub_right, real_inner_self_eq_norm_sq, hx]
  nlinarith [norm_nonneg y]

omit [FiniteDimensional ℝ F] in
theorem contDiff_rayDisc {v : F → F} (hv : ContDiff ℝ 1 v) :
    ContDiff ℝ 1 fun y ↦ rayDisc y (v y) :=
  ((contDiff_id.inner ℝ hv).pow 2).add
    (((contDiff_norm_sq ℝ).comp hv).mul (contDiff_const.sub (contDiff_norm_sq ℝ)))

omit [FiniteDimensional ℝ F] in
/-- The exit point of the ray from `y` in direction `v y` depends `C¹` on `y` where `v y ≠ 0` and
the discriminant is positive. -/
theorem contDiffAt_rayExit {v : F → F} (hv : ContDiff ℝ 1 v) {x : F} (hvx : v x ≠ 0)
    (hD : 0 < rayDisc x (v x)) : ContDiffAt ℝ 1 (fun y ↦ rayExit y (v y)) x :=
  contDiffAt_id.add (((((contDiff_id.inner ℝ hv).contDiffAt.neg.add
    ((contDiff_rayDisc hv).contDiffAt.sqrt hD.ne')).div ((contDiff_norm_sq ℝ).comp hv).contDiffAt
      (pow_pos (norm_pos_iff.2 hvx) 2).ne')).smul hv.contDiffAt)

omit [FiniteDimensional ℝ F] in
/-- **B7.** Retraction from a fixed-point-free `C¹` self-map of the closed unit ball: follow the
ray from `q x` through `x` to the sphere (`rayExit x (x - q x)`). -/
theorem exists_C1_retraction_of_fixedPointFree {q : F → F} (hq : ContDiff ℝ 1 q)
    (hmaps : MapsTo q (closedBall 0 1) (closedBall 0 1))
    (hfree : ∀ x ∈ closedBall (0 : F) 1, q x ≠ x) :
    ∃ (U : Set F) (r : F → F), IsOpen U ∧ closedBall (0 : F) 1 ⊆ U ∧ ContDiffOn ℝ 1 r U ∧
      (∀ x ∈ closedBall (0 : F) 1, ‖r x‖ = 1) ∧ ∀ x ∈ sphere (0 : F) 1, r x = x := by
  have hv : ContDiff ℝ 1 fun x ↦ x - q x := contDiff_id.sub hq
  have hvB : ∀ x ∈ closedBall (0 : F) 1, x - q x ≠ 0 := fun x hx h ↦
    hfree x hx (sub_eq_zero.1 h).symm
  have hapos : ∀ x ∈ sphere (0 : F) 1, 0 < inner ℝ x (x - q x) := fun x hx ↦
    real_inner_sub_pos_of_norm_eq_one (by simpa using hx)
      (by simpa using hmaps (sphere_subset_closedBall hx))
      fun h ↦ hfree x (sphere_subset_closedBall hx) h.symm
  have hDpos : ∀ x ∈ closedBall (0 : F) 1, 0 < rayDisc x (x - q x) := fun x hx ↦
    rayDisc_pos (by simpa using hx) (hvB x hx) fun h ↦ hapos x (by simpa using h)
  refine ⟨{x | x - q x ≠ 0} ∩ {x | 0 < rayDisc x (x - q x)}, fun x ↦ rayExit x (x - q x),
    (isOpen_ne_fun hv.continuous continuous_const).inter
      (isOpen_lt continuous_const (contDiff_rayDisc hv).continuous),
    fun x hx ↦ ⟨hvB x hx, hDpos x hx⟩,
    fun x hx ↦ (contDiffAt_rayExit hv hx.1 hx.2).contDiffWithinAt,
    fun x hx ↦ norm_rayExit (hvB x hx) (hDpos x hx).le, fun x hx ↦ ?_⟩
  exact rayExit_eq_self (by simpa using hx) (hapos x hx).le

/-- A nearest point of a set `K` to a point `x ∈ K` is `x` itself. -/
theorem _root_.eq_of_norm_sub_eq_iInf_of_mem {E : Type*} [NormedAddCommGroup E] {K : Set E}
    {x p : E} (hx : x ∈ K) (hxp : ‖x - p‖ = ⨅ w : K, ‖x - w‖) : p = x := by
  have hle : (⨅ w : K, ‖x - w‖) ≤ 0 := by
    have := ciInf_le (f := fun w : K ↦ ‖x - (w : E)‖)
      ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩ ⟨x, hx⟩
    simpa using this
  have h0 : ‖x - p‖ = 0 := le_antisymm (hxp ▸ hle) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- A map uniformly continuous on a nonempty complete convex set `K` of a real inner product space
agrees on `K` with a uniformly continuous map on the whole space (compose with the nearest-point
map onto `K`). -/
theorem _root_.UniformContinuousOn.exists_uniformContinuous_eqOn {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Y : Type*} [UniformSpace Y] {f : E → Y}
    {K : Set E} (hf : UniformContinuousOn f K) (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) : ∃ g : E → Y, UniformContinuous g ∧ EqOn g f K := by
  obtain ⟨π, hπL, hπ⟩ := exists_lipschitzWith_nearestPoint hne hc hK
  refine ⟨f ∘ π, uniformContinuousOn_univ.1 (hf.comp hπL.uniformContinuous.uniformContinuousOn
    fun x _ ↦ (hπ x).1), fun x hx ↦ ?_⟩
  simp only [Function.comp_apply, eq_of_norm_sub_eq_iInf_of_mem hx (hπ x).2]

/-- **B6.** A map continuous on the closed unit ball is uniformly approximated there by smooth
maps. -/
theorem exists_contDiff_approx_on_closedBall {f : F → F} (hf : ContinuousOn f (closedBall 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ p : F → F, ContDiff ℝ ∞ p ∧ ∀ x ∈ closedBall (0 : F) 1, dist (p x) (f x) < ε := by
  obtain ⟨g, hg, hgf⟩ :=
    ((isCompact_closedBall 0 1).uniformContinuousOn_of_continuous hf).exists_uniformContinuous_eqOn
      (nonempty_closedBall.2 zero_le_one) isClosed_closedBall.isComplete (convex_closedBall 0 1)
  obtain ⟨p, hp, hpf⟩ := hg.exists_contDiff_dist_le hε
  exact ⟨p, hp, fun x hx ↦ hgf hx ▸ hpf x⟩

/-- A map continuous on a compact set `K` of a normed group and without fixed points in `K` moves
every point of `K` by at least some `δ > 0`. -/
theorem _root_.IsCompact.exists_pos_forall_le_norm_sub {E : Type*} [NormedAddCommGroup E]
    {K : Set E} (hK : IsCompact K) {f : E → E} (hf : ContinuousOn f K)
    (hfree : ∀ x ∈ K, f x ≠ x) : ∃ δ > 0, ∀ x ∈ K, δ ≤ ‖f x - x‖ := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  obtain ⟨x₀, hx₀, hmin⟩ := hK.exists_isMinOn hne (hf.sub continuousOn_id).norm
  exact ⟨_, norm_pos_iff.2 (sub_ne_zero.2 (hfree x₀ hx₀)), fun x hx ↦ hmin hx⟩

/-- If `‖y‖ ≤ 1` and `‖z - y‖ < ε`, then the rescaled point `(1 + ε)⁻¹ • z` lies in the closed unit
ball and is `2 ε`-close to `y`. -/
theorem norm_inv_one_add_smul_le_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y z : E} {ε : ℝ} (hε : 0 < ε) (hy : ‖y‖ ≤ 1) (hz : ‖z - y‖ < ε) :
    ‖(1 + ε)⁻¹ • z‖ ≤ 1 ∧ ‖(1 + ε)⁻¹ • z - y‖ < 2 * ε := by
  have hz1 : ‖z‖ ≤ 1 + ε := by
    linarith [norm_le_norm_add_norm_sub' z y, norm_sub_rev z y]
  have hs : ‖(1 + ε)⁻¹ • z - z‖ ≤ ε := by
    have e : (1 + ε)⁻¹ • z - z = (-(ε / (1 + ε))) • z := by
      rw [show (1 + ε)⁻¹ • z - z = ((1 + ε)⁻¹ - 1) • z by rw [sub_smul, one_smul]]
      congr 1; field_simp; ring
    rw [e, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)]
    calc ε / (1 + ε) * ‖z‖ ≤ ε / (1 + ε) * (1 + ε) := by gcongr
      _ = ε := by field_simp
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_one₀ (by positivity)]
    exact hz1
  · calc ‖(1 + ε)⁻¹ • z - y‖ ≤ ‖(1 + ε)⁻¹ • z - z‖ + ‖z - y‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < 2 * ε := by linarith

/-- **B6'.** A continuous self-map of the closed unit ball is uniformly approximated there by smooth
self-maps of the ball. -/
theorem exists_contDiff_mapsTo_approx_on_closedBall {f : F → F}
    (hf : ContinuousOn f (closedBall 0 1)) (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ q : F → F, ContDiff ℝ ∞ q ∧ MapsTo q (closedBall 0 1) (closedBall 0 1) ∧
      ∀ x ∈ closedBall (0 : F) 1, ‖q x - f x‖ < ε := by
  obtain ⟨p, hp, hpf⟩ := exists_contDiff_approx_on_closedBall hf (half_pos hε)
  have key x (hx : x ∈ closedBall (0 : F) 1) :=
    norm_inv_one_add_smul_le_one (half_pos hε) (by simpa using hmaps hx)
      (by rw [← dist_eq_norm]; exact hpf x hx)
  refine ⟨fun x ↦ (1 + ε / 2)⁻¹ • p x, contDiff_const.smul hp,
    fun x hx ↦ by simpa using (key x hx).1, fun x hx ↦ ?_⟩
  simpa [mul_div_cancel₀] using (key x hx).2

/-- **B8.** Brouwer's fixed point theorem for the closed unit ball of a finite-dimensional real
inner product space. -/
theorem exists_fixedPoint_closedBall {f : F → F} (hf : ContinuousOn f (closedBall 0 1))
    (hmaps : MapsTo f (closedBall 0 1) (closedBall 0 1)) :
    ∃ x ∈ closedBall (0 : F) 1, Function.IsFixedPt f x := by
  by_contra hcon
  obtain ⟨δ, hδ, hmin⟩ := (isCompact_closedBall (0 : F) 1).exists_pos_forall_le_norm_sub hf
    fun x hx h ↦ hcon ⟨x, hx, h⟩
  obtain ⟨q, hq, hqmaps, hqf⟩ := exists_contDiff_mapsTo_approx_on_closedBall hf hmaps hδ
  obtain ⟨U, r, hU, hBU, hr, hnorm, hsph⟩ := exists_C1_retraction_of_fixedPointFree
    (hq.of_le (by exact_mod_cast le_top)) hqmaps fun x hx hqx ↦
      (hmin x hx).not_gt (by simpa [hqx, norm_sub_rev] using hqf x hx)
  borelize F
  exact not_exists_C1_retraction hU hBU hr hnorm hsph

end Brouwer
