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

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Ray

/-!
# Radial contraction toward a closed set

For a set `s` in a real normed space with `0 ∈ s`, `radialContraction s` moves every point `x`
toward the origin along its ray by half its distance to `s`:
`x ↦ (1 - infDist x s / (2 ‖x‖)) • x`. On the ray through a unit vector `u` it acts as
`t ↦ t - infDist (t • u) s / 2`, which is strictly increasing and at least `t / 2`. Hence the map
is a continuous bijection fixing `s` pointwise, it tends to infinity at infinity, and when `s` is
closed its iterates at every point converge to a point of `s`.

In a proper space the map extends to a homeomorphism of the one-point compactification fixing `∞`
(`radialContractionOnePoint`). This is a flat-chart variant of the construction behind
Mycielski's answer to Problem 100 of the Scottish Book: homeomorphisms of a sphere can converge
pointwise onto any closed set containing the poles.

## Main statements

* `norm_radialContraction`: `‖radialContraction s x‖ = ‖x‖ - infDist x s / 2`.
* `continuous_radialContraction`, `radialContraction_injective`,
  `radialContraction_surjective`. Injectivity combines `sameRay_radialContraction`,
  `radialContraction_eq_zero_iff` and `abs_norm_sub_norm_le_of_radialContraction_eq`.
* `antitone_norm_iterate_radialContraction`, `iterate_radialContraction_eq_smul`: the iterates
  at `x` stay on the ray through `x` with antitone norms.
* `mem_of_radialContraction_eq_self`: for closed `s`, fixed points lie in `s`.
* `exists_tendsto_iterate_radialContraction`: iterates converge to a point of a closed `s`.
* `radialContractionOnePoint`: the extension to `OnePoint E` in a proper space.
* `OnePoint.map_iterate_coe`, `OnePoint.map_iterate_infty`: iterates of `OnePoint.map f`.
-/

@[expose] public section

open Set Metric Filter Topology OnePoint

namespace OnePoint

variable {X : Type*}

@[simp]
theorem map_iterate_coe (f : X → X) (m : ℕ) (x : X) :
    (OnePoint.map f)^[m] (x : OnePoint X) = ((f^[m] x : X) : OnePoint X) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl

@[simp]
theorem map_iterate_infty (f : X → X) (m : ℕ) : (OnePoint.map f)^[m] (∞ : OnePoint X) = ∞ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih]; rfl

end OnePoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}

/-- The radial contraction toward `s`: move `x` toward `0` along its ray by half its distance
to `s` (meant for `0 ∈ s`; otherwise the coefficient may be negative). -/
noncomputable def radialContraction (s : Set E) (x : E) : E :=
  (1 - infDist x s / (2 * ‖x‖)) • x

@[simp]
theorem radialContraction_zero (s : Set E) : radialContraction s 0 = 0 := by
  simp [radialContraction]

theorem radialContraction_of_mem {x : E} (hx : x ∈ s) : radialContraction s x = x := by
  simp [radialContraction, infDist_zero_of_mem hx]

section ZeroMem

variable (h0 : (0 : E) ∈ s)
include h0

omit [NormedSpace ℝ E] in
theorem infDist_le_norm_of_zero_mem (x : E) : infDist x s ≤ ‖x‖ := by
  simpa using infDist_le_dist_of_mem (x := x) h0

omit [NormedSpace ℝ E] in
private theorem half_le_coef (x : E) : 1 / 2 ≤ 1 - infDist x s / (2 * ‖x‖) := by
  rcases eq_or_ne x 0 with rfl | hx
  · norm_num
  · have hpos : 0 < 2 * ‖x‖ := by positivity
    have : infDist x s / (2 * ‖x‖) ≤ 1 / 2 := by
      rw [div_le_iff₀ hpos]; linarith [infDist_le_norm_of_zero_mem h0 x]
    linarith

theorem norm_radialContraction (x : E) :
    ‖radialContraction s x‖ = ‖x‖ - infDist x s / 2 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [infDist_zero_of_mem h0]
  · have hc := half_le_coef h0 x
    rw [radialContraction, norm_smul, Real.norm_of_nonneg (by linarith)]
    field_simp

theorem half_norm_le_norm_radialContraction (x : E) : ‖x‖ / 2 ≤ ‖radialContraction s x‖ := by
  rw [norm_radialContraction h0]
  linarith [infDist_le_norm_of_zero_mem h0 x]

theorem norm_radialContraction_le (x : E) : ‖radialContraction s x‖ ≤ ‖x‖ := by
  rw [norm_radialContraction h0]
  linarith [infDist_nonneg (x := x) (s := s)]

/-- `radialContraction s x` is a nonnegative multiple of `x`. -/
theorem exists_nonneg_smul_eq_radialContraction (x : E) :
    ∃ c : ℝ, 0 ≤ c ∧ radialContraction s x = c • x :=
  ⟨_, by linarith [half_le_coef h0 x], rfl⟩

theorem continuous_radialContraction : Continuous (radialContraction s) := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases eq_or_ne x 0 with rfl | hx
  · rw [ContinuousAt, radialContraction_zero]
    refine squeeze_zero_norm (fun y ↦ norm_radialContraction_le h0 y) tendsto_norm_zero
  · refine ContinuousAt.smul ?_ continuousAt_id
    refine continuousAt_const.sub ((continuous_infDist_pt s).continuousAt.div
      (continuousAt_const.mul continuous_norm.continuousAt) ?_)
    positivity

/-- The radial contraction toward `s ∋ 0` keeps every point on its own ray. -/
theorem sameRay_radialContraction (x : E) : SameRay ℝ x (radialContraction s x) :=
  SameRay.sameRay_nonneg_smul_right x (by linarith [half_le_coef h0 x])

/-- The radial contraction toward `s ∋ 0` vanishes exactly at the origin. -/
theorem radialContraction_eq_zero_iff {x : E} : radialContraction s x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ radialContraction_zero s⟩
  have := half_norm_le_norm_radialContraction h0 x
  rw [hx, norm_zero] at this
  exact norm_le_zero_iff.1 (by linarith [norm_nonneg x])

/-- If two points have the same image under the radial contraction toward `s ∋ 0`, their norms
differ by at most half their distance, because `infDist · s` is `1`-Lipschitz. -/
theorem abs_norm_sub_norm_le_of_radialContraction_eq {x y : E}
    (hxy : radialContraction s x = radialContraction s y) : |‖x‖ - ‖y‖| ≤ ‖x - y‖ / 2 := by
  have heq : ‖x‖ - infDist x s / 2 = ‖y‖ - infDist y s / 2 := by
    rw [← norm_radialContraction h0, ← norm_radialContraction h0, hxy]
  have d1 := infDist_le_infDist_add_dist (x := x) (y := y) (s := s)
  have d2 := infDist_le_infDist_add_dist (x := y) (y := x) (s := s)
  rw [dist_eq_norm] at d1
  rw [dist_eq_norm, norm_sub_rev] at d2
  rw [abs_le]
  constructor <;> linarith

theorem radialContraction_injective : Function.Injective (radialContraction s) := by
  intro x y hxy
  have hr : SameRay ℝ x y := (sameRay_radialContraction h0 x).trans
    (hxy ▸ (sameRay_radialContraction h0 y).symm)
    fun h ↦ Or.inl ((radialContraction_eq_zero_iff h0).1 h)
  have h1 := hr.norm_sub
  have h2 := abs_norm_sub_norm_le_of_radialContraction_eq h0 hxy
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  linarith [norm_nonneg (x - y)]

/-- Every vector is hit: on each ray `t ↦ t - infDist (t • u) s / 2` runs from `0` to `∞`. -/
theorem radialContraction_surjective : Function.Surjective (radialContraction s) := by
  intro y
  rcases eq_or_ne y 0 with rfl | hy
  · exact ⟨0, radialContraction_zero s⟩
  set u : E := ‖y‖⁻¹ • y
  have hu : ‖u‖ = 1 := by simp [u, norm_smul, hy]
  set φ : ℝ → ℝ := fun t ↦ ‖radialContraction s (t • u)‖
  have hφ : Continuous φ := continuous_norm.comp
    ((continuous_radialContraction h0).comp (continuous_id.smul continuous_const))
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ2 : ‖y‖ ≤ φ (2 * ‖y‖) := by
    have := half_norm_le_norm_radialContraction h0 ((2 * ‖y‖) • u)
    rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (by positivity)] at this
    simp only [φ]; linarith
  obtain ⟨t, ⟨ht0, -⟩, htφ⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ 2 * ‖y‖)
    hφ.continuousOn ⟨by rw [hφ0]; positivity, hφ2⟩
  refine ⟨t • u, ?_⟩
  obtain ⟨c, hc0, hc⟩ := exists_nonneg_smul_eq_radialContraction h0 (t • u)
  have hn : ‖radialContraction s (t • u)‖ = ‖y‖ := htφ
  rw [hc, smul_smul] at hn ⊢
  rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (mul_nonneg hc0 ht0)] at hn
  rw [hn]
  simp [u, smul_smul, hy]

theorem radialContraction_bijective : Function.Bijective (radialContraction s) :=
  ⟨radialContraction_injective h0, radialContraction_surjective h0⟩

theorem tendsto_radialContraction_cobounded :
    Tendsto (radialContraction s) (Bornology.cobounded E) (Bornology.cobounded E) := by
  rw [← comap_norm_atTop, tendsto_comap_iff]
  exact tendsto_atTop_mono (half_norm_le_norm_radialContraction h0)
    (tendsto_comap.atTop_div_const two_pos)

/-- The norms of the iterates of the radial contraction toward `s ∋ 0` are antitone. -/
theorem antitone_norm_iterate_radialContraction (x : E) :
    Antitone fun m : ℕ ↦ ‖(radialContraction s)^[m] x‖ :=
  antitone_nat_of_succ_le fun m ↦ by
    simpa only [Function.iterate_succ_apply'] using norm_radialContraction_le h0 _

/-- For `x ≠ 0`, every iterate of the radial contraction toward `s ∋ 0` at `x` is the multiple
`(‖f^[m] x‖ / ‖x‖) • x` of `x`: the iterates stay on the ray through `x`. -/
theorem iterate_radialContraction_eq_smul {x : E} (hx : x ≠ 0) (m : ℕ) :
    (radialContraction s)^[m] x = (‖(radialContraction s)^[m] x‖ / ‖x‖) • x := by
  obtain ⟨μ, hμ, hm⟩ : ∃ μ : ℝ, 0 ≤ μ ∧ (radialContraction s)^[m] x = μ • x := by
    induction m with
    | zero => exact ⟨1, zero_le_one, by simp⟩
    | succ m ih =>
      obtain ⟨μ, hμ, hm⟩ := ih
      obtain ⟨c, hc, hcx⟩ :=
        exists_nonneg_smul_eq_radialContraction h0 ((radialContraction s)^[m] x)
      exact ⟨c * μ, mul_nonneg hc hμ, by rw [Function.iterate_succ_apply', hcx, hm, smul_smul]⟩
  rw [hm, norm_smul, Real.norm_of_nonneg hμ, mul_div_assoc, div_self (norm_ne_zero_iff.2 hx),
    mul_one]

/-- For closed `s ∋ 0`, every fixed point of the radial contraction toward `s` lies in `s`. -/
theorem mem_of_radialContraction_eq_self (hs : IsClosed s) {x : E}
    (hx : radialContraction s x = x) : x ∈ s := by
  have := norm_radialContraction h0 x
  rw [hx] at this
  rw [← hs.closure_eq, mem_closure_iff_infDist_zero ⟨0, h0⟩]
  linarith

/-- For closed `s ∋ 0`, the iterates of the radial contraction at any point converge to a point
of `s`. -/
theorem exists_tendsto_iterate_radialContraction (hs : IsClosed s) (x : E) :
    ∃ L ∈ s, Tendsto (fun m ↦ (radialContraction s)^[m] x) atTop (𝓝 L) := by
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨0, h0, by simp [Function.iterate_fixed (radialContraction_zero s)]⟩
  have hrt := tendsto_atTop_ciInf (antitone_norm_iterate_radialContraction h0 x)
    ⟨0, by rintro _ ⟨m, rfl⟩; exact norm_nonneg _⟩
  have hL : Tendsto (fun m ↦ (radialContraction s)^[m] x) atTop
      (𝓝 (((⨅ m, ‖(radialContraction s)^[m] x‖) / ‖x‖) • x)) :=
    ((hrt.div_const _).smul_const x).congr fun m ↦
      (iterate_radialContraction_eq_smul h0 hx m).symm
  have h1 := (tendsto_add_atTop_iff_nat 1).2 hL
  simp only [Function.iterate_succ_apply'] at h1
  exact ⟨_, mem_of_radialContraction_eq_self h0 hs
    (tendsto_nhds_unique (((continuous_radialContraction h0).tendsto _).comp hL) h1), hL⟩

variable [ProperSpace E]

/-- In a proper space, the radial contraction toward `s ∋ 0` extends to a homeomorphism of the
one-point compactification fixing `∞`. -/
noncomputable def radialContractionOnePoint : OnePoint E ≃ₜ OnePoint E :=
  have hc : Continuous (OnePoint.map (radialContraction s)) := by
    refine OnePoint.continuous_map (continuous_radialContraction h0) ?_
    rw [coclosedCompact_eq_cocompact, ← Metric.cobounded_eq_cocompact]
    exact tendsto_radialContraction_cobounded h0
  have hb : Function.Bijective (OnePoint.map (radialContraction s)) := by
    constructor
    · intro p q hpq
      induction p using OnePoint.rec <;> induction q using OnePoint.rec
      · rfl
      · exact absurd hpq.symm (OnePoint.coe_ne_infty _)
      · exact absurd hpq (OnePoint.coe_ne_infty _)
      · exact congrArg _ (radialContraction_injective h0 (OnePoint.coe_injective hpq))
    · intro q
      induction q using OnePoint.rec
      · exact ⟨∞, rfl⟩
      · obtain ⟨x, hx⟩ := radialContraction_surjective h0 ‹E›
        exact ⟨x, congrArg _ hx⟩
  hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hb)

theorem coe_radialContractionOnePoint :
    ⇑(radialContractionOnePoint h0) = OnePoint.map (radialContraction s) :=
  rfl

@[simp]
theorem radialContractionOnePoint_coe (x : E) :
    radialContractionOnePoint h0 (x : OnePoint E) = ((radialContraction s x : E) : OnePoint E) :=
  rfl

@[simp]
theorem radialContractionOnePoint_infty : radialContractionOnePoint h0 ∞ = ∞ :=
  rfl

theorem radialContractionOnePoint_iterate (m : ℕ) (p : OnePoint E) :
    (radialContractionOnePoint h0)^[m] p = (OnePoint.map (radialContraction s))^[m] p := by
  rw [coe_radialContractionOnePoint]

end ZeroMem
