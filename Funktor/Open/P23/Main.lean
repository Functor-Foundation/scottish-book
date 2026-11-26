/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«23»

/-!
# Scottish Book Problem 23, Problem A: a saddle function that is not locally Lipschitz

The function `f(x, y) = √|x|` on the unit disc is a continuous saddle function which satisfies no
Lipschitz condition on the closed disc of radius `1 / 2`.

* `exists_exit`: a ray from a point of a bounded open set meets the boundary of the set.
* `exists_max_frontier`: a continuous function which is affine with a fixed slope along a fixed
  direction assumes its maximum over the closure of a bounded open set on the boundary of the set.
* `main`: the statement `scottish_book_23.parts.a`.
-/

namespace Funktor.Open.P23

open ScottishBook23 Metric Set

section general

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A ray from a point of a bounded open set meets the boundary of the set. -/
theorem exists_exit {U : Set E} (hU : IsOpen U) (hb : Bornology.IsBounded U) {q : E}
    (hq : q ∈ U) {v : E} (hv : v ≠ 0) : ∃ s : ℝ, 0 < s ∧ q + s • v ∈ frontier U := by
  let γ : ℝ → E := fun s ↦ q + s • v
  have hγ : Continuous γ := by fun_prop
  let A : Set ℝ := Ici 0 ∩ γ ⁻¹' Uᶜ
  have hAcl : IsClosed A := isClosed_Ici.inter (hU.isClosed_compl.preimage hγ)
  have hbdd : BddBelow A := ⟨0, fun s hs ↦ hs.1⟩
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hAne : A.Nonempty := by
    obtain ⟨R, hR⟩ := hb.subset_closedBall 0
    have hqR : ‖q‖ ≤ R := by simpa using hR hq
    have hs : 0 ≤ (R + ‖q‖ + 1) / ‖v‖ := div_nonneg (by linarith [norm_nonneg q]) hvpos.le
    refine ⟨(R + ‖q‖ + 1) / ‖v‖, hs, fun hmem ↦ ?_⟩
    have h1 : ‖q + ((R + ‖q‖ + 1) / ‖v‖) • v‖ ≤ R := by simpa using hR hmem
    have h2 : ‖((R + ‖q‖ + 1) / ‖v‖) • v‖ = R + ‖q‖ + 1 := by
      rw [norm_smul, Real.norm_of_nonneg hs, div_mul_cancel₀ _ hvpos.ne']
    have h3 : ‖((R + ‖q‖ + 1) / ‖v‖) • v‖ ≤ ‖q + ((R + ‖q‖ + 1) / ‖v‖) • v‖ + ‖q‖ := by
      have := norm_sub_le (q + ((R + ‖q‖ + 1) / ‖v‖) • v) q
      simpa using this
    linarith
  have hs₀ : sInf A ∈ A := hAcl.csInf_mem hAne hbdd
  have hpos : 0 < sInf A := by
    refine lt_of_le_of_ne hs₀.1 fun h0 ↦ hs₀.2 ?_
    rw [← h0]
    simpa [γ] using hq
  refine ⟨sInf A, hpos, ?_⟩
  rw [hU.frontier_eq]
  refine ⟨?_, hs₀.2⟩
  have hsub : γ '' Ico 0 (sInf A) ⊆ U := by
    rintro _ ⟨s, hs, rfl⟩
    by_contra hns
    exact absurd (csInf_le hbdd ⟨hs.1, hns⟩) (not_le.mpr hs.2)
  have hcl : sInf A ∈ closure (Ico 0 (sInf A)) := by
    rw [closure_Ico hpos.ne]
    exact right_mem_Icc.mpr hpos.le
  exact closure_mono hsub (image_closure_subset_closure_image hγ ⟨_, hcl, rfl⟩)

/-- A continuous function which is affine with a fixed slope along a fixed direction assumes its
maximum over the closure of a bounded open set on the boundary of the set. -/
theorem exists_max_frontier [ProperSpace E] {h : E → ℝ} (hc : Continuous h) {v : E}
    (hv : v ≠ 0) {c : ℝ} (hline : ∀ q s, h (q + s • v) = h q + c * s) {U : Set E}
    (hU : IsOpen U) (hne : U.Nonempty) (hb : Bornology.IsBounded U) :
    ∃ p ∈ frontier U, ∀ q ∈ closure U, h q ≤ h p := by
  have hcomp : IsCompact (closure U) := hb.isCompact_closure
  obtain ⟨q₀, hq₀, hmax⟩ := hcomp.exists_isMaxOn hne.closure hc.continuousOn
  by_cases hq₀U : q₀ ∈ U
  · rcases le_or_gt 0 c with hc0 | hc0
    · obtain ⟨s, hs, hfr⟩ := exists_exit hU hb hq₀U hv
      refine ⟨_, hfr, fun q hq ↦ (hmax hq).trans ?_⟩
      rw [hline]
      nlinarith
    · obtain ⟨s, hs, hfr⟩ := exists_exit hU hb hq₀U (neg_ne_zero.mpr hv)
      refine ⟨_, hfr, fun q hq ↦ (hmax hq).trans ?_⟩
      have : q₀ + s • -v = q₀ + (-s) • v := by rw [smul_neg, neg_smul]
      rw [this, hline]
      nlinarith
  · refine ⟨q₀, ?_, fun q hq ↦ hmax hq⟩
    rw [hU.frontier_eq]
    exact ⟨hq₀, hq₀U⟩

end general

/-- The counterexample: `f(x, y) = √|x|`. -/
noncomputable def f (p : E2) : ℝ := Real.sqrt |p 0|

theorem continuous_f : Continuous f := by
  unfold f
  fun_prop

/-- The vertical direction. -/
noncomputable def e₁ : E2 := EuclideanSpace.single 1 1

theorem e₁_ne_zero : e₁ ≠ 0 := by
  intro h
  have := congrArg (fun p : E2 ↦ p 1) h
  simp [e₁] at this

theorem isSaddle_f (C : Set E2) (hC : Bornology.IsBounded C) : IsSaddle f C := by
  intro a b U hU hne hUC
  have hb : Bornology.IsBounded U := hC.subset hUC
  have hcont : Continuous fun p : E2 ↦ f p - (a * p 0 + b * p 1) := by
    have := continuous_f
    fun_prop
  have hline : ∀ (q : E2) (s : ℝ),
      f (q + s • e₁) - (a * (q + s • e₁) 0 + b * (q + s • e₁) 1) =
        f q - (a * q 0 + b * q 1) + -b * s := by
    intro q s
    simp [f, e₁]
    ring
  refine ⟨exists_max_frontier hcont e₁_ne_zero hline hU hne hb, ?_⟩
  have hline' : ∀ (q : E2) (s : ℝ),
      -(f (q + s • e₁) - (a * (q + s • e₁) 0 + b * (q + s • e₁) 1)) =
        -(f q - (a * q 0 + b * q 1)) + b * s := by
    intro q s
    rw [hline]
    ring
  obtain ⟨p, hp, hmin⟩ := exists_max_frontier hcont.neg e₁_ne_zero hline' hU hne hb
  exact ⟨p, hp, fun q hq ↦ neg_le_neg_iff.mp (hmin q hq)⟩

theorem not_lipschitz_f : ¬ ∃ L : NNReal, LipschitzOnWith L f (closedBall (0 : E2) (1 / 2)) := by
  rintro ⟨L, hL⟩
  set u : ℝ := 1 / (2 * ((L : ℝ) + 1)) with hu
  have hL0 : (0 : ℝ) ≤ L := L.2
  have hupos : 0 < u := by positivity
  have hu2 : u ≤ 1 / 2 := by
    rw [hu, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  set p : E2 := (u ^ 2) • EuclideanSpace.single 0 1 with hp
  have hsingle : ‖(EuclideanSpace.single 0 1 : E2)‖ = 1 := by simp
  have hnorm : ‖p‖ = u ^ 2 := by
    rw [hp, norm_smul, hsingle, mul_one, Real.norm_of_nonneg (by positivity)]
  have hmem : p ∈ closedBall (0 : E2) (1 / 2) := by
    rw [mem_closedBall_zero_iff, hnorm]
    nlinarith
  have h0 : (0 : E2) ∈ closedBall (0 : E2) (1 / 2) := by simp
  have hd := hL.dist_le_mul p hmem 0 h0
  have hfp : f p = u := by
    have hp0 : p 0 = u ^ 2 := by simp [hp]
    rw [f, hp0, abs_of_nonneg (by positivity), Real.sqrt_sq hupos.le]
  have hf0 : f 0 = 0 := by simp [f]
  rw [hfp, hf0, dist_zero_right, dist_zero_right, hnorm, Real.norm_of_nonneg hupos.le] at hd
  have hLu : (L : ℝ) * u ≤ 1 / 2 := by
    rw [hu, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  nlinarith

theorem main : type_of% @scottish_book_23.parts.a :=
  ⟨ball 0 1, f, isOpen_ball, convex_ball 0 1, isBounded_ball, continuous_f,
    isSaddle_f _ isBounded_ball, 0, 1 / 2, by norm_num,
    closedBall_subset_ball (by norm_num), not_lipschitz_f⟩

end Funktor.Open.P23
