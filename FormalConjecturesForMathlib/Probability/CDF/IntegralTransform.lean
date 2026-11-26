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

public import Mathlib.Probability.CDF
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# The probability integral transform

For a probability measure `ρ` on `ℝ` without atoms, `cdf ρ` is continuous
(`ProbabilityTheory.continuous_cdf`) and pushes `ρ` forward to the uniform distribution on
`[0, 1)` (`ProbabilityTheory.map_cdf_eq_of_continuous`). The proof computes the measure of
the sublevel sets `cdf ρ ⁻¹' Iic t`: they are empty below level `0`
(`ProbabilityTheory.cdf_preimage_Iic_of_neg`), the whole line from level `1` on
(`ProbabilityTheory.cdf_preimage_Iic_of_one_le`), and have measure `t` in between
(`ProbabilityTheory.measure_cdf_preimage_Iic`).

Used for the separable case of Problem 191 of the Scottish Book.
-/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace ProbabilityTheory


variable (ρ : Measure ℝ) [IsProbabilityMeasure ρ]

/-- The distribution function of an atomless probability measure on `ℝ` is continuous. -/
lemma continuous_cdf [NullSingletonClass ρ] : Continuous (cdf ρ) := by
  rw [continuous_iff_continuousAt]
  intro a
  rw [(monotone_cdf ρ).continuousAt_iff_leftLim_eq_rightLim, (cdf ρ).rightLim_eq a]
  have h1 := (cdf ρ).measure_singleton a
  rw [measure_cdf, MeasureTheory.measure_singleton] at h1
  have hle : Function.leftLim (cdf ρ) a ≤ cdf ρ a := (monotone_cdf ρ).leftLim_le le_rfl
  have : cdf ρ a - Function.leftLim (cdf ρ) a ≤ 0 := ENNReal.ofReal_eq_zero.1 h1.symm
  linarith

omit [IsProbabilityMeasure ρ] in
/-- Below level `t < 1`, the sublevel set of a continuous distribution function is a closed
half-line on whose endpoint the distribution function equals `t`. -/
lemma exists_cdf_le_eq_Iic (hc : Continuous (cdf ρ)) {t : ℝ} (ht1 : t < 1)
    (hne : ∃ y, cdf ρ y ≤ t) : ∃ a, {y | cdf ρ y ≤ t} = Iic a ∧ cdf ρ a = t := by
  set A := {y | cdf ρ y ≤ t} with hAdef
  have hcl : IsClosed A := isClosed_le hc continuous_const
  have hbdd : BddAbove A := by
    obtain ⟨y0, hy0⟩ := eventually_atTop.1 ((tendsto_cdf_atTop ρ).eventually (lt_mem_nhds ht1))
    refine ⟨y0, fun y hy ↦ not_lt.1 fun hlt ↦ ?_⟩
    exact absurd (hy0 y hlt.le) (not_lt.2 hy)
  have ha : sSup A ∈ A := hcl.csSup_mem hne hbdd
  refine ⟨sSup A, ?_, le_antisymm ha (not_lt.1 fun hlt ↦ ?_)⟩
  · ext y
    exact ⟨fun hy ↦ le_csSup hbdd hy, fun hy ↦ (monotone_cdf ρ hy).trans ha⟩
  · obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
      (hc.continuousAt.eventually (gt_mem_nhds hlt))
    have hmem : sSup A + ε / 2 ∈ A := by
      refine (hball ?_).le
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have := le_csSup hbdd hmem
    linarith

/-- The Lebesgue measure of `(-∞, c] ∩ [0, 1)` for `c ∈ [0, 1]`. -/
lemma _root_.Real.volume_Iic_inter_Ico {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    volume (Iic c ∩ Ico (0 : ℝ) 1) = ENNReal.ofReal c := by
  rcases h1.lt_or_eq with h1 | rfl
  · have : Iic c ∩ Ico (0 : ℝ) 1 = Icc 0 c := by
      ext y
      simp only [mem_inter_iff, mem_Iic, mem_Ico, mem_Icc]
      constructor
      · rintro ⟨h, h', -⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨h, h', by linarith⟩
    rw [this, Real.volume_Icc, sub_zero]
  · rw [inter_eq_right.2 fun y hy ↦ hy.2.le, Real.volume_Ico, sub_zero]

/- ### Sublevel sets of the distribution function -/

omit [IsProbabilityMeasure ρ] in
/-- Below level `0`, no point lies in a sublevel set of the distribution function. -/
lemma cdf_preimage_Iic_of_neg {t : ℝ} (ht : t < 0) : cdf ρ ⁻¹' Iic t = ∅ :=
  eq_empty_of_forall_notMem fun y hy ↦ (cdf_nonneg ρ y).not_gt (lt_of_le_of_lt hy ht)

omit [IsProbabilityMeasure ρ] in
/-- From level `1` on, the sublevel set of the distribution function is the whole line. -/
lemma cdf_preimage_Iic_of_one_le {t : ℝ} (ht : 1 ≤ t) : cdf ρ ⁻¹' Iic t = univ :=
  eq_univ_of_forall fun y ↦ (cdf_le_one ρ y).trans ht

/-- For a continuous distribution function and a level `t ∈ [0, 1)`, the sublevel set
`{y | cdf ρ y ≤ t}` has measure `t`. -/
lemma measure_cdf_preimage_Iic (hc : Continuous (cdf ρ)) {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1) :
    ρ (cdf ρ ⁻¹' Iic t) = ENNReal.ofReal t := by
  by_cases hne : ∃ y, cdf ρ y ≤ t
  · obtain ⟨a, ha, hat⟩ := exists_cdf_le_eq_Iic ρ hc h1 hne
    rw [show (cdf ρ) ⁻¹' Iic t = {y | cdf ρ y ≤ t} from rfl, ha, ← ofReal_cdf, hat]
  push Not at hne
  obtain rfl : 0 = t := h0.eq_or_lt.resolve_right fun htpos ↦ by
    obtain ⟨y, hy⟩ := ((tendsto_cdf_atBot ρ).eventually (gt_mem_nhds htpos)).exists
    exact (hne y).not_gt hy
  rw [eq_empty_of_forall_notMem (s := cdf ρ ⁻¹' Iic 0) fun y hy ↦ (hne y).not_ge hy,
    measure_empty, ENNReal.ofReal_zero]

/- ### The probability integral transform -/

/-- **Probability integral transform**: an atomless law pushed forward by its distribution
function is the uniform law on `[0, 1)`. -/
theorem map_cdf_eq_of_continuous (hc : Continuous (cdf ρ)) :
    ρ.map (cdf ρ) = volume.restrict (Ico 0 1) := by
  have hm : Measurable (cdf ρ) := (monotone_cdf ρ).measurable
  refine Measure.ext_of_Iic _ _ fun t ↦ ?_
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with h0 | h0
  · have e2 : Iic t ∩ Ico (0 : ℝ) 1 = ∅ :=
      ((Iic_disjoint_Ici.2 h0.not_ge).mono_right Ico_subset_Ici_self).inter_eq
    rw [cdf_preimage_Iic_of_neg ρ h0, e2, measure_empty, measure_empty]
  rcases lt_or_ge t 1 with h1 | h1
  · rw [Real.volume_Iic_inter_Ico h0 h1.le, measure_cdf_preimage_Iic ρ hc h0 h1]
  · have e2 : Iic t ∩ Ico (0 : ℝ) 1 = Ico 0 1 := inter_eq_right.2 fun y hy ↦ hy.2.le.trans h1
    rw [cdf_preimage_Iic_of_one_le ρ h1, e2, measure_univ, Real.volume_Ico, sub_zero,
      ENNReal.ofReal_one]

end ProbabilityTheory
