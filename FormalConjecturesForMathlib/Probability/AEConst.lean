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

public import Mathlib.Probability.Independence.Integration
public import Mathlib.Topology.Order.CountableSeparating

/-!
# Almost everywhere constant random variables

* `MeasureTheory.measure_lt_rat_eq_zero_or_one_of_measure_Ioo_rat`: if the preimages of rational
  open intervals have probability `0` or `1`, so do the sublevel sets at rationals.
* `MeasureTheory.ae_lt_or_ae_not_lt_of_measure_lt_rat`: then, for every real `c`, almost surely
  `f < c` or almost surely `¬ f < c`.
* `MeasureTheory.exists_ae_eq_const_of_measure_Ioo_rat`: a real random variable whose preimages of
  rational open intervals all have probability `0` or `1` is almost everywhere constant (the
  half-lines `Iio c` separate the points of `ℝ`, see
  `Filter.exists_eventuallyEq_const_of_forall_separating`).
* `MeasureTheory.exists_rat_measureReal_Ioo_pos_lt_one`: the contrapositive form.
* `ProbabilityTheory.IndepFun.integral_sub_integral_mul_eq_zero`: if `X` is independent of `G`,
  then `E[(X - E X) G] = 0`.
-/

@[expose] public section

open Set

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If the preimages under `f` of all open intervals with rational end points have probability `0`
or `1`, then so do the sublevel sets `{t | f t < q}` at rational `q`. -/
theorem measure_lt_rat_eq_zero_or_one_of_measure_Ioo_rat (f : Ω → ℝ)
    (h : ∀ a b : ℚ, μ (f ⁻¹' Ioo (a : ℝ) b) = 0 ∨ μ (f ⁻¹' Ioo (a : ℝ) b) = 1) (q : ℚ) :
    μ {t | f t < q} = 0 ∨ μ {t | f t < q} = 1 := by
  refine or_iff_not_imp_left.2 fun h0 ↦ ?_
  have hU : {t | f t < q} = ⋃ n : ℕ, f ⁻¹' Ioo ((q - n : ℚ) : ℝ) q := by
    ext t
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, mem_Ioo]
    refine ⟨fun ht ↦ ?_, fun ⟨_, ht⟩ ↦ ht.2⟩
    obtain ⟨n, hn⟩ := exists_nat_gt ((q : ℝ) - f t)
    exact ⟨n, by push_cast; linarith, ht⟩
  rw [hU, measure_iUnion_null_iff] at h0
  push Not at h0
  obtain ⟨n, hn⟩ := h0
  refine le_antisymm prob_le_one ((h (q - n) q).resolve_left hn ▸ ?_)
  exact measure_mono fun t ht ↦ ht.2

/-- If the sublevel sets `{t | f t < q}` at rational `q` all have probability `0` or `1`, then for
every real `c`, either almost surely `f < c` or almost surely `¬ f < c`. -/
theorem ae_lt_or_ae_not_lt_of_measure_lt_rat (f : Ω → ℝ) (hf : Measurable f)
    (hG : ∀ q : ℚ, μ {t | f t < q} = 0 ∨ μ {t | f t < q} = 1) (c : ℝ) :
    (∀ᵐ t ∂μ, f t < c) ∨ ∀ᵐ t ∂μ, ¬ f t < c := by
  by_cases h0 : ∀ q : ℚ, (q : ℝ) < c → μ {t | f t < q} = 0
  · right
    rw [ae_iff]
    simp only [not_not]
    refine measure_mono_null (fun t (ht : f t < c) ↦ ?_)
      ((measure_biUnion_null_iff (to_countable {q : ℚ | (q : ℝ) < c})).2 h0)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn ht
    exact mem_biUnion hq₂ hq₁
  · left
    push Not at h0
    obtain ⟨q, hqc, hq⟩ := h0
    have hfull : ∀ᵐ t ∂μ, f t < q :=
      ae_iff.2 <| (prob_compl_eq_zero_iff (measurableSet_lt hf measurable_const)).2
        ((hG q).resolve_left hq)
    exact hfull.mono fun t ht ↦ ht.trans hqc

/-- A real random variable whose preimages of open intervals with rational end points all have
probability `0` or `1` is almost everywhere constant. -/
theorem exists_ae_eq_const_of_measure_Ioo_rat (f : Ω → ℝ) (hf : Measurable f)
    (h : ∀ a b : ℚ, μ (f ⁻¹' Ioo (a : ℝ) b) = 0 ∨ μ (f ⁻¹' Ioo (a : ℝ) b) = 1) :
    ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating (· ∈ range (Iio : ℝ → Set ℝ)) ?_
  rintro _ ⟨c, rfl⟩
  simpa only [mem_Iio] using ae_lt_or_ae_not_lt_of_measure_lt_rat f hf
    (measure_lt_rat_eq_zero_or_one_of_measure_Ioo_rat f h) c

/-- A real random variable that is not almost everywhere constant takes values in some open interval
with rational end points with probability strictly between `0` and `1`. -/
theorem exists_rat_measureReal_Ioo_pos_lt_one (f : Ω → ℝ) (hf : Measurable f)
    (hc : ¬ ∃ c : ℝ, f =ᵐ[μ] fun _ ↦ c) :
    ∃ a b : ℚ, 0 < μ.real (f ⁻¹' Ioo (a : ℝ) b) ∧ μ.real (f ⁻¹' Ioo (a : ℝ) b) < 1 := by
  by_contra hn
  refine hc (exists_ae_eq_const_of_measure_Ioo_rat f hf fun a b ↦ ?_)
  have hn' : ¬ (0 < μ.real {t | (a : ℝ) < f t ∧ f t < b} ∧
      μ.real {t | (a : ℝ) < f t ∧ f t < b} < 1) := fun h' ↦ hn ⟨a, b, h'⟩
  have hle : μ.real {t | (a : ℝ) < f t ∧ f t < b} ≤ 1 := measureReal_le_one
  have hge : 0 ≤ μ.real {t | (a : ℝ) < f t ∧ f t < b} := measureReal_nonneg
  rcases hge.lt_or_eq with h0 | h0
  · right
    have h1 : μ.real {t | (a : ℝ) < f t ∧ f t < b} = 1 := by
      by_contra h1
      exact hn' ⟨h0, lt_of_le_of_ne hle h1⟩
    rw [measureReal_def, ENNReal.toReal_eq_one_iff] at h1
    exact h1
  · left
    rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
    exact h0.resolve_right (measure_ne_top μ _)

end MeasureTheory

namespace ProbabilityTheory

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- If `X` is independent of `G`, then `X - E X` is orthogonal to `G`. -/
theorem IndepFun.integral_sub_integral_mul_eq_zero {X G : Ω → ℝ} (hX : Measurable X)
    (hG : Measurable G) (hXi : Integrable X μ) (hXG : IndepFun X G μ) :
    ∫ t, (X t - ∫ s, X s ∂μ) * G t ∂μ = 0 := by
  have h1 := (hXG.comp (measurable_id.sub_const (∫ s, X s ∂μ))
    measurable_id).integral_mul_eq_mul_integral (hX.sub_const _).aestronglyMeasurable
    hG.aestronglyMeasurable
  have h2 : ∫ t, (X t - ∫ s, X s ∂μ) ∂μ = 0 := by
    rw [integral_sub hXi (integrable_const _), integral_const]
    simp
  simp only [Function.comp_def, id] at h1
  rw [show (fun t ↦ (X t - ∫ s, X s ∂μ) * G t) = (fun t ↦ X t - ∫ s, X s ∂μ) * G from rfl, h1, h2,
    zero_mul]

end ProbabilityTheory
