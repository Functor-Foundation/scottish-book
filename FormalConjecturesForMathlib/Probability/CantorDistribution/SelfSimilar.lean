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

public import FormalConjecturesForMathlib.Probability.CantorDistribution

/-!
# Self-similarity of the Cantor staircase

The fair coin measure on `ℕ → Bool` is the product of its first coordinate and of its image under
the shift. Since the coding of the Cantor set satisfies `code x = d / 3 + code (shift x) / 3` with
`d = 0` or `d = 2` according to the first bit of `x`, the Cantor function satisfies the two
functional equations

* `cantorStaircase (t / 3) = cantorStaircase t / 2` for `t ≤ 1`,
* `cantorStaircase ((t + 2) / 3) = 1 / 2 + cantorStaircase t / 2` for `0 ≤ t`.

## Main statements

* `CantorSpace.shift_preimage_pi_inter_head`: a pulled-back cylinder cut by the first bit is a
  cylinder.
* `CantorSpace.two_smul_map_shift_restrict_head`: twice the image under the shift of the fair coin
  measure restricted to `{x | x 0 = b}` is the fair coin measure.
* `CantorSpace.coinMeasure_head_inter_shift`: the first bit is independent of the shifted
  sequence, which is again distributed as the fair coin measure.
* `CantorSpace.cantorSetCode_eq`: the recursion for the coding.
* `ProbabilityTheory.cantorStaircase_div_three`,
  `ProbabilityTheory.cantorStaircase_add_two_div_three`: the two functional equations.
* `ProbabilityTheory.cantorStaircase_eq_half`: the Cantor function is `1 / 2` on `[1 / 3, 2 / 3]`.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace CantorSpace

/-- The shift on Cantor space: forget the first bit. -/
def shift (x : ℕ → Bool) : ℕ → Bool := fun i ↦ x (i + 1)

theorem measurable_shift : Measurable shift :=
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

theorem measurableSet_head (b : Bool) : MeasurableSet {x : ℕ → Bool | x 0 = b} :=
  (measurable_pi_apply (0 : ℕ) : Measurable fun x : ℕ → Bool ↦ x 0) (measurableSet_singleton b)

/-- A cylinder pulled back by the shift and intersected with `{x | x 0 = b}` is the cylinder over
`0` and the shifted index set, with `{b}` in coordinate `0`. -/
theorem shift_preimage_pi_inter_head (b : Bool) (s : Finset ℕ) (t : ℕ → Set Bool) :
    shift ⁻¹' (Set.pi s t) ∩ {x | x 0 = b} =
      Set.pi (insert 0 (s.map ⟨Nat.succ, Nat.succ_injective⟩) : Finset ℕ)
        (fun i ↦ if i = 0 then {b} else t (i - 1)) := by
  ext x
  simp only [mem_inter_iff, mem_preimage, Set.mem_pi, Finset.mem_coe, mem_ofPred_eq,
    Finset.mem_insert, Finset.mem_map, Function.Embedding.coeFn_mk, shift]
  constructor
  · rintro ⟨h1, h2⟩ i (rfl | ⟨j, hj, rfl⟩)
    · simp [h2]
    · simpa using h1 j hj
  · intro h
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · simpa using h (j + 1) (Or.inr ⟨j, hj, rfl⟩)
    · simpa using h 0 (Or.inl rfl)

/-- Twice the image under the shift of the fair coin measure restricted to `{x | x 0 = b}` is the
fair coin measure. -/
theorem two_smul_map_shift_restrict_head (b : Bool) :
    (2 : ℝ≥0∞) • ((coinMeasure.restrict {x | x 0 = b}).map shift) = coinMeasure := by
  refine Measure.eq_infinitePi _ fun s t ht ↦ ?_
  have hpi : MeasurableSet (Set.pi (s : Set ℕ) t) :=
    MeasurableSet.pi s.countable_toSet fun i _ ↦ ht i
  have ht' : ∀ i, MeasurableSet (if i = 0 then {b} else t (i - 1)) := fun i ↦ by
    split_ifs
    · exact measurableSet_singleton b
    · exact ht _
  rw [Measure.smul_apply, Measure.map_apply measurable_shift hpi,
    Measure.restrict_apply (measurable_shift hpi), shift_preimage_pi_inter_head, coinMeasure,
    Measure.infinitePi_pi _ fun i _ ↦ ht' i, Finset.prod_insert (by simp), Finset.prod_map]
  have h0 : (PMF.uniformOfFintype Bool).toMeasure {b} = 2⁻¹ := by
    simp [PMF.uniformOfFintype_apply]
  rw [if_pos rfl, h0, smul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  exact Finset.prod_congr rfl fun i _ ↦ by simp

/-- The first bit is independent of the shifted sequence, and the shifted sequence is distributed
as the fair coin measure. -/
theorem coinMeasure_head_inter_shift (b : Bool) {A : Set (ℕ → Bool)} (hA : MeasurableSet A) :
    coinMeasure ({x | x 0 = b} ∩ shift ⁻¹' A) = 2⁻¹ * coinMeasure A := by
  have h := congrArg (fun μ : Measure (ℕ → Bool) ↦ μ A) (two_smul_map_shift_restrict_head b)
  simp only [Measure.smul_apply, smul_eq_mul] at h
  rw [Measure.map_apply measurable_shift hA, Measure.restrict_apply (measurable_shift hA),
    inter_comm] at h
  rw [← h, ← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]

theorem coinMeasure_head (b : Bool) : coinMeasure {x | x 0 = b} = 2⁻¹ := by
  have := coinMeasure_head_inter_shift b MeasurableSet.univ
  simpa using this

theorem cantorSetCode_eq_ofDigits (x : ℕ → Bool) :
    cantorSetCode x = Real.ofDigits (fun i ↦ cond (x i) (2 : Fin 3) 0) := rfl

/-- The recursion for the coding of the Cantor set. -/
theorem cantorSetCode_eq (x : ℕ → Bool) :
    cantorSetCode x = (cond (x 0) 2 0 + cantorSetCode (shift x)) / 3 := by
  rw [cantorSetCode_eq_ofDigits, cantorSetCode_eq_ofDigits,
    Real.ofDigits_eq_sum_add_ofDigits _ 1]
  simp only [Finset.range_one, Finset.sum_singleton, Real.ofDigitsTerm, shift]
  cases x 0 <;> simp <;> ring

theorem cantorSetCode_nonneg (x : ℕ → Bool) : 0 ≤ cantorSetCode x :=
  (cantorSet_subset_unitInterval (cantorSetCode_mem x)).1

theorem cantorSetCode_le_one (x : ℕ → Bool) : cantorSetCode x ≤ 1 :=
  (cantorSet_subset_unitInterval (cantorSetCode_mem x)).2

end CantorSpace

namespace ProbabilityTheory

open CantorSpace

theorem cantorStaircase_eq_coinMeasure (u : ℝ) :
    cantorStaircase u = (coinMeasure (cantorSetCode ⁻¹' Iic u)).toReal := by
  rw [cantorStaircase_eq, measureReal_def, cantorDistribution,
    Measure.map_apply continuous_cantorSetCode.measurable measurableSet_Iic]

/-- First functional equation of the Cantor function. -/
theorem cantorStaircase_div_three {t : ℝ} (ht : t ≤ 1) :
    cantorStaircase (t / 3) = cantorStaircase t / 2 := by
  have hset : cantorSetCode ⁻¹' Iic (t / 3) =
      {x | x 0 = false} ∩ shift ⁻¹' (cantorSetCode ⁻¹' Iic t) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_inter_iff, mem_ofPred_eq]
    rw [cantorSetCode_eq x]
    have h0 := cantorSetCode_nonneg (shift x)
    cases hx : x 0
    · simp only [cond_false, true_and]
      constructor <;> intro h <;> linarith
    · simp only [cond_true, Bool.true_eq_false, false_and, iff_false, not_le]
      linarith
  rw [cantorStaircase_eq_coinMeasure, cantorStaircase_eq_coinMeasure, hset,
    coinMeasure_head_inter_shift false (continuous_cantorSetCode.measurable measurableSet_Iic),
    ENNReal.toReal_mul]
  simp; ring

/-- Second functional equation of the Cantor function. -/
theorem cantorStaircase_add_two_div_three {t : ℝ} (ht : 0 ≤ t) :
    cantorStaircase ((t + 2) / 3) = 1 / 2 + cantorStaircase t / 2 := by
  have hm : MeasurableSet (cantorSetCode ⁻¹' Iic t) :=
    continuous_cantorSetCode.measurable measurableSet_Iic
  have hset : cantorSetCode ⁻¹' Iic ((t + 2) / 3) =
      {x | x 0 = false} ∪ ({x | x 0 = true} ∩ shift ⁻¹' (cantorSetCode ⁻¹' Iic t)) := by
    ext x
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq]
    rw [cantorSetCode_eq x]
    have h1 := cantorSetCode_le_one (shift x)
    cases hx : x 0
    · simp only [cond_false, true_or, iff_true]
      linarith
    · simp only [cond_true, Bool.true_eq_false, false_or, true_and]
      constructor <;> intro h <;> linarith
  have hdisj : Disjoint {x : ℕ → Bool | x 0 = false}
      ({x | x 0 = true} ∩ shift ⁻¹' (cantorSetCode ⁻¹' Iic t)) :=
    disjoint_left.mpr fun x hx hx' ↦ by
      simp only [mem_ofPred_eq] at hx
      simp [hx] at hx'
  rw [cantorStaircase_eq_coinMeasure, cantorStaircase_eq_coinMeasure, hset,
    measure_union hdisj ((measurableSet_head true).inter (measurable_shift hm)),
    coinMeasure_head, coinMeasure_head_inter_shift true hm,
    ENNReal.toReal_add (by simp) (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)),
    ENNReal.toReal_mul]
  simp; ring

theorem cantorStaircase_one_third : cantorStaircase (1 / 3) = 1 / 2 := by
  rw [cantorStaircase_div_three le_rfl, cantorStaircase_one]

theorem cantorStaircase_two_thirds : cantorStaircase (2 / 3) = 1 / 2 := by
  have := cantorStaircase_add_two_div_three (t := 0) le_rfl
  rwa [zero_add, cantorStaircase_zero, zero_div, add_zero] at this

/-- The Cantor function equals `1 / 2` on the middle third. -/
theorem cantorStaircase_eq_half {u : ℝ} (hu : u ∈ Icc (1 / 3 : ℝ) (2 / 3)) :
    cantorStaircase u = 1 / 2 :=
  le_antisymm (cantorStaircase_two_thirds ▸ monotone_cantorStaircase hu.2)
    (cantorStaircase_one_third ▸ monotone_cantorStaircase hu.1)

end ProbabilityTheory
