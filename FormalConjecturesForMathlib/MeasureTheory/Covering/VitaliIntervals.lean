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

public import Mathlib.MeasureTheory.Covering.Vitali
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Vitali's covering lemma for families of open intervals

If every interval of a family of open intervals of `ℝ` of bounded length carries a proportion
larger than `ε` of a set `H`, then the union of the family carries a proportion at least `ε / 4`
of `H`: `ε λ(⋃ I) ≤ 4 λ(H ∩ ⋃ I)`. The family may be uncountable; Vitali's lemma with dilation
`4` (`Vitali.exists_disjoint_subfamily_covering_enlargement_ball`) extracts a countable disjoint
subfamily whose dilations cover the union. This is the covering step in O'Malley's lemma on the
open set where `H` has relative measure larger than `ε` (used for Scottish Book Problem 157).

## Main results

* `Real.exists_countable_pairwiseDisjoint_volume_biUnion_Ioo_le`: a family of nonempty open
  intervals of bounded length has a countable disjoint subfamily of total length at least a
  quarter of the measure of the union.
* `Real.ofReal_mul_volume_biUnion_Ioo_le`: `ε λ(⋃ I) ≤ 4 λ(H ∩ ⋃ I)` for a null measurable `H`.

## References

* R. J. O'Malley, *Approximate maxima*, Fund. Math. 94 (1977), 75–81.
* K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange 41
  (2016), 331–346, arXiv:1510.06692, Lemma 5.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace Real

/-- **Vitali's covering lemma for open intervals, measure form.** A family of nonempty open
intervals of `ℝ` of bounded length has a countable disjoint subfamily of total length at least a
quarter of the measure of the union of the family. -/
theorem exists_countable_pairwiseDisjoint_volume_biUnion_Ioo_le {ι : Type*} (s : Set ι)
    {a b : ι → ℝ} {R : ℝ} (hab : ∀ i ∈ s, a i < b i) (hR : ∀ i ∈ s, b i - a i ≤ R) :
    ∃ u ⊆ s, u.Countable ∧ (u.PairwiseDisjoint fun i ↦ Ioo (a i) (b i)) ∧
      volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ 4 * ∑' i : u, volume (Ioo (a i) (b i)) := by
  set B : ι → Set ℝ := fun i ↦ Metric.ball ((a i + b i) / 2) (4 * ((b i - a i) / 2))
  obtain ⟨u, hus, hdisj, hcov⟩ := Vitali.exists_disjoint_subfamily_covering_enlargement_ball s
    (fun i ↦ (a i + b i) / 2) (fun i ↦ (b i - a i) / 2) (R / 2)
    (fun i hi ↦ by linarith [hR i hi]) 4 (by norm_num)
  simp only [← Real.Ioo_eq_ball] at hdisj hcov
  have hcount : u.Countable := hdisj.countable_of_isOpen (fun _ _ ↦ isOpen_Ioo)
    fun i hi ↦ nonempty_Ioo.2 (hab i (hus hi))
  refine ⟨u, hus, hcount, hdisj, ?_⟩
  calc volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤ volume (⋃ i ∈ u, B i) := by
        refine measure_mono (iUnion₂_subset fun i hi ↦ ?_)
        obtain ⟨j, hj, hsub⟩ := hcov i hi
        exact hsub.trans (subset_biUnion_of_mem (u := B) hj)
    _ ≤ ∑' i : u, volume (B i) := measure_biUnion_le _ hcount _
    _ = 4 * ∑' i : u, volume (Ioo (a i) (b i)) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i ↦ ?_
        rw [Real.volume_ball, Real.volume_Ioo, ← ENNReal.ofReal_ofNat 4,
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

/-- **Vitali's covering lemma for open intervals.** If every interval of a family of open
intervals of bounded length carries a proportion larger than `ε` of a null measurable set `H`,
then `ε λ(⋃ I) ≤ 4 λ(H ∩ ⋃ I)`. -/
theorem ofReal_mul_volume_biUnion_Ioo_le {ι : Type*} {s : Set ι} {a b : ι → ℝ} {H : Set ℝ}
    (hH : NullMeasurableSet H) {ε R : ℝ}
    (hs : ∀ i ∈ s, ENNReal.ofReal ε * volume (Ioo (a i) (b i)) < volume (H ∩ Ioo (a i) (b i)))
    (hR : ∀ i ∈ s, b i - a i ≤ R) :
    ENNReal.ofReal ε * volume (⋃ i ∈ s, Ioo (a i) (b i)) ≤
      4 * volume (H ∩ ⋃ i ∈ s, Ioo (a i) (b i)) := by
  have hab : ∀ i ∈ s, a i < b i := fun i hi ↦ by
    by_contra h
    simpa [Ioo_eq_empty h] using hs i hi
  obtain ⟨u, hus, hcount, hdisj, hle⟩ :=
    exists_countable_pairwiseDisjoint_volume_biUnion_Ioo_le s hab hR
  calc ENNReal.ofReal ε * volume (⋃ i ∈ s, Ioo (a i) (b i))
      ≤ 4 * ∑' i : u, ENNReal.ofReal ε * volume (Ioo (a i) (b i)) := by
        rw [ENNReal.tsum_mul_left, mul_left_comm]
        gcongr
    _ ≤ 4 * ∑' i : u, volume (H ∩ Ioo (a i) (b i)) := by
        gcongr with i
        exact (hs i (hus i.2)).le
    _ = 4 * volume (⋃ i ∈ u, H ∩ Ioo (a i) (b i)) := by
        rw [measure_biUnion₀ hcount ?_ fun i _ ↦ hH.inter measurableSet_Ioo.nullMeasurableSet]
        exact fun i hi j hj hij ↦
          ((hdisj hi hj hij).mono inter_subset_right inter_subset_right).aedisjoint
    _ ≤ 4 * volume (H ∩ ⋃ i ∈ s, Ioo (a i) (b i)) := by
        gcongr
        exact iUnion₂_subset fun i hi ↦ inter_subset_inter_right _
          (subset_biUnion_of_mem (u := fun i ↦ Ioo (a i) (b i)) (hus hi))

end Real
