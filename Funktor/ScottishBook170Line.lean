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
import FormalConjectures.ScottishBook.«170»
import FormalConjecturesForMathlib.MeasureTheory.Measure.Straighten

/-!
# Scottish Book Problem 170, the linear case: proof

The atoms of a finite measure `μ` form a countable set `A`; for `ν = μ|Aᶜ` the straightening
homeomorphism `h` satisfies `λ(h(S)) = ν(S) + λ(S)`, so a Lebesgue-measurable `h(E)` pulls back to a
set that differs from `E \ A` by a `ν`-null set.
-/

namespace Funktor.ScottishBook170Line

open MeasureTheory Set


theorem scottish_book_170_line : type_of% ScottishBook170.scottish_book_170.variants.line := by
  intro E h μ _
  set A : Set ℝ := {x | 0 < μ {x}} with hA
  have hAc : A.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ (As := fun x : ℝ ↦ {x})
      (fun _ ↦ measurableSet_singleton _)
      (fun x y hxy ↦ Set.disjoint_singleton.2 hxy) (measure_ne_top _ _)
    simpa [hA] using this
  set ν := μ.restrict Aᶜ with hν
  have : NullSingletonClass ν := ⟨fun x ↦ by
    rw [hν, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ A
    · simp [hx]
    · have : μ {x} = 0 := by simpa [hA] using hx
      exact measure_mono_null Set.inter_subset_left this⟩
  set e := Straighten.straightenHomeo ν
  obtain ⟨B, hBs, hBm, hBae⟩ := (h e).exists_measurable_subset_ae_eq
  set Z := toMeasurable volume ((e '' E) \ B) with hZ
  have hZ0 : volume Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_le_set.1 hBae.symm.le
  have hνZ : ν (e ⁻¹' Z) = 0 := by
    have hm : MeasurableSet (e ⁻¹' Z) := e.continuous.measurable (measurableSet_toMeasurable _ _)
    have := Straighten.volume_image ν hm
    rw [e.image_preimage, hZ0] at this
    exact le_antisymm (by rw [this]; exact le_add_right le_rfl) zero_le
  have hB' : NullMeasurableSet (e ⁻¹' B ∪ (E ∩ A)) μ :=
    ((e.continuous.measurable hBm).nullMeasurableSet).union
      ((hAc.mono Set.inter_subset_right).measurableSet.nullMeasurableSet)
  have hnull : μ (E \ (e ⁻¹' B ∪ (E ∩ A))) = 0 := by
    refine measure_mono_null (t := Aᶜ ∩ e ⁻¹' Z) ?_ ?_
    · intro x ⟨hxE, hx⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_inter_iff, not_or, not_and] at hx
      refine ⟨fun hxA ↦ hx.2 hxE hxA, ?_⟩
      exact subset_toMeasurable _ _ ⟨⟨x, hxE, rfl⟩, hx.1⟩
    · have := hνZ
      rw [hν, Measure.restrict_apply (e.continuous.measurable (measurableSet_toMeasurable _ _))]
        at this
      rwa [Set.inter_comm] at this
  have hE : E = (e ⁻¹' B ∪ (E ∩ A)) ∪ (E \ (e ⁻¹' B ∪ (E ∩ A))) := by
    refine (Set.union_sdiff_cancel ?_).symm
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hyx⟩ := hBs hx
      rw [← e.injective hyx]
      exact hy
    · exact hx.1
  rw [hE]
  exact hB'.union (NullMeasurableSet.of_null hnull)

end Funktor.ScottishBook170Line
