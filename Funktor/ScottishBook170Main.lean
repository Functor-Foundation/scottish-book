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
import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Euclid

/-!
# Scottish Book Problem 170: proof of the main statement

The atoms of a finite measure `μ` on the plane form a countable set `A`. With `ν = μ|Aᶜ` and a
finite measure `γ` without atoms, positive on open sets, our Oxtoby–Ulam type theorem (`OxtobyUlam`
in the library) gives a homeomorphism `h` of the plane with `h_*(ν + γ)` and Lebesgue measure
mutually absolutely continuous. A Lebesgue-measurable `h(E)` then pulls back to a set that differs
from `E \ A` by a `ν`-null set, and `E ∩ A` is countable.
-/

namespace Funktor.ScottishBook170Main

open MeasureTheory Set OxtobyUlam

theorem scottish_book_170 : type_of% ScottishBook170.scottish_book_170 := by
  intro E h μ _
  set A : Set (ℝ × ℝ) := {x | 0 < μ {x}} with hA
  have hAc : A.Countable := by
    have := Measure.countable_meas_pos_of_disjoint_of_meas_iUnion_ne_top μ
      (As := fun x : ℝ × ℝ ↦ {x}) (fun _ ↦ measurableSet_singleton _)
      (fun x y hxy ↦ Set.disjoint_singleton.2 hxy) (measure_ne_top _ _)
    simpa [hA] using this
  set ν := μ.restrict Aᶜ with hν
  have : NullSingletonClass ν := ⟨fun x ↦ by
    rw [hν, Measure.restrict_apply (measurableSet_singleton x)]
    by_cases hx : x ∈ A
    · simp [hx]
    · have : μ {x} = 0 := by simpa [hA] using hx
      exact measure_mono_null Set.inter_subset_left this⟩
  set e : (ℝ × ℝ) ≃ₜ (Fin 2 → ℝ) := (Homeomorph.finTwoArrow (X := ℝ)).symm with he
  have hevol : MeasurePreserving e volume volume := (volume_preserving_finTwoArrow ℝ).symm
  obtain ⟨γ, hγfin, hγnull, hγpos⟩ := exists_finite_pos_measure e
  set ρ := ν + γ with hρ
  have : NullSingletonClass ρ := ⟨fun x ↦ by
    rw [hρ, Measure.add_apply, measure_singleton, measure_singleton, add_zero]⟩
  obtain ⟨H, hH1, -⟩ := exists_homeomorph_equiv_volume_of_homeomorph e hevol ρ fun U hU hne ↦ by
    rw [hρ, Measure.add_apply]
    exact lt_of_lt_of_le (hγpos U hU hne) le_add_self
  have hmapH : ∀ S, ρ.map H S = ρ (H ⁻¹' S) := fun S ↦ by
    have := MeasurableEquiv.map_apply (μ := ρ) H.toMeasurableEquiv S
    simpa using this
  obtain ⟨B, hBs, hBm, hBae⟩ := (h H).exists_measurable_subset_ae_eq
  set Z := toMeasurable volume ((H '' E) \ B) with hZ
  have hZ0 : volume Z = 0 := by
    rw [hZ, measure_toMeasurable]
    exact ae_le_set.1 hBae.symm.le
  have hνZ : ν (H ⁻¹' Z) = 0 := by
    have h1 : ρ (H ⁻¹' Z) = 0 := by rw [← hmapH]; exact hH1 hZ0
    rw [hρ, Measure.add_apply] at h1
    exact (add_eq_zero.1 h1).1
  have hB' : NullMeasurableSet (H ⁻¹' B ∪ (E ∩ A)) μ :=
    ((H.continuous.measurable hBm).nullMeasurableSet).union
      ((hAc.mono Set.inter_subset_right).measurableSet.nullMeasurableSet)
  have hnull : μ (E \ (H ⁻¹' B ∪ (E ∩ A))) = 0 := by
    refine measure_mono_null (t := Aᶜ ∩ H ⁻¹' Z) ?_ ?_
    · intro x ⟨hxE, hx⟩
      simp only [Set.mem_union, Set.mem_preimage, Set.mem_inter_iff, not_or, not_and] at hx
      refine ⟨fun hxA ↦ hx.2 hxE hxA, ?_⟩
      exact subset_toMeasurable _ _ ⟨⟨x, hxE, rfl⟩, hx.1⟩
    · have := hνZ
      rw [hν, Measure.restrict_apply (H.continuous.measurable (measurableSet_toMeasurable _ _))]
        at this
      rwa [Set.inter_comm] at this
  have hE : E = (H ⁻¹' B ∪ (E ∩ A)) ∪ (E \ (H ⁻¹' B ∪ (E ∩ A))) := by
    refine (Set.union_sdiff_cancel ?_).symm
    intro x hx
    rcases hx with hx | hx
    · obtain ⟨y, hy, hyx⟩ := hBs hx
      rw [← H.injective hyx]
      exact hy
    · exact hx.1
  rw [hE]
  exact hB'.union (NullMeasurableSet.of_null hnull)

end Funktor.ScottishBook170Main
