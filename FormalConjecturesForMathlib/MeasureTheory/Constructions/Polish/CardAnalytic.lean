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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# The number of analytic sets

`MeasureTheory.mk_analyticSet_le`: a Hausdorff space with at most continuum many points has at most
continuum many analytic subsets. Used for Problem 168 of the Scottish Book.

* `Dense.mk_continuous_le`: continuous maps into a Hausdorff space are determined by their values
  on a dense set.
* `MeasureTheory.mk_analyticSet_le_mk_option_continuous`: analytic sets are counted by continuous
  maps on `ℕ → ℕ`, plus the empty set.
* `Cardinal.mk_arrow_le_continuum`: at most `𝔠` maps from a countable type into a type of size at
  most `𝔠`.
-/

@[expose] public section

open MeasureTheory Cardinal

/- ### Counting continuous maps and analytic sets -/

/-- A continuous map into a Hausdorff space is determined by its values on a dense set `D`, so
there are at most `#(D → α)` continuous maps `X → α`. -/
theorem Dense.mk_continuous_le {X α : Type*} [TopologicalSpace X] [TopologicalSpace α]
    [T2Space α] {D : Set X} (hD : Dense D) : #{f : X → α // Continuous f} ≤ #(D → α) :=
  mk_le_of_injective (f := fun f d ↦ f.1 d) fun f g h ↦
    Subtype.ext (Continuous.ext_on hD f.2 g.2 fun d hd ↦ congrFun h ⟨d, hd⟩)

/-- Every analytic set is empty or the range of a continuous map on `ℕ → ℕ`, so there are at most
as many analytic sets as elements of `Option {f : (ℕ → ℕ) → α // Continuous f}`. -/
theorem MeasureTheory.mk_analyticSet_le_mk_option_continuous {α : Type*} [TopologicalSpace α] :
    #{s : Set α // AnalyticSet s} ≤ #(Option {f : (ℕ → ℕ) → α // Continuous f}) := by
  refine mk_le_of_surjective (f := fun o ↦ o.elim ⟨∅, analyticSet_empty⟩
    fun f ↦ ⟨Set.range f.1, analyticSet_range_of_polishSpace f.2⟩) ?_
  rintro ⟨s, hs⟩
  rw [AnalyticSet_def] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some ⟨f, hf⟩, rfl⟩

/-- There are at most continuum many maps from a countable type to a type with at most continuum
many elements. -/
theorem Cardinal.mk_arrow_le_continuum {D α : Type} [Countable D] (hα : #α ≤ 𝔠) :
    #(D → α) ≤ 𝔠 := by
  rw [← power_def]
  calc #α ^ #D ≤ 𝔠 ^ ℵ₀ :=
        (power_le_power_right hα).trans (power_le_power_left continuum_ne_zero mk_le_aleph0)
    _ = 𝔠 := continuum_power_aleph0

/- ### The number of analytic sets -/

/-- A Hausdorff space with at most continuum many points has at most continuum many analytic
subsets: a nonempty analytic set is the range of a continuous function on `ℕ^ℕ`, which is
determined by its values on a countable dense set. (Stated for `α : Type`, since `𝔠` lives in
`Type`.) -/
theorem MeasureTheory.mk_analyticSet_le {α : Type} [TopologicalSpace α] [T2Space α]
    (hα : #α ≤ 𝔠) : #{s : Set α // AnalyticSet s} ≤ 𝔠 := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (ℕ → ℕ)
  have : Countable D := hDc.to_subtype
  calc #{s : Set α // AnalyticSet s}
      ≤ #(Option {f : (ℕ → ℕ) → α // Continuous f}) := mk_analyticSet_le_mk_option_continuous
    _ = #{f : (ℕ → ℕ) → α // Continuous f} + 1 := mk_option
    _ ≤ 𝔠 + 1 := by gcongr; exact hDd.mk_continuous_le.trans (mk_arrow_le_continuum hα)
    _ = 𝔠 := add_one_of_aleph0_le aleph0_le_continuum
