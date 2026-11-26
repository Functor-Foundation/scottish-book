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

public import Mathlib.MeasureTheory.Constructions.UnitInterval

/-!
# The Lebesgue measure on the unit interval charges open sets

`unitInterval.isOpenPosMeasure_volume`: every nonempty open subset of `unitInterval` has positive
measure. With it, `ContinuousMap.toLp` is injective on `C(unitInterval, E)`.
-/

@[expose] public section

open MeasureTheory

namespace unitInterval

/-- Every nonempty open subset of `[0, 1]` has positive Lebesgue measure. -/
instance isOpenPosMeasure_volume : (volume : Measure unitInterval).IsOpenPosMeasure :=
  ⟨fun U hU hne => by
    rw [volume_apply]
    obtain ⟨x, hx⟩ := hne
    obtain ⟨W, hW, rfl⟩ := isOpen_induced_iff.1 hU
    have hcl : (x : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact x.2
    obtain ⟨y, hyW, hy⟩ := mem_closure_iff.1 hcl W hW hx
    have hsub : W ∩ Set.Ioo 0 1 ⊆ Subtype.val '' (Subtype.val ⁻¹' W : Set unitInterval) := by
      rintro z ⟨hzW, hz⟩
      exact ⟨⟨z, Set.Ioo_subset_Icc_self hz⟩, hzW, rfl⟩
    exact (((hW.inter isOpen_Ioo).measure_pos volume ⟨y, hyW, hy⟩).trans_le
      (measure_mono hsub)).ne'⟩

end unitInterval
