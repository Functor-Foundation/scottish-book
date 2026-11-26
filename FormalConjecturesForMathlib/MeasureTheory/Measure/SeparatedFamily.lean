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

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# Separated families of sets are countable in a separable measure

`MeasureTheory.countable_of_separated`: if every set of a family is approximated (in measure of the
symmetric difference) by members of a fixed countable family, and the sets of the family are
pairwise at distance at least `ε > 0`, then the family is countable. Used for Problem 191 of the
Scottish Book.
-/

@[expose] public section

open MeasureTheory

/-- A family of pairwise `ε`-separated sets (in measure of the symmetric difference), each of which
can be approximated by members of a fixed countable family, has a countable index type. -/
theorem MeasureTheory.countable_of_separated {ι W : Type*} [MeasurableSpace W] (ν : Measure W)
    (D : ι → Set W) {𝒜 : Set (Set W)} (h𝒜 : 𝒜.Countable)
    (happrox : ∀ i, ∀ δ : ℝ, 0 < δ → ∃ t ∈ 𝒜, ν (symmDiff (D i) t) < ENNReal.ofReal δ)
    {ε : ℝ} (hε : 0 < ε) (hsep : ∀ i j, i ≠ j → ENNReal.ofReal ε ≤ ν (symmDiff (D i) (D j))) :
    Countable ι := by
  choose g hg𝒜 hg using fun i ↦ happrox i (ε / 2) (by linarith)
  have : Countable 𝒜 := h𝒜.to_subtype
  refine Function.Injective.countable (f := fun i ↦ (⟨g i, hg𝒜 i⟩ : 𝒜)) fun i j h ↦ ?_
  by_contra hne
  have hgij : g i = g j := congrArg Subtype.val h
  have h2 : ν (symmDiff (D i) (D j)) ≤ ν (symmDiff (D i) (g i)) + ν (symmDiff (D j) (g j)) := by
    calc ν (symmDiff (D i) (D j)) ≤ ν (symmDiff (D i) (g i) ∪ symmDiff (g i) (D j)) :=
          measure_mono (symmDiff_triangle _ _ _)
      _ ≤ ν (symmDiff (D i) (g i)) + ν (symmDiff (g i) (D j)) := measure_union_le _ _
      _ = ν (symmDiff (D i) (g i)) + ν (symmDiff (D j) (g j)) := by
          rw [hgij, symmDiff_comm (g j)]
  have h3 := ENNReal.add_lt_add (hg i) (hg j)
  rw [← ENNReal.ofReal_add (by linarith) (by linarith), add_halves] at h3
  exact absurd ((hsep i j hne).trans h2) (not_le.2 h3)
