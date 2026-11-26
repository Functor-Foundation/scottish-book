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

/-!
# An analytic set which is not Borel

We construct universal sets and use Cantor's diagonal argument to produce an analytic subset of the
Baire space `ℕ → ℕ` which is not Borel, then transfer it to every uncountable Polish space.

## Main definitions

* `MeasureTheory.universalOpen b`: for a sequence of sets `b n`, the set of pairs `(y, x)` with
  `x ∈ b n` for some `n` such that `y n ≠ 0`. When `b` enumerates a basis of open sets, every open
  set is a section of it.

## Main statements

* `MeasureTheory.exists_universal_open`: in a second-countable space there is an open subset of
  `(ℕ → ℕ) × X` whose sections are exactly the open subsets of `X`.
* `MeasureTheory.exists_universal_analyticSet`: there is an analytic subset of
  `(ℕ → ℕ) × (ℕ → ℕ)` whose sections are exactly the analytic subsets of `ℕ → ℕ`.
* `MeasureTheory.exists_analyticSet_not_measurableSet`: there is an analytic subset of `ℕ → ℕ`
  which is not Borel.
* `MeasureTheory.exists_analyticSet_not_measurableSet_of_not_countable`: the same in every
  uncountable Polish space.

## References

* A. S. Kechris, *Classical descriptive set theory*, Springer (1995), 14.2 and 22.3.
-/

@[expose] public section

open Set TopologicalSpace

namespace MeasureTheory

variable {X : Type*} [TopologicalSpace X]

/-- The universal set attached to a sequence of sets `b n`: the pairs `(y, x)` such that `x ∈ b n`
for some `n` with `y n ≠ 0`. Its section at `y` is the union of the sets `b n` with `y n ≠ 0`. -/
def universalOpen (b : ℕ → Set X) : Set ((ℕ → ℕ) × X) :=
  {p | ∃ n, p.1 n ≠ 0 ∧ p.2 ∈ b n}

theorem isOpen_universalOpen {b : ℕ → Set X} (hb : ∀ n, IsOpen (b n)) :
    IsOpen (universalOpen b) := by
  have : universalOpen b = ⋃ n, ({y : ℕ → ℕ | y n ≠ 0} ×ˢ b n) := by
    ext p; simp [universalOpen]
  rw [this]
  refine isOpen_iUnion fun n ↦ IsOpen.prod ?_ (hb n)
  change IsOpen ((fun y : ℕ → ℕ ↦ y n) ⁻¹' ({0}ᶜ : Set ℕ))
  exact (continuous_apply n).isOpen_preimage _ (isOpen_discrete _)

/-- In a second-countable space there is an open subset of `(ℕ → ℕ) × X` whose sections are exactly
the open subsets of `X`. -/
theorem exists_universal_open [SecondCountableTopology X] :
    ∃ b : ℕ → Set X, (∀ n, IsOpen (b n)) ∧
      ∀ V : Set X, IsOpen V → ∃ y : ℕ → ℕ, V = {x | (y, x) ∈ universalOpen b} := by
  classical
  obtain ⟨B, hBc, -, hB⟩ := exists_countable_basis X
  obtain ⟨b, hb⟩ := (hBc.insert ∅).exists_eq_range (insert_nonempty _ _)
  have hbB : ∀ n, b n ∈ insert ∅ B := fun n ↦ hb ▸ mem_range_self n
  refine ⟨b, fun n ↦ ?_, fun V hV ↦ ⟨fun n ↦ if b n ⊆ V then 1 else 0, ?_⟩⟩
  · rcases hbB n with h | h
    · rw [h]; exact isOpen_empty
    · exact hB.isOpen h
  · ext x
    simp only [universalOpen, mem_ofPred_eq, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn, hx⟩ ↦ hn hx⟩
    obtain ⟨s, hsB, hxs, hsV⟩ := hB.exists_subset_of_mem_open hx hV
    have : s ∈ range b := hb ▸ mem_insert_of_mem _ hsB
    obtain ⟨n, rfl⟩ := this
    exact ⟨n, hsV, hxs⟩

/-- In a second-countable space there is a closed subset of `(ℕ → ℕ) × X` whose sections are
exactly the closed subsets of `X`. -/
theorem exists_universal_closed [SecondCountableTopology X] :
    ∃ F : Set ((ℕ → ℕ) × X), IsClosed F ∧
      ∀ C : Set X, IsClosed C → ∃ y : ℕ → ℕ, C = {x | (y, x) ∈ F} := by
  obtain ⟨b, hb, hV⟩ := exists_universal_open (X := X)
  refine ⟨(universalOpen b)ᶜ, (isOpen_universalOpen hb).isClosed_compl, fun C hC ↦ ?_⟩
  obtain ⟨y, hy⟩ := hV Cᶜ hC.isOpen_compl
  refine ⟨y, ?_⟩
  ext x
  have := congrArg (x ∈ ·) hy
  simp only [mem_compl_iff, mem_ofPred_eq, eq_iff_iff] at this ⊢
  tauto

/-- There is an analytic subset of `(ℕ → ℕ) × (ℕ → ℕ)` whose sections are exactly the analytic
subsets of `ℕ → ℕ`. -/
theorem exists_universal_analyticSet :
    ∃ A : Set ((ℕ → ℕ) × (ℕ → ℕ)), AnalyticSet A ∧
      ∀ s : Set (ℕ → ℕ), AnalyticSet s → ∃ y : ℕ → ℕ, s = {x | (y, x) ∈ A} := by
  obtain ⟨F, hF, hC⟩ := exists_universal_closed (X := (ℕ → ℕ) × (ℕ → ℕ))
  refine ⟨(fun q : (ℕ → ℕ) × ((ℕ → ℕ) × (ℕ → ℕ)) ↦ (q.1, q.2.1)) '' F,
    hF.analyticSet.image_of_continuous (by fun_prop), fun s hs ↦ ?_⟩
  -- `s` is the projection of a closed subset `C` of `(ℕ → ℕ) × (ℕ → ℕ)`.
  obtain ⟨C, hCc, hCs⟩ : ∃ C : Set ((ℕ → ℕ) × (ℕ → ℕ)), IsClosed C ∧
      s = {x | ∃ z, (x, z) ∈ C} := by
    rw [AnalyticSet_def] at hs
    rcases hs with rfl | ⟨f, hf, rfl⟩
    · exact ⟨∅, isClosed_empty, by simp⟩
    · refine ⟨{p | f p.2 = p.1}, isClosed_eq (by fun_prop) (by fun_prop), ?_⟩
      ext x; simp
  obtain ⟨y, hy⟩ := hC C hCc
  refine ⟨y, ?_⟩
  ext x
  rw [hCs, hy]
  simp

/-- **An analytic set which is not Borel**: there is an analytic subset of the Baire space `ℕ → ℕ`
which is not Borel. It is the diagonal `{x | (x, x) ∈ A}` of a universal analytic set `A`. -/
theorem exists_analyticSet_not_measurableSet :
    ∃ s : Set (ℕ → ℕ), AnalyticSet s ∧ ¬ MeasurableSet s := by
  obtain ⟨A, hA, hAu⟩ := exists_universal_analyticSet
  refine ⟨(fun x : ℕ → ℕ ↦ (x, x)) ⁻¹' A, hA.preimage (by fun_prop), fun hD ↦ ?_⟩
  obtain ⟨y, hy⟩ := hAu _ hD.compl.analyticSet
  have := congrArg (y ∈ ·) hy
  simp only [mem_compl_iff, mem_preimage, mem_ofPred_eq, eq_iff_iff] at this
  tauto

/-- The Baire space `ℕ → ℕ` is uncountable (by Cantor's theorem for `Set ℕ`). -/
theorem not_countable_nat_nat : ¬ Countable (ℕ → ℕ) := by
  intro h
  obtain ⟨g, hg⟩ := h.exists_injective_nat
  classical
  refine Function.cantor_injective (fun s : Set ℕ ↦ g fun n ↦ if n ∈ s then 1 else 0) ?_
  intro s t hst
  have := congrFun (hg hst)
  ext n
  have hn := this n
  by_cases hs : n ∈ s <;> by_cases ht : n ∈ t <;> simp_all

/-- In every uncountable Polish space there is an analytic set which is not Borel. -/
theorem exists_analyticSet_not_measurableSet_of_not_countable {Y : Type*} [TopologicalSpace Y]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] (hY : ¬ Countable Y) :
    ∃ s : Set Y, AnalyticSet s ∧ ¬ MeasurableSet s := by
  obtain ⟨D, hD, hDm⟩ := exists_analyticSet_not_measurableSet
  have hN : ¬ Countable (ℕ → ℕ) := not_countable_nat_nat
  let e : (ℕ → ℕ) ≃ᵐ Y := PolishSpace.measurableEquivOfNotCountable hN hY
  refine ⟨e '' D, ?_, fun h ↦ hDm ?_⟩
  · rw [AnalyticSet_def] at hD
    rcases hD with rfl | ⟨f, hf, rfl⟩
    · exact absurd MeasurableSet.empty hDm
    · rw [← image_univ, image_image]
      exact MeasurableSet.univ.analyticSet_image (e.measurable.comp hf.measurable)
  · simpa [e.preimage_image] using e.measurable h

end MeasureTheory
