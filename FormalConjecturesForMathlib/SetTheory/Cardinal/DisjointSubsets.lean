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

public import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Pairwise disjoint subsets of full cardinality

Countably many subsets of an infinite type `α`, each with `#α` points, contain pairwise disjoint
subsets with `#α` points each. The proof is a greedy choice along a well-order of `ℕ × α` of
minimal order type: every initial segment has fewer than `#α` elements, so each step can avoid all
earlier choices.

## Main statements

* `Cardinal.exists_injective_forall_mem_of_ord_eq`: the greedy choice.
* `Cardinal.exists_pairwise_disjoint_subsets`.
-/

@[expose] public section

universe u

namespace Cardinal

open Set
open scoped Ordinal

/-- Greedy choice along a well-order of minimal order type: if every `U i` has at least `#S`
points, there is an injective `f : S → α` with `f s ∈ U (p s)` for all `s`. -/
theorem exists_injective_forall_mem_of_ord_eq {S α : Type u} {ι : Type*} [LinearOrder S]
    [WellFoundedLT S] (hS : (#S).ord = typeLT S) (p : S → ι) (U : ι → Set α)
    (hU : ∀ i, #S ≤ #(U i)) : ∃ f : S → α, Function.Injective f ∧ ∀ s, f s ∈ U (p s) := by
  have key : ∀ (i : S) (h : ∀ j : S, j < i → α), ∃ a ∈ U (p i), ∀ j (hj : j < i), h j hj ≠ a := by
    intro i h
    by_contra hc
    push Not at hc
    have hsub : U (p i) ⊆ range (fun j : Iio i ↦ h j.1 j.2) := by
      intro a ha
      obtain ⟨j, hj, rfl⟩ := hc a ha
      exact ⟨⟨j, hj⟩, rfl⟩
    have := (mk_le_mk_of_subset hsub).trans mk_range_le
    exact absurd ((hU (p i)).trans this) (not_le.2 (mk_Iio_lt i hS))
  obtain ⟨f, hf⟩ : ∃ f : S → α, ∀ i, f i = Classical.choose (key i fun j _ ↦ f j) :=
    ⟨_, fun i ↦ WellFounded.fix_eq wellFounded_lt (fun i h ↦ Classical.choose (key i h)) i⟩
  have hspec : ∀ i, f i ∈ U (p i) ∧ ∀ j < i, f j ≠ f i := by
    intro i
    have := Classical.choose_spec (key i fun j _ ↦ f j)
    rw [← hf i] at this
    exact ⟨this.1, fun j hj ↦ this.2 j hj⟩
  refine ⟨f, fun i j hij ↦ ?_, fun s ↦ (hspec s).1⟩
  rcases lt_trichotomy i j with h | h | h
  · exact absurd hij ((hspec j).2 i h)
  · exact h
  · exact absurd hij.symm ((hspec i).2 j h)

/-- Countably many sets with `#α` points each, `α` infinite, contain pairwise disjoint subsets
with `#α` points each. -/
theorem exists_pairwise_disjoint_subsets {α : Type u} (U : ℕ → Set α) (hα : ℵ₀ ≤ #α)
    (hU : ∀ n, #(U n) = #α) :
    ∃ C : ℕ → Set α, (∀ n, C n ⊆ U n) ∧ Pairwise (Function.onFun Disjoint C) ∧
      ∀ n, #(C n) = #α := by
  obtain ⟨lo, wf, hS⟩ := exists_ord_eq_type_lt (ULift.{u} ℕ × α)
  have hcard : #(ULift.{u} ℕ × α) = #α := by
    simp only [mk_prod, lift_id, mk_uLift, mk_nat, lift_aleph0]
    exact aleph0_mul_eq hα
  obtain ⟨f, hinj, hmem⟩ := exists_injective_forall_mem_of_ord_eq hS (fun s ↦ s.1.down) U
    fun n ↦ (hcard.trans (hU n).symm).le
  refine ⟨fun n ↦ f '' {s | s.1.down = n}, ?_, ?_, fun n ↦ ?_⟩
  · rintro n _ ⟨s, rfl, rfl⟩
    exact hmem s
  · intro n m hnm
    rw [Function.onFun, Set.disjoint_left]
    rintro _ ⟨s, rfl, rfl⟩ ⟨t, ht, hts⟩
    exact hnm (by rw [hinj hts] at ht; exact ht)
  · refine le_antisymm (mk_set_le _) (mk_le_of_injective (f := fun a ↦
      (⟨f (ULift.up n, a), (ULift.up n, a), rfl, rfl⟩ : f '' {s | s.1.down = n}))
        fun a b hab ↦ ?_)
    have := hinj (congrArg Subtype.val hab)
    exact (Prod.mk.inj this).2

end Cardinal
