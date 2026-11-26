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
import FormalConjectures.ScottishBook.«192»

/-!
# Scottish Book entry 192: the product theorems of 1941

Proofs of `ScottishBook192.scottish_book_192.variants.knaster_prod` (Szpilrajn) and
`ScottishBook192.scottish_book_192.variants.suslin_prod_knaster` (Lyantse, Vishik). Every
nonempty open set in `X × Y` contains a nonempty open rectangle `U × V`. For (K) × (K): apply (K)
to the `U`'s and then to the `V`'s. For (S) × (K): apply (K) to the `V`'s; for pairwise disjoint
sets with intersecting `V`'s the `U`'s are pairwise disjoint, which (S) forbids for uncountably
many.
-/

open ScottishBook192

namespace Funktor.ScottishBook192

variable {X : Type*} [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]

/-- Property (K) for indexed families of nonempty open sets. -/
lemma propK_indexed (hK : PropK X) {ι : Type*} (s : Set ι) (hs : ¬ s.Countable) (V : ι → Set X)
    (hV : ∀ i ∈ s, IsOpen (V i) ∧ (V i).Nonempty) :
    ∃ t ⊆ s, ¬ t.Countable ∧ ∀ i ∈ t, ∀ j ∈ t, (V i ∩ V j).Nonempty := by
  by_cases hF : (V '' s).Countable
  · -- some fibre is uncountable
    have hcover : s ⊆ ⋃ U ∈ V '' s, {i | i ∈ s ∧ V i = U} := by
      intro i hi
      exact Set.mem_biUnion (Set.mem_image_of_mem V hi) ⟨hi, rfl⟩
    by_contra hcon
    push Not at hcon
    apply hs
    refine (hF.biUnion fun U hU ↦ ?_).mono hcover
    by_contra hU'
    obtain ⟨i, hi, rfl⟩ := hU
    have := hcon {j | j ∈ s ∧ V j = V i} (fun j hj ↦ hj.1) hU'
    obtain ⟨j, hj, k, hk, hjk⟩ := this
    have hne : (V j ∩ V k).Nonempty := by rw [hj.2, hk.2, Set.inter_self]; exact (hV i hi).2
    exact hne.ne_empty hjk
  · obtain ⟨G, hGF, hGc, hG⟩ := hK (V '' s) (by rintro _ ⟨i, hi, rfl⟩; exact (hV i hi).1) hF
    refine ⟨{i | i ∈ s ∧ V i ∈ G}, fun i hi ↦ hi.1, fun ht ↦ hGc ?_,
      fun i hi j hj ↦ hG _ hi.2 _ hj.2⟩
    refine (ht.image V).mono fun U hU ↦ ?_
    obtain ⟨i, hi, rfl⟩ := hGF hU
    exact ⟨i, ⟨hi, hU⟩, rfl⟩

/-- Every nonempty open set in a product contains a nonempty open rectangle. -/
lemma exists_rect {W : Set (X × Y)} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ U : Set X, ∃ V : Set Y, (IsOpen U ∧ U.Nonempty) ∧ (IsOpen V ∧ V.Nonempty) ∧ U ×ˢ V ⊆ W := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨U, V, hU, hV, hpU, hpV, hUV⟩ := isOpen_prod_iff.1 hW p.1 p.2 hp
  exact ⟨U, V, ⟨hU, p.1, hpU⟩, ⟨hV, p.2, hpV⟩, hUV⟩

/-- Removing the empty set from an uncountable family of sets leaves it uncountable. -/
lemma not_countable_diff_singleton_empty {α : Type*} {F : Set (Set α)} (hF : ¬ F.Countable) :
    ¬ (F \ {∅}).Countable := fun h ↦ hF ((h.union (Set.countable_singleton ∅)).mono
  fun W hW ↦ by by_cases h : W = ∅ <;> simp_all)

/-- Entry 192, remark (5): (K) is preserved by products of two spaces (Szpilrajn, 1941). -/
theorem scottish_book_192.variants.knaster_prod (X : Type*) [TopologicalSpace X] (Y : Type*)
    [TopologicalSpace Y] : PropK X → PropK Y → PropK (X × Y) := by
  intro hX hY F hFo hF
  have hF' := not_countable_diff_singleton_empty hF
  have hrect : ∀ W ∈ F \ {∅}, ∃ U : Set X, ∃ V : Set Y, (IsOpen U ∧ U.Nonempty) ∧
      (IsOpen V ∧ V.Nonempty) ∧ U ×ˢ V ⊆ W := fun W hW ↦
    exists_rect (hFo W hW.1) (Set.nonempty_iff_ne_empty.2 hW.2)
  choose! U V hU hV hUV using hrect
  obtain ⟨t₁, ht₁, ht₁c, hUt⟩ := propK_indexed hX _ hF' U hU
  obtain ⟨t₂, ht₂, ht₂c, hVt⟩ := propK_indexed hY t₁ ht₁c V fun W hW ↦ hV W (ht₁ hW)
  refine ⟨t₂, fun W hW ↦ (ht₁ (ht₂ hW)).1, ht₂c, fun W₁ h₁ W₂ h₂ ↦ ?_⟩
  obtain ⟨x, hx⟩ := hUt W₁ (ht₂ h₁) W₂ (ht₂ h₂)
  obtain ⟨y, hy⟩ := hVt W₁ h₁ W₂ h₂
  exact ⟨(x, y), hUV W₁ (ht₁ (ht₂ h₁)) ⟨hx.1, hy.1⟩, hUV W₂ (ht₁ (ht₂ h₂)) ⟨hx.2, hy.2⟩⟩

/-- Entry 192, remark (5): (S) × (K) has (S) (Lance and Vishik, 1941). -/
theorem scottish_book_192.variants.suslin_prod_knaster (X : Type*) [TopologicalSpace X] (Y : Type*)
    [TopologicalSpace Y] : PropS X → PropK Y → PropS (X × Y) := by
  intro hX hY F hFo hFd
  by_contra hF
  have hF' := not_countable_diff_singleton_empty hF
  have hrect : ∀ W ∈ F \ {∅}, ∃ U : Set X, ∃ V : Set Y, (IsOpen U ∧ U.Nonempty) ∧
      (IsOpen V ∧ V.Nonempty) ∧ U ×ˢ V ⊆ W := fun W hW ↦
    exists_rect (hFo W hW.1) (Set.nonempty_iff_ne_empty.2 hW.2)
  choose! U V hU hV hUV using hrect
  obtain ⟨t, ht, htc, hVt⟩ := propK_indexed hY _ hF' V hV
  -- the `U W` for `W ∈ t` are pairwise disjoint
  have hdisj : ∀ W₁ ∈ t, ∀ W₂ ∈ t, W₁ ≠ W₂ → Disjoint (U W₁) (U W₂) := by
    intro W₁ h₁ W₂ h₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    obtain ⟨y, hy⟩ := hVt W₁ h₁ W₂ h₂
    have hW : Disjoint W₁ W₂ := hFd (ht h₁).1 (ht h₂).1 hne
    exact Set.disjoint_left.1 hW
      (hUV W₁ (ht h₁) (show ((x, y) : X × Y) ∈ U W₁ ×ˢ V W₁ from ⟨hx₁, hy.1⟩))
      (hUV W₂ (ht h₂) (show ((x, y) : X × Y) ∈ U W₂ ×ˢ V W₂ from ⟨hx₂, hy.2⟩))
  have hinj : Set.InjOn U t := by
    intro W₁ h₁ W₂ h₂ he
    by_contra hne
    have := hdisj W₁ h₁ W₂ h₂ hne
    rw [he, disjoint_self] at this
    exact Set.not_nonempty_empty (this ▸ (hU W₂ (ht h₂)).2)
  apply htc
  have hc : (U '' t).Countable := hX _ (by rintro _ ⟨W, hW, rfl⟩; exact (hU W (ht hW)).1)
    (by
      rintro _ ⟨W₁, h₁, rfl⟩ _ ⟨W₂, h₂, rfl⟩ hne
      exact hdisj W₁ h₁ W₂ h₂ fun h ↦ hne (h ▸ rfl))
  exact Set.countable_of_injective_of_countable_image hinj hc

end Funktor.ScottishBook192
