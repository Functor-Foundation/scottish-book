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
import FormalConjectures.ScottishBook.«9»

/-!
# Scottish Book Problem 9: Ulam's theorem

Proof of `ScottishBook9.scottish_book_9`. Take `S ∈ E`. If no element were common to all sets, each
`x ∈ S` would be missed by some `t x ∈ E`; then `S` together with the sets `t x` (at most `n + 1`
sets, as `|S| ≤ n`) would have no common element. For `E = ∅` the empty subfamily gives an element.
-/

open ScottishBook9

namespace Funktor.ScottishBook9

/-- Scottish Book Problem 9 (theorem of Ulam). -/
theorem scottish_book_9 {α : Type*} (n : ℕ) (E : Set (Finset α))
    (hcard : ∀ s ∈ E, s.card ≤ n)
    (hint : ∀ F : Finset (Finset α), ↑F ⊆ E → F.card ≤ n + 1 → ∃ x, ∀ s ∈ F, x ∈ s) :
    ∃ x, ∀ s ∈ E, x ∈ s := by
  classical
  rcases E.eq_empty_or_nonempty with rfl | ⟨S, hS⟩
  · obtain ⟨x, -⟩ := hint ∅ (by simp) (by simp)
    exact ⟨x, by simp⟩
  by_contra hne
  push Not at hne
  choose t ht using hne
  have hsub : (↑(insert S (S.image t)) : Set (Finset α)) ⊆ E := by
    intro s hs
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe] at hs
    rcases hs with rfl | ⟨y, -, rfl⟩
    · exact hS
    · exact (ht y).1
  have hle : (insert S (S.image t)).card ≤ n + 1 := by
    have h1 := Finset.card_insert_le S (S.image t)
    have h2 := Finset.card_image_le (s := S) (f := t)
    have h3 := hcard S hS
    omega
  obtain ⟨x, hx⟩ := hint _ hsub hle
  have hxS : x ∈ S := hx S (Finset.mem_insert_self _ _)
  exact (ht x).2 (hx (t x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hxS)))

/-- Mycielski's strengthening (Mauldin 2015, p. 61): the same argument with a set `S ∈ E` of fewer
than `m` elements, now a finite set of arbitrary sets. -/
theorem scottish_book_9_variants_mycielski {α : Type*} (m : ℕ) (E : Set (Set α))
    (hsmall : ∃ S ∈ E, S.encard < m)
    (hint : ∀ F : Finset (Set α), ↑F ⊆ E → F.card ≤ m → ∃ x, ∀ s ∈ F, x ∈ s) :
    ∃ x, ∀ s ∈ E, x ∈ s := by
  classical
  obtain ⟨S, hS, hlt⟩ := hsmall
  have hfin : S.Finite := Set.finite_of_encard_le_coe hlt.le
  by_contra hne
  push Not at hne
  choose t ht using hne
  set T := hfin.toFinset
  have hsub : (↑(insert S (T.image t)) : Set (Set α)) ⊆ E := by
    intro s hs
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.coe_image, Set.mem_image,
      Finset.mem_coe] at hs
    rcases hs with rfl | ⟨y, -, rfl⟩
    · exact hS
    · exact (ht y).1
  have hT : T.card < m := by
    rwa [hfin.encard_eq_coe_toFinset_card, Nat.cast_lt] at hlt
  have hle : (insert S (T.image t)).card ≤ m := by
    have h1 := Finset.card_insert_le S (T.image t)
    have h2 := Finset.card_image_le (s := T) (f := t)
    omega
  obtain ⟨x, hx⟩ := hint _ hsub hle
  have hxS : x ∈ S := hx S (Finset.mem_insert_self _ _)
  have hxT : x ∈ T := hfin.mem_toFinset.mpr hxS
  exact (ht x).2 (hx (t x) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hxT)))

end Funktor.ScottishBook9
