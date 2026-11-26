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
import FormalConjectures.ScottishBook.«67»

/-!
# Scottish Book Problem 67: both games on a countable set

Proof of `ScottishBook67.scottish_book_67.variants.nat_one`. Player `A` always keeps the elements of
the current set `X` that have an odd number of elements of `X` below them (a half of `X`). For a
point `x` surviving all moves, the number of elements of the current set below `x` drops at every
move of `A` (the least element of `X` is discarded) and does not grow at a move of `B` (a subset),
which is impossible forever.

Proof of `ScottishBook67.scottish_book_67.variants.nat_two`. In game (2) player `A` always takes the
elements of the uncovered part with an even number of uncovered elements below them; this half
contains the least uncovered element, and a point that is never covered would bound infinitely many
distinct least elements.
-/

open ScottishBook67 Cardinal

namespace Funktor.ScottishBook67

open Classical in
/-- `A`'s move: keep the elements of `X` having an odd number of elements of `X` below them. -/
noncomputable def oddHalf (X : Set ℕ) : Set ℕ := {n | n ∈ X ∧ Odd (Nat.count (· ∈ X) n)}

/-- A set of naturals has the cardinality of `ℕ` iff it is infinite. -/
lemma mk_eq_nat_iff {X : Set ℕ} : #X = #ℕ ↔ X.Infinite := by
  rw [Cardinal.mk_nat, ← (Set.to_countable X).le_aleph0.ge_iff_eq, ← not_lt,
    lt_aleph0_iff_set_finite, Set.Infinite]

open Classical in
/-- The elements of an infinite `X ⊆ ℕ` whose number of predecessors in `X` satisfies `P` form a
half of `X`, if `P` holds at all positions `2 * i + r` and fails at all positions `2 * i + s`. -/
lemma isHalf_count {X : Set ℕ} (hX : X.Infinite) (P : ℕ → Prop) (r s : ℕ)
    (hr : ∀ i, P (2 * i + r)) (hs : ∀ i, ¬ P (2 * i + s)) :
    IsHalf {n | n ∈ X ∧ P (Nat.count (· ∈ X) n)} X := by
  have hinj := Nat.nth_injective (p := fun n ↦ n ∈ X) hX
  have hmem : ∀ i, Nat.nth (fun n ↦ n ∈ X) i ∈ X :=
    fun i ↦ Nat.nth_mem_of_infinite (p := fun n ↦ n ∈ X) hX i
  have hcnt : ∀ i, Nat.count (fun n ↦ n ∈ X) (Nat.nth (fun n ↦ n ∈ X) i) = i :=
    fun i ↦ Nat.count_nth_of_infinite (p := fun n ↦ n ∈ X) hX i
  have hH : {n | n ∈ X ∧ P (Nat.count (· ∈ X) n)}.Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun i ↦ Nat.nth (fun n ↦ n ∈ X) (2 * i + r))
      (fun a b h ↦ by have := hinj h; omega) (fun i ↦ ?_)
    exact ⟨hmem _, by rw [hcnt]; exact hr i⟩
  have hD : (X \ {n | n ∈ X ∧ P (Nat.count (· ∈ X) n)}).Infinite := by
    refine Set.infinite_of_injective_forall_mem (f := fun i ↦ Nat.nth (fun n ↦ n ∈ X) (2 * i + s))
      (fun a b h ↦ by have := hinj h; omega) (fun i ↦ ?_)
    refine ⟨hmem _, fun h ↦ hs i ?_⟩
    have := h.2
    rwa [hcnt] at this
  exact ⟨fun n hn ↦ hn.1, (mk_eq_nat_iff.2 hH).trans (mk_eq_nat_iff.2 hX).symm,
    (mk_eq_nat_iff.2 hD).trans (mk_eq_nat_iff.2 hX).symm⟩

lemma oddHalf_isHalf {X : Set ℕ} (hX : X.Infinite) : IsHalf (oddHalf X) X :=
  isHalf_count hX Odd 1 0 odd_two_mul_add_one fun i ↦ by simp

open Classical in
lemma count_mono {X Y : Set ℕ} (h : Y ⊆ X) (x : ℕ) :
    Nat.count (· ∈ Y) x ≤ Nat.count (· ∈ X) x := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  exact Finset.card_le_card (fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, h hn.2⟩)

open Classical in
lemma count_oddHalf_lt {X : Set ℕ} {x : ℕ} (hx : x ∈ oddHalf X) :
    Nat.count (· ∈ oddHalf X) x < Nat.count (· ∈ X) x := by
  have hpos : 0 < Nat.count (· ∈ X) x := hx.2.pos
  rw [Nat.count_eq_card_filter_range] at hpos ⊢
  rw [Nat.count_eq_card_filter_range]
  obtain ⟨y, hy⟩ := Finset.card_pos.1 hpos
  rw [Finset.mem_filter, Finset.mem_range] at hy
  have hne : ∃ m, m ∈ X := ⟨y, hy.2⟩
  set m₀ := Nat.find hne with hm₀
  have hm₀X : m₀ ∈ X := Nat.find_spec hne
  have hm₀y : m₀ ≤ y := Nat.find_min' hne hy.2
  have hc0 : Nat.count (· ∈ X) m₀ = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hmX
    exact Nat.find_min hne (Finset.mem_range.1 hm) hmX
  apply Finset.card_lt_card
  refine ⟨fun n hn ↦ by
    simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.1⟩, fun hsub ↦ ?_⟩
  have : m₀ ∈ (Finset.range x).filter (· ∈ X) :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt hm₀y hy.1), hm₀X⟩
  have h1 : m₀ ∈ oddHalf X := (Finset.mem_filter.1 (hsub this)).2
  have h2 : Odd (Nat.count (fun n ↦ n ∈ X) m₀) := h1.2
  rw [hc0] at h2
  exact (Nat.not_odd_iff_even.2 (by decide : Even 0)) h2

/-- The strategy of `A`: take the odd half of the last set of the history. -/
noncomputable def strategy (l : List (Set ℕ)) : Set ℕ := oddHalf (l.getLast?.getD Set.univ)

lemma strategy_append (l : List (Set ℕ)) (X : Set ℕ) : strategy (l ++ [X]) = oddHalf X := by
  simp [strategy]

lemma isLegal_strategy : IsLegal strategy := fun l X hX ↦ by
  rw [strategy_append]; exact oddHalf_isHalf (mk_eq_nat_iff.1 hX)

lemma strategy_play (E : ℕ → Set ℕ) (k : ℕ) :
    strategy ((List.range (k + 1)).map E) = oddHalf (E k) := by
  rw [List.range_succ, List.map_append, List.map_singleton, strategy_append]

open Classical in
/-- Game (1) on `ℕ`: `A` wins by always keeping the odd half. The number of elements of the current
set below a surviving point drops at every move of `A` and never grows at a move of `B`. -/
theorem nat_one : type_of% scottish_book_67.variants.nat_one := by
  refine ⟨strategy, isLegal_strategy, ?_⟩
  intro E _ hA hB
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 hne
  rw [Set.mem_iInter] at hx
  have hstep : ∀ j, Nat.count (fun n ↦ n ∈ E (2 * j + 2)) x <
      Nat.count (fun n ↦ n ∈ E (2 * j)) x := by
    intro j
    have h1 : E (2 * j + 1) = oddHalf (E (2 * j)) := by
      rw [hA (2 * j) (even_two_mul j), strategy_play]
    have hx1 : x ∈ oddHalf (E (2 * j)) := h1 ▸ hx (2 * j + 1)
    have hlt := count_oddHalf_lt hx1
    have hodd : ¬ Even (2 * j + 1) := by simp
    have hsub : E (2 * j + 2) ⊆ E (2 * j + 1) := (hB (2 * j + 1) hodd).1
    have hle := count_mono hsub x
    rw [h1] at hle
    exact lt_of_le_of_lt hle hlt
  have hdec : ∀ j, Nat.count (fun n ↦ n ∈ E (2 * j)) x + j ≤
      Nat.count (fun n ↦ n ∈ E 0) x := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hstep j
      rw [show 2 * (j + 1) = 2 * j + 2 by ring]
      omega
  have := hdec (Nat.count (fun n ↦ n ∈ E 0) x + 1)
  omega

open Classical in
/-- `A`'s move in game (2): keep the elements of `X` having an even number of elements of `X` below
them; this half contains the least element of `X`. -/
noncomputable def evenHalf (X : Set ℕ) : Set ℕ := {n | n ∈ X ∧ Even (Nat.count (· ∈ X) n)}

lemma evenHalf_isHalf {X : Set ℕ} (hX : X.Infinite) : IsHalf (evenHalf X) X :=
  isHalf_count hX Even 0 1 (fun i ↦ by simp) fun i ↦ by simp

open Classical in
lemma find_mem_evenHalf {X : Set ℕ} (hne : ∃ m, m ∈ X) : Nat.find hne ∈ evenHalf X := by
  refine ⟨Nat.find_spec hne, ?_⟩
  have : Nat.count (fun n ↦ n ∈ X) (Nat.find hne) = 0 := by
    rw [Nat.count_eq_card_filter_range, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm hmX
    exact Nat.find_min hne (Finset.mem_range.1 hm) hmX
  convert (by decide : Even 0)

/-- The strategy of `A` in game (2): take the even half of the uncovered part. -/
noncomputable def strategyTwo (l : List (Set ℕ)) : Set ℕ := evenHalf (l.getLast?.getD Set.univ)

lemma strategyTwo_append (l : List (Set ℕ)) (X : Set ℕ) : strategyTwo (l ++ [X]) = evenHalf X := by
  simp [strategyTwo]

/-- Game (2) on `ℕ`: `A` wins by always taking the even half of the uncovered part, which contains
its least element; a point never covered would bound infinitely many distinct such least
elements. -/
theorem nat_two : type_of% scottish_book_67.variants.nat_two := by
  classical
  refine ⟨strategyTwo, fun l X hX ↦ ?_, ?_⟩
  · rw [strategyTwo_append]; exact evenHalf_isHalf (mk_eq_nat_iff.1 hX)
  intro F hA _
  by_contra hne
  obtain ⟨n, hn⟩ : ∃ n, n ∉ ⋃ k, F k := by
    by_contra h; push Not at h; exact hne (Set.eq_univ_of_forall h)
  rw [Set.mem_iUnion] at hn
  push Not at hn
  have hrest : ∀ k, n ∈ rest F k := fun k ↦ ⟨trivial, by simp [hn]⟩
  have hex : ∀ j, ∃ m, m ∈ rest F (2 * j) := fun j ↦ ⟨n, hrest _⟩
  let m : ℕ → ℕ := fun j ↦ Nat.find (hex j)
  have hmF : ∀ j, m j ∈ F (2 * j) := fun j ↦ by
    have h1 : F (2 * j) = evenHalf (rest F (2 * j)) := by
      rw [hA (2 * j) (even_two_mul j), strategyTwo_append]
    rw [h1]; exact find_mem_evenHalf (hex j)
  have hmle : ∀ j, m j ≤ n := fun j ↦ Nat.find_min' (hex j) (hrest _)
  have hinj : Function.Injective m := by
    intro j j' h
    by_contra hjj
    rcases lt_or_gt_of_ne hjj with hlt | hlt
    · have h2 : m j' ∈ rest F (2 * j') := Nat.find_spec (hex j')
      exact h2.2 (Set.mem_biUnion (show 2 * j < 2 * j' by omega) (h ▸ hmF j))
    · have h2 : m j ∈ rest F (2 * j) := Nat.find_spec (hex j)
      exact h2.2 (Set.mem_biUnion (show 2 * j' < 2 * j by omega) (h.symm ▸ hmF j'))
  exact (Set.infinite_range_of_injective hinj) ((Set.finite_Iic n).subset
    (by rintro _ ⟨j, rfl⟩; exact hmle j))

end Funktor.ScottishBook67
