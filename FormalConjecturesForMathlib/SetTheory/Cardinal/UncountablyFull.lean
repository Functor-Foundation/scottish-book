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

public import Mathlib.Data.Set.Countable
public import Mathlib.Data.List.Range

/-!
# Uncountably full sets of finite sequences

A set `S` of lists *contains an uncountably full subset of `Yⁿ`* if the empty list is in `S`
(for `n = 0`), or (for `n + 1`) uncountably many `x ∈ Y` have the property that the lists `t` with
`x :: t ∈ S` again contain an uncountably full subset of `Yⁿ`. Equivalently, `S` contains a tree
of height `n` with nodes in `Y` all of whose branchings are uncountable. These are the full sets
of Fleissner and Roy for the property "uncountable"; they are used to show that some metrizable
spaces built from countable products have positive large inductive dimension (Kulesza 1990).

## Main results

* `Set.UncountablyFull.of_iUnion`: if a countable union contains an uncountably full subset, so
  does one of its members (Lemma 3 of Kulesza, Trans. AMS 318 (1990), §II).
* `Set.exists_uncountablyFull_of_forall_prefix`: if every infinite sequence in `Y` has a prefix of
  length `n` in `T n`, then some `T k` contains an uncountably full subset of `Yᵏ` (Lemma 4 of the
  same paper, without its monotonicity assumption). Its proof follows a sequence of "bad" prefixes
  (none of whose extension sets is uncountably full), built by
  `Set.exists_seq_forall_map_range_of_append` (dependent choice along lists) from
  `Set.exists_mem_forall_not_uncountablyFull_append_singleton` (a bad list has a bad one-step
  extension).
-/

@[expose] public section

namespace Set

variable {β : Type*}

/-- `UncountablyFull Y n S`: the set of lists `S` contains a subset of `Yⁿ` all of whose
branchings are uncountable. -/
def UncountablyFull (Y : Set β) : ℕ → Set (List β) → Prop
  | 0, S => [] ∈ S
  | n + 1, S => ¬ {x ∈ Y | UncountablyFull Y n {t | x :: t ∈ S}}.Countable

variable {Y : Set β}

theorem nonempty_of_not_countable {s : Set β} (h : ¬ s.Countable) : s.Nonempty :=
  nonempty_iff_ne_empty.2 fun he ↦ h (he ▸ countable_empty)

@[simp]
theorem uncountablyFull_zero {S : Set (List β)} : UncountablyFull Y 0 S ↔ [] ∈ S := Iff.rfl

theorem uncountablyFull_succ {n : ℕ} {S : Set (List β)} :
    UncountablyFull Y (n + 1) S ↔ ¬ {x ∈ Y | UncountablyFull Y n {t | x :: t ∈ S}}.Countable :=
  Iff.rfl

theorem UncountablyFull.mono {n : ℕ} {S S' : Set (List β)} (h : UncountablyFull Y n S)
    (hS : S ⊆ S') : UncountablyFull Y n S' := by
  induction n generalizing S S' with
  | zero => exact hS h
  | succ n ih =>
    refine fun hc ↦ h (hc.mono ?_)
    intro x hx
    exact ⟨hx.1, ih hx.2 fun t ht ↦ hS ht⟩

/-- If a countable union contains an uncountably full subset, so does one of its members. -/
theorem UncountablyFull.of_iUnion {ι : Type*} [Countable ι] {n : ℕ} {S : ι → Set (List β)}
    (h : UncountablyFull Y n (⋃ i, S i)) : ∃ i, UncountablyFull Y n (S i) := by
  induction n generalizing S with
  | zero => simpa using h
  | succ n ih =>
    by_contra hne
    simp only [not_exists] at hne
    refine h ((countable_iUnion fun i ↦ (Classical.not_not.1 (hne i) :
      {x ∈ Y | UncountablyFull Y n {t | x :: t ∈ S i}}.Countable)).mono ?_)
    intro x hx
    have hx2 : UncountablyFull Y n (⋃ i, {t | x :: t ∈ S i}) := by
      convert hx.2 using 1
      ext t
      simp
    obtain ⟨i, hi⟩ := ih hx2
    exact mem_iUnion.2 ⟨i, hx.1, hi⟩

theorem UncountablyFull.of_union {n : ℕ} {S S' : Set (List β)}
    (h : UncountablyFull Y n (S ∪ S')) : UncountablyFull Y n S ∨ UncountablyFull Y n S' := by
  rw [union_eq_iUnion] at h
  obtain ⟨b, hb⟩ := h.of_iUnion
  cases b
  · exact Or.inr hb
  · exact Or.inl hb

/-- A set containing an uncountably full subset of `Yⁿ` contains a list of length `n` with all
entries in `Y`. -/
theorem UncountablyFull.exists_mem {n : ℕ} {S : Set (List β)} (h : UncountablyFull Y n S) :
    ∃ s ∈ S, s.length = n ∧ ∀ x ∈ s, x ∈ Y := by
  induction n generalizing S with
  | zero => exact ⟨[], h, rfl, by simp⟩
  | succ n ih =>
    obtain ⟨x, hxY, hx⟩ := nonempty_of_not_countable h
    obtain ⟨t, ht, hlen, htY⟩ := ih hx
    exact ⟨x :: t, ht, by simp [hlen], List.forall_mem_cons.2 ⟨hxY, htY⟩⟩

/-- For uncountable `Y`, the set of all lists with entries in `Y` contains an uncountably full
subset of `Yⁿ` for every `n`. -/
theorem uncountablyFull_lists (hY : ¬ Y.Countable) (n : ℕ) :
    UncountablyFull Y n {s | ∀ x ∈ s, x ∈ Y} := by
  induction n with
  | zero => simp
  | succ n ih =>
    refine fun hc ↦ hY (hc.mono ?_)
    intro x hx
    refine ⟨hx, ?_⟩
    convert ih using 1
    ext t
    simp [hx]

/-- **Dependent choice along lists.** If `P []` holds and every list satisfying `P` extends by
some element of `Y` to a list satisfying `P`, then some sequence with entries in `Y` has all its
prefixes in `P`. -/
theorem exists_seq_forall_map_range_of_append {P : List β → Prop} (h0 : P [])
    (step : ∀ s, P s → ∃ x ∈ Y, P (s ++ [x])) :
    ∃ σ : ℕ → β, (∀ i, σ i ∈ Y) ∧ ∀ n, P ((List.range n).map σ) := by
  choose g hgY hg using fun s : {s // P s} ↦ step s.1 s.2
  let L : ℕ → {s // P s} := fun n ↦ Nat.rec ⟨[], h0⟩ (fun _ s ↦ ⟨s.1 ++ [g s], hg s⟩) n
  have hL : ∀ n, (L n).1 = (List.range n).map (fun i ↦ g (L i)) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      change (L n).1 ++ [g (L n)] = _
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  exact ⟨fun i ↦ g (L i), fun i ↦ hgY _, fun n ↦ hL n ▸ (L n).2⟩

/-- For uncountable `Y`, if no extension set `{t | s ++ t ∈ T (s.length + k)}` of a list `s`
contains an uncountably full subset of `Yᵏ`, then the same holds for `s ++ [x]` for some `x ∈ Y`
(all but countably many in fact). -/
theorem exists_mem_forall_not_uncountablyFull_append_singleton (hY : ¬ Y.Countable)
    (T : ℕ → Set (List β)) {s : List β}
    (hs : ∀ k, ¬ UncountablyFull Y k {t | s ++ t ∈ T (s.length + k)}) :
    ∃ x ∈ Y, ∀ k, ¬ UncountablyFull Y k {t | s ++ [x] ++ t ∈ T ((s ++ [x]).length + k)} := by
  have hc : {x ∈ Y | ¬ ∀ k,
      ¬ UncountablyFull Y k {t | s ++ [x] ++ t ∈ T ((s ++ [x]).length + k)}}.Countable := by
    refine (countable_iUnion fun k ↦ Classical.not_not.1 (hs (k + 1))).mono ?_
    intro x ⟨hxY, hx⟩
    simp only [not_forall, not_not] at hx
    obtain ⟨k, hk⟩ := hx
    refine mem_iUnion.2 ⟨k, hxY, ?_⟩
    convert hk using 1
    ext t
    simp [Nat.add_assoc, Nat.add_comm 1 k]
  obtain ⟨x, hxY, hx⟩ := not_subset.1 fun hsub ↦ hY (hc.mono hsub)
  exact ⟨x, hxY, Classical.not_not.1 fun hb ↦ hx ⟨hxY, hb⟩⟩

/-- **Fleissner's lemma** for the property "uncountable". If every infinite sequence with entries
in an uncountable set `Y` has, for some `n`, its prefix of length `n` in `T n`, then some `T k`
contains an uncountably full subset of `Yᵏ`. -/
theorem exists_uncountablyFull_of_forall_prefix (hY : ¬ Y.Countable) (T : ℕ → Set (List β))
    (hT : ∀ σ : ℕ → β, (∀ i, σ i ∈ Y) → ∃ n, (List.range n).map σ ∈ T n) :
    ∃ k, UncountablyFull Y k (T k) := by
  by_contra hne
  simp only [not_exists] at hne
  -- no prefix of `σ` has an uncountably full extension set
  obtain ⟨σ, hσY, hσ⟩ := exists_seq_forall_map_range_of_append (Y := Y)
    (P := fun s ↦ ∀ k, ¬ UncountablyFull Y k {t | s ++ t ∈ T (s.length + k)}) (by simpa using hne)
    fun _ hs ↦ exists_mem_forall_not_uncountablyFull_append_singleton hY T hs
  obtain ⟨n, hn⟩ := hT σ hσY
  exact hσ n 0 (by simpa using hn)

end Set
