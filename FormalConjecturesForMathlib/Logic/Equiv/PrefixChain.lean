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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Permutations of `ℕ` from a chain of lists

A sequence of lists without duplicates, each a prefix of the next, such that the `n`-th list
contains every `k < n`, defines a permutation `π` of `ℕ` whose initial segments are these lists
(`Equiv.Perm.exists_of_prefix_chain`); partial sums of a series along `π` are then sums over the
lists (`Equiv.Perm.sum_range_of_prefix_chain`). This is the bookkeeping behind greedy
constructions of rearrangements of series: at every stage one appends finitely many unused
indices, among them the least unused one.

The construction is split into general steps: every list of the chain is a prefix of the later
ones (`Equiv.Perm.isPrefix_of_prefix_chain`), so the lists agree on common indices
(`Equiv.Perm.getElem_eq_of_prefix_chain`), and a map agreeing with all of them is a bijection
(`Equiv.Perm.bijective_of_prefix_chain`).
-/

@[expose] public section

open Finset

namespace Equiv.Perm

/-- In a chain of lists, each a prefix of the next, with the `n`-th containing every `k < n` and
without duplicates, the `n`-th list has length at least `n`. -/
theorem le_length_of_prefix_chain {l : ℕ → List ℕ} (hnd : ∀ n, (l n).Nodup)
    (hcov : ∀ n, ∀ k < n, k ∈ l n) (n : ℕ) : n ≤ (l n).length := by
  have hsub : Finset.range n ⊆ (l n).toFinset := fun k hk ↦
    List.mem_toFinset.2 (hcov n k (Finset.mem_range.1 hk))
  have := Finset.card_le_card hsub
  rwa [Finset.card_range, List.toFinset_card_of_nodup (hnd n)] at this

/-- In a chain of lists, each a prefix of the next, every list is a prefix of all later ones. -/
theorem isPrefix_of_prefix_chain {α : Type*} {l : ℕ → List α} (hpre : ∀ n, l n <+: l (n + 1))
    {n m : ℕ} (h : n ≤ m) : l n <+: l m := by
  induction m, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ m _ ih => exact ih.trans (hpre m)

/-- In a chain of lists, each a prefix of the next, any two lists long enough to have a `j`-th
entry agree there. -/
theorem getElem_eq_of_prefix_chain {α : Type*} {l : ℕ → List α}
    (hpre : ∀ n, l n <+: l (n + 1)) {n m j : ℕ} (hn : j < (l n).length)
    (hm : j < (l m).length) : (l n)[j] = (l m)[j] := by
  rcases le_total n m with h | h
  · exact (isPrefix_of_prefix_chain hpre h).getElem hn
  · exact ((isPrefix_of_prefix_chain hpre h).getElem hm).symm

/-- A map `f : ℕ → ℕ` that agrees with every list of a chain without duplicates, the `n`-th list
containing every `k < n`, is a bijection. -/
theorem bijective_of_prefix_chain {l : ℕ → List ℕ} (hnd : ∀ n, (l n).Nodup)
    (hcov : ∀ n, ∀ k < n, k ∈ l n) {f : ℕ → ℕ}
    (hf : ∀ n j (hj : j < (l n).length), f j = (l n)[j]) : Function.Bijective f := by
  have hlen := le_length_of_prefix_chain hnd hcov
  refine ⟨fun i j hij ↦ ?_, fun k ↦ ?_⟩
  · set n := max i j + 1
    have hi : i < (l n).length := Nat.lt_of_lt_of_le (by omega) (hlen n)
    have hj : j < (l n).length := Nat.lt_of_lt_of_le (by omega) (hlen n)
    rw [hf n i hi, hf n j hj] at hij
    exact (List.Nodup.getElem_inj_iff (hnd n)).1 hij
  · obtain ⟨p, hp, hpk⟩ := List.mem_iff_getElem.1 (hcov (k + 1) k (Nat.lt_succ_self k))
    exact ⟨p, by rw [hf _ p hp, hpk]⟩

/-- A chain of lists without duplicates, each a prefix of the next, the `n`-th containing every
`k < n`, is the sequence of initial segments of a permutation of `ℕ`. -/
theorem exists_of_prefix_chain (l : ℕ → List ℕ) (hnd : ∀ n, (l n).Nodup)
    (hpre : ∀ n, l n <+: l (n + 1)) (hcov : ∀ n, ∀ k < n, k ∈ l n) :
    ∃ π : Equiv.Perm ℕ, ∀ n j (hj : j < (l n).length), π j = (l n)[j] := by
  have hlen := le_length_of_prefix_chain hnd hcov
  let π : ℕ → ℕ := fun j ↦ (l (j + 1))[j]'(Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (hlen _))
  have hπ : ∀ n j (hj : j < (l n).length), π j = (l n)[j] := fun n j hj ↦
    getElem_eq_of_prefix_chain hpre _ hj
  exact ⟨Equiv.ofBijective π (bijective_of_prefix_chain hnd hcov hπ), hπ⟩

/-- Partial sums along the permutation of a prefix chain are sums over the lists. -/
theorem sum_range_of_prefix_chain {M : Type*} [AddCommMonoid M] {l : ℕ → List ℕ}
    {π : Equiv.Perm ℕ} (hπ : ∀ n j (hj : j < (l n).length), π j = (l n)[j]) (x : ℕ → M)
    (n : ℕ) {N : ℕ} (hN : N ≤ (l n).length) :
    ∑ i ∈ range N, x (π i) = (((l n).take N).map x).sum := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih (by omega), List.take_add_one, List.map_append, List.sum_append,
      List.getElem?_eq_getElem (by omega), hπ n N (by omega)]
    simp

end Equiv.Perm
