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

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push

/-!
# Next-fit packing of intervals

Items of lengths `h n ∈ [0, s]` arrive one by one and are put into bins `[0, 2s)`: an item goes
into the current bin right after the previous items if it fits, and otherwise opens a new bin.
Every bin that has been closed is filled to more than `s`, so if all partial sums of the lengths are
at most `H`, at most `H / s + 1` bins are used. This works for infinitely many items.

## Main statements

* `BoxPacking.exists_nextFit`: placement of a sequence of intervals of lengths in `[0, s]` with
  bounded partial sums into bins `[0, 2s)` with bin index `≤ H / s`, disjoint within each bin.

## Auxiliary lemmas

* `BoxPacking.nextFitState_succ_snd_sub_mem`: item `n` lies inside its bin `[0, 2s]`.
* `BoxPacking.nextFitState_succ_snd_le_of_lt`: an earlier item in the same bin ends before a later
  one starts.
* `BoxPacking.disjoint_Ico_of_forall_lt`: intervals with the same label, each earlier one ending
  before each later one starts, are disjoint.
-/

@[expose] public section

open Finset Set

namespace BoxPacking

/-- The next-fit state `(bin, fill)` before item `n`: the index of the current bin and how much of
it is filled. -/
noncomputable def nextFitState (s : ℝ) (h : ℕ → ℝ) : ℕ → ℕ × ℝ
  | 0 => (0, 0)
  | n + 1 =>
    if (nextFitState s h n).2 + h n ≤ 2 * s then
      ((nextFitState s h n).1, (nextFitState s h n).2 + h n)
    else ((nextFitState s h n).1 + 1, h n)

variable {s : ℝ} {h : ℕ → ℝ}

theorem nextFitState_zero : nextFitState s h 0 = (0, 0) := rfl

theorem nextFitState_succ_of_le {n : ℕ} (hn : (nextFitState s h n).2 + h n ≤ 2 * s) :
    nextFitState s h (n + 1) =
      ((nextFitState s h n).1, (nextFitState s h n).2 + h n) := by
  simp [nextFitState, hn]

theorem nextFitState_succ_of_lt {n : ℕ} (hn : 2 * s < (nextFitState s h n).2 + h n) :
    nextFitState s h (n + 1) = ((nextFitState s h n).1 + 1, h n) := by
  simp [nextFitState, not_le.2 hn]

theorem nextFitState_fst_le_succ (n : ℕ) :
    (nextFitState s h n).1 ≤ (nextFitState s h (n + 1)).1 := by
  rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
  · rw [nextFitState_succ_of_le hn]
  · rw [nextFitState_succ_of_lt hn]; exact Nat.le_succ _

theorem monotone_nextFitState_fst : Monotone fun n ↦ (nextFitState s h n).1 :=
  monotone_nat_of_le_succ nextFitState_fst_le_succ

theorem nextFitState_snd_mem (h0 : ∀ n, 0 ≤ h n) (hle : ∀ n, h n ≤ s) (n : ℕ) :
    0 ≤ (nextFitState s h n).2 ∧ (nextFitState s h n).2 ≤ 2 * s := by
  induction n with
  | zero =>
    simp only [nextFitState_zero, le_refl, true_and]
    linarith [h0 0, hle 0]
  | succ n ih =>
    rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
    · rw [nextFitState_succ_of_le hn]; exact ⟨by linarith [h0 n], hn⟩
    · rw [nextFitState_succ_of_lt hn]; exact ⟨h0 n, by linarith [h0 n, hle n]⟩

/-- The key invariant: every closed bin holds more than `s`. -/
theorem nextFitState_invariant (hle : ∀ n, h n ≤ s) (n : ℕ) :
    s * (nextFitState s h n).1 + (nextFitState s h n).2 ≤ ∑ i ∈ range n, h i := by
  induction n with
  | zero => simp [nextFitState_zero]
  | succ n ih =>
    rw [sum_range_succ]
    rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
    · rw [nextFitState_succ_of_le hn]; simp only; linarith
    · rw [nextFitState_succ_of_lt hn]; push_cast; linarith [hle n]

/-- Within one bin the fill only grows. -/
theorem nextFitState_snd_le_of_fst_eq {m n : ℕ} (hmn : m ≤ n)
    (he : (nextFitState s h n).1 = (nextFitState s h m).1) (h0 : ∀ n, 0 ≤ h n) :
    (nextFitState s h m).2 ≤ (nextFitState s h n).2 := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ n hmn ih =>
    have hmono := monotone_nextFitState_fst (s := s) (h := h)
    have h1 : (nextFitState s h n).1 = (nextFitState s h m).1 :=
      le_antisymm (he ▸ hmono (Nat.le_succ n)) (hmono hmn)
    rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
    · rw [nextFitState_succ_of_le hn]; simp only; linarith [ih h1, h0 n]
    · rw [nextFitState_succ_of_lt hn] at he; simp only at he; omega

/-- After next fit has placed item `n`, it occupies `[fill - h n, fill)` inside the bin `[0, 2s]`,
where `fill` is the fill of the current bin after item `n`. -/
theorem nextFitState_succ_snd_sub_mem (h0 : ∀ n, 0 ≤ h n) (hle : ∀ n, h n ≤ s) (n : ℕ) :
    0 ≤ (nextFitState s h (n + 1)).2 - h n ∧
      (nextFitState s h (n + 1)).2 - h n + h n ≤ 2 * s := by
  rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
  · rw [nextFitState_succ_of_le hn]; simp only
    exact ⟨by linarith [(nextFitState_snd_mem h0 hle n).1], by linarith⟩
  · rw [nextFitState_succ_of_lt hn]; simp only
    exact ⟨by linarith, by linarith [hle n, h0 n]⟩

/-- In next fit, if items `m < n` end up in the same bin, then item `m` ends before item `n`
starts. -/
theorem nextFitState_succ_snd_le_of_lt (h0 : ∀ n, 0 ≤ h n) {m n : ℕ} (hmn : m < n)
    (he : (nextFitState s h (m + 1)).1 = (nextFitState s h (n + 1)).1) :
    (nextFitState s h (m + 1)).2 ≤ (nextFitState s h (n + 1)).2 - h n := by
  have hmono := monotone_nextFitState_fst (s := s) (h := h)
  have hn1 : (nextFitState s h n).1 = (nextFitState s h (m + 1)).1 :=
    le_antisymm (he ▸ hmono (Nat.le_succ n)) (hmono hmn)
  have hfill := nextFitState_snd_le_of_fst_eq hmn hn1 h0
  rcases le_or_gt ((nextFitState s h n).2 + h n) (2 * s) with hn | hn
  · rw [nextFitState_succ_of_le hn]; simp only; linarith
  · rw [nextFitState_succ_of_lt hn] at he; simp only at he; omega

/-- If, among indices with the same label `f`, every earlier interval `[a m, b m)` ends before
every later one starts, then two intervals with distinct indices and the same label are
disjoint. -/
theorem disjoint_Ico_of_forall_lt {ι α β : Type*} [LinearOrder ι] [Preorder α] {f : ι → β}
    {a b : ι → α} (hab : ∀ m n, m < n → f m = f n → b m ≤ a n) :
    ∀ m n, m ≠ n → f m = f n → Disjoint (Ico (a m) (b m)) (Ico (a n) (b n)) := by
  intro m n hne he
  rcases hne.lt_or_gt with hlt | hlt
  · exact Set.disjoint_left.2 fun x hx hx' ↦
      lt_irrefl x (hx.2.trans_le ((hab m n hlt he).trans hx'.1))
  · exact Set.disjoint_right.2 fun x hx hx' ↦
      lt_irrefl x (hx.2.trans_le ((hab n m hlt he.symm).trans hx'.1))

/-- **Next fit.** A sequence of intervals of lengths in `[0, s]` whose partial sums are at most `H`
can be placed into bins `[0, 2s)`, with bin indices at most `H / s`, so that intervals in the same
bin are disjoint. -/
theorem exists_nextFit {s H : ℝ} {h : ℕ → ℝ} (h0 : ∀ n, 0 ≤ h n) (hle : ∀ n, h n ≤ s)
    (hsum : ∀ n, ∑ i ∈ range n, h i ≤ H) :
    ∃ (bin : ℕ → ℕ) (pos : ℕ → ℝ), (∀ n, s * bin n ≤ H) ∧
      (∀ n, 0 ≤ pos n ∧ pos n + h n ≤ 2 * s) ∧
      ∀ m n, m ≠ n → bin m = bin n →
        Disjoint (Ico (pos m) (pos m + h m)) (Ico (pos n) (pos n + h n)) := by
  refine ⟨fun n ↦ (nextFitState s h (n + 1)).1, fun n ↦ (nextFitState s h (n + 1)).2 - h n,
    fun n ↦ ?_, nextFitState_succ_snd_sub_mem h0 hle, disjoint_Ico_of_forall_lt ?_⟩
  · linarith [nextFitState_invariant hle (n + 1), hsum (n + 1),
      (nextFitState_snd_mem h0 hle (n + 1)).1]
  · exact fun m n hmn he ↦ by simpa using nextFitState_succ_snd_le_of_lt h0 hmn he

end BoxPacking
