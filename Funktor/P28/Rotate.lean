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
import Mathlib

/-!
# Rotating disjoint intervals of indices

Given intervals `[P j, Q j]` with `P j ≤ Q j < P (j + 1)`, the permutation `rotPerm` of `ℕ` moves
the index `Q j` to the place `P j` and shifts the indices `P j, …, Q j - 1` one place to the right;
indices outside the intervals stay. For a series `∑ x n` the rearranged series `∑ x (rotPerm n)`
moves the term `x (Q j)` back by `Q j - P j` places. Its partial sums differ from those of `x` only
for `P j ≤ M < Q j`, by `x (Q j) - x M` (`sum_range_rotFun_of_mem`, `sum_range_rotFun_of_not_mem`).
-/

open Finset

namespace Funktor.P28

/-- The index of the first interval whose right end is `≥ n`. -/
noncomputable def bIdx (Q : ℕ → ℕ) (n : ℕ) : ℕ := sInf {j | n ≤ Q j}

/-- The rotation: `Q j ↦ P j`-th place, i.e. `rotFun (P j) = Q j` and `rotFun n = n - 1` for
`P j < n ≤ Q j`. -/
noncomputable def rotFun (P Q : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = P (bIdx Q n) then Q (bIdx Q n) else if P (bIdx Q n) < n then n - 1 else n

/-- The inverse rotation. -/
noncomputable def rotInv (P Q : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = Q (bIdx Q n) then P (bIdx Q n) else if P (bIdx Q n) ≤ n then n + 1 else n

section

variable {P Q : ℕ → ℕ} (hPQ : ∀ j, P j ≤ Q j) (hQP : ∀ j, Q j < P (j + 1))
include hPQ hQP

lemma Q_lt_P_of_lt {i j : ℕ} (h : i < j) : Q i < P j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · exact ((ih h).trans_le (hPQ j)).trans (hQP j)
    · exact hQP i

lemma le_Q_self (n : ℕ) : n ≤ Q n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt ((hQP n).trans_le (hPQ (n + 1))))

lemma le_Q_bIdx (n : ℕ) : n ≤ Q (bIdx Q n) :=
  Nat.sInf_mem (s := {j | n ≤ Q j}) ⟨n, le_Q_self hPQ hQP n⟩

omit hPQ hQP in
lemma bIdx_le {n j : ℕ} (h : n ≤ Q j) : bIdx Q n ≤ j := Nat.sInf_le h

omit hPQ hQP in
lemma lt_of_lt_bIdx {n i : ℕ} (h : i < bIdx Q n) : Q i < n := by
  by_contra h'
  exact absurd (bIdx_le (not_lt.1 h')) (not_le.2 h)

lemma bIdx_eq {n j : ℕ} (h1 : n ≤ Q j) (h2 : ∀ i < j, Q i < n) : bIdx Q n = j := by
  refine le_antisymm (bIdx_le h1) (not_lt.1 fun h ↦ ?_)
  exact absurd (le_Q_bIdx hPQ hQP n) (not_le.2 (h2 _ h))

lemma rotFun_le (n : ℕ) : rotFun P Q n ≤ Q (bIdx Q n) := by
  have := le_Q_bIdx hPQ hQP n
  unfold rotFun
  split_ifs <;> omega

omit hQP in
lemma rotInv_le (n : ℕ) : rotInv P Q n ≤ n + 1 := by
  have := hPQ (bIdx Q n)
  unfold rotInv
  split_ifs <;> omega

lemma bIdx_rotFun (n : ℕ) : bIdx Q (rotFun P Q n) = bIdx Q n := by
  refine bIdx_eq hPQ hQP (rotFun_le hPQ hQP n) fun i hi ↦ ?_
  have h1 := Q_lt_P_of_lt hPQ hQP hi
  have h2 := lt_of_lt_bIdx hi
  have h3 := hPQ (bIdx Q n)
  unfold rotFun
  split_ifs <;> omega

lemma bIdx_rotInv (n : ℕ) : bIdx Q (rotInv P Q n) = bIdx Q n := by
  have h0 := le_Q_bIdx hPQ hQP n
  refine bIdx_eq hPQ hQP ?_ fun i hi ↦ ?_
  · have := hPQ (bIdx Q n)
    unfold rotInv
    split_ifs <;> omega
  · have h1 := Q_lt_P_of_lt hPQ hQP hi
    have h2 := lt_of_lt_bIdx hi
    unfold rotInv
    split_ifs <;> omega

lemma rotInv_rotFun (n : ℕ) : rotInv P Q (rotFun P Q n) = n := by
  have hb := bIdx_rotFun hPQ hQP n
  have h0 := le_Q_bIdx hPQ hQP n
  have h3 := hPQ (bIdx Q n)
  unfold rotInv
  rw [hb]
  unfold rotFun
  split_ifs <;> omega

lemma rotFun_rotInv (n : ℕ) : rotFun P Q (rotInv P Q n) = n := by
  have hb := bIdx_rotInv hPQ hQP n
  have h0 := le_Q_bIdx hPQ hQP n
  have h3 := hPQ (bIdx Q n)
  unfold rotFun
  rw [hb]
  unfold rotInv
  split_ifs <;> omega

/-- The rotation of the intervals `[P j, Q j]` as a permutation of `ℕ`. -/
noncomputable def rotPerm : Equiv.Perm ℕ where
  toFun := rotFun P Q
  invFun := rotInv P Q
  left_inv := rotInv_rotFun hPQ hQP
  right_inv := rotFun_rotInv hPQ hQP

lemma rotPerm_apply (n : ℕ) : rotPerm hPQ hQP n = rotFun P Q n := rfl

lemma bIdx_of_mem {j n : ℕ} (h1 : P j ≤ n) (h2 : n ≤ Q j) : bIdx Q n = j :=
  bIdx_eq hPQ hQP h2 fun _ hi ↦ (Q_lt_P_of_lt hPQ hQP hi).trans_le h1

/-- Partial sums inside an interval: the term `x (Q j)` has already arrived, `x M` not yet. -/
theorem sum_range_rotFun_of_mem (x : ℕ → ℝ) {j M : ℕ} (h1 : P j ≤ M) (h2 : M < Q j) :
    ∑ n ∈ range (M + 1), x (rotFun P Q n) = ∑ n ∈ range (M + 1), x n + (x (Q j) - x M) := by
  have hQM : Q j ∉ range M := fun h ↦ by have := mem_range.1 h; omega
  have hR : ∑ n ∈ range (M + 1), x n + (x (Q j) - x M) = ∑ n ∈ insert (Q j) (range M), x n := by
    rw [sum_insert hQM, sum_range_succ]
    ring
  rw [hR]
  refine sum_nbij' (rotFun P Q) (rotInv P Q) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    (fun a _ ↦ rotInv_rotFun hPQ hQP a) (fun b _ ↦ rotFun_rotInv hPQ hQP b) fun _ _ ↦ rfl
  · have ha' : a ≤ M := Nat.lt_succ_iff.1 (mem_range.1 ha)
    have hi : bIdx Q a ≤ j := bIdx_le (ha'.trans h2.le)
    rcases hi.lt_or_eq with hi | hi
    · have := rotFun_le hPQ hQP a
      have := (Q_lt_P_of_lt hPQ hQP hi)
      exact mem_insert_of_mem (mem_range.2 (by omega))
    · rw [mem_insert, mem_range]
      unfold rotFun
      rw [hi]
      split_ifs <;> omega
  · have hb' : b = Q j ∨ b < M := by
      simpa only [mem_insert, mem_range] using hb
    rw [mem_range]
    rcases hb' with rfl | hb'
    · have hb := bIdx_of_mem hPQ hQP (hPQ j) le_rfl
      unfold rotInv
      rw [hb, if_pos rfl]
      omega
    · have := rotInv_le hPQ b
      omega

/-- Partial sums outside the intervals are unchanged. -/
theorem sum_range_rotFun_of_not_mem (x : ℕ → ℝ) {M : ℕ} (h : ∀ j, ¬ (P j ≤ M ∧ M < Q j)) :
    ∑ n ∈ range (M + 1), x (rotFun P Q n) = ∑ n ∈ range (M + 1), x n := by
  refine sum_nbij' (rotFun P Q) (rotInv P Q) (fun a ha ↦ ?_) (fun b hb ↦ ?_)
    (fun a _ ↦ rotInv_rotFun hPQ hQP a) (fun b _ ↦ rotFun_rotInv hPQ hQP b) fun _ _ ↦ rfl
  · simp only [mem_range] at ha ⊢
    have := h (bIdx Q a)
    have := le_Q_bIdx hPQ hQP a
    unfold rotFun
    split_ifs <;> omega
  · simp only [mem_range] at hb ⊢
    have := h (bIdx Q b)
    have := le_Q_bIdx hPQ hQP b
    have := hPQ (bIdx Q b)
    unfold rotInv
    split_ifs <;> omega

/-- The inverse rotation moves an index only inside its interval. -/
theorem rotInv_eq_or_mem (n : ℕ) :
    rotInv P Q n = n ∨ (P (bIdx Q n) ≤ n ∧ P (bIdx Q n) ≤ rotInv P Q n ∧
      rotInv P Q n ≤ Q (bIdx Q n)) := by
  have h0 := le_Q_bIdx hPQ hQP n
  have h3 := hPQ (bIdx Q n)
  unfold rotInv
  split_ifs <;> omega

end

end Funktor.P28
