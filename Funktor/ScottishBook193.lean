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
import FormalConjectures.ScottishBook.«193»

/-!
# Scottish Book Problem 193: proof of the two readings

Banach's match box problem in the model of `ScottishBook193`: `2N + 1` fair picks, the boxes
simulated by `step`.

* `cnt s n k` counts the pick sequences of length `n` that lead from the state `s` to the final
  state `.inr k`; it satisfies the recursion `cnt s (n + 1) k = cnt (step s true) n k +
  cnt (step s false) n k` (split by the first pick).
* Closed form (`cnt_inl`): from `(l, r)` with `l + r + 1 + e` picks, the count is
  `[k ≤ r] C(l + r − k, l) 2^(e + k) + [k ≤ l] C(l + r − k, r) 2^(e + k)` (the left box found
  empty after `l` left and `r − k` right picks, or symmetrically); proved by induction on `l + r`
  with Pascal's rule.
* `2N + 1` picks always end the run (`foldl_isInr`), so `remaining N ω = k` is exactly reaching
  `.inr k`, which gives Feller's formula `C(2N − k, N) / 2 ^ (2N − k)`.
* For `N = 50` the figures (mean `≈ 7.04`, `P(K ≤ 5) ≈ 0.46`, `P(K ≤ 6) ≈ 0.53`) are exact integer
  computations from the formula, checked by `decide`.
-/

open Finset ScottishBook193

namespace Funktor.ScottishBook193

/-- Number of pick sequences of length `n` leading from the state `s` to `.inr k`. -/
def cnt (s : (ℕ × ℕ) ⊕ ℕ) (n k : ℕ) : ℕ :=
  #{ω : Fin n → Bool | (List.ofFn ω).foldl step s = .inr k}

/-- A final state is absorbing. -/
theorem foldl_inr (j : ℕ) (L : List Bool) : L.foldl step (.inr j) = .inr j := by
  induction L with
  | nil => rfl
  | cons b L ih => exact ih

/-- From a final state `.inr j` every pick sequence ends at `.inr j`. -/
theorem cnt_inr (j n k : ℕ) : cnt (.inr j) n k = if j = k then 2 ^ n else 0 := by
  unfold cnt
  simp only [foldl_inr, Sum.inr.injEq]
  split_ifs with h <;> simp [h]

/-- One more pick: split on the first pick. -/
theorem cnt_succ (s : (ℕ × ℕ) ⊕ ℕ) (n k : ℕ) :
    cnt s (n + 1) k = cnt (step s true) n k + cnt (step s false) n k := by
  unfold cnt
  simp only [card_filter]
  set F : (Fin (n + 1) → Bool) → ℕ := fun ω ↦
    if (List.ofFn ω).foldl step s = .inr k then 1 else 0 with hF
  have e := Fintype.sum_equiv (Fin.consEquiv fun _ ↦ Bool) (fun p ↦ F (Fin.cons p.1 p.2)) F
    (fun p ↦ rfl)
  rw [← e, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [hF, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ, List.foldl_cons]

/-- The closed form of `cnt` from a non-final state. -/
def cntFormula (l r e k : ℕ) : ℕ :=
  (if k ≤ r then (l + r - k).choose l * 2 ^ (e + k) else 0) +
    (if k ≤ l then (l + r - k).choose r * 2 ^ (e + k) else 0)

/-- Swapping the two boxes. -/
def swapBoxes : (ℕ × ℕ) ⊕ ℕ → (ℕ × ℕ) ⊕ ℕ
  | .inl (l, r) => .inl (r, l)
  | .inr k => .inr k

/-- Swapping the boxes turns a pick of one box into a pick of the other. -/
theorem step_swapBoxes (s : (ℕ × ℕ) ⊕ ℕ) (b : Bool) :
    step (swapBoxes s) b = swapBoxes (step s !b) := by
  rcases s with ⟨l, r⟩ | k <;> cases b <;> simp only [step, swapBoxes, Bool.not_true,
    Bool.not_false] <;> split_ifs <;> rfl

/-- The counts are symmetric in the two boxes. -/
theorem cnt_swapBoxes (s : (ℕ × ℕ) ⊕ ℕ) (n k : ℕ) : cnt (swapBoxes s) n k = cnt s n k := by
  induction n generalizing s with
  | zero =>
    have h : swapBoxes s = .inr k ↔ s = .inr k := by
      rcases s with ⟨l, r⟩ | j <;> simp [swapBoxes]
    simp only [cnt, List.ofFn_zero, List.foldl_nil, h]
  | succ n ih =>
    rw [cnt_succ, cnt_succ, step_swapBoxes, step_swapBoxes, ih, ih, Bool.not_true,
      Bool.not_false, Nat.add_comm]

/-- The closed form is symmetric in the two boxes. -/
theorem cntFormula_comm (l r e k : ℕ) : cntFormula l r e k = cntFormula r l e k := by
  unfold cntFormula
  rw [Nat.add_comm l r]
  exact Nat.add_comm _ _

/-- `cnt_inl`, by induction on the number `l + r` of remaining matches; the case of an empty
right box follows from the case of an empty left box by `cnt_swapBoxes`. -/
theorem cnt_inl_aux (s : ℕ) :
    ∀ l r e k, l + r = s → cnt (.inl (l, r)) (l + r + 1 + e) k = cntFormula l r e k := by
  induction s with
  | zero =>
    intro l r e k hs
    obtain ⟨rfl, rfl⟩ : l = 0 ∧ r = 0 := by omega
    rw [show 0 + 0 + 1 + e = e + 1 by omega, cnt_succ]
    simp only [step, if_true, cnt_inr, cntFormula]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [Ne.symm hk, hk]
  | succ s ih =>
    -- left box empty, right box `r + 1`
    have hleft : ∀ r e k, r = s →
        cnt (.inl (0, r + 1)) (0 + (r + 1) + 1 + e) k = cntFormula 0 (r + 1) e k := by
      intro r e k hr
      rw [show 0 + (r + 1) + 1 + e = (0 + (r + 1) + e) + 1 by omega, cnt_succ]
      simp only [step, if_true, cnt_inr, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show 0 + (r + 1) + e = 0 + r + 1 + e by omega, ih 0 r e k (by omega)]
      simp only [cntFormula]
      rcases Nat.lt_or_ge (r + 1) k with h | h
      · have h1 : ¬ r + 1 = k := by omega
        simp [h1, show ¬ k ≤ r by omega, show ¬ k ≤ r + 1 by omega, show ¬ k = 0 by omega]
      rcases Nat.eq_or_lt_of_le h with h | h
      · subst h
        simp [show ¬ r + 1 ≤ r by omega]
        ring
      · have h1 : ¬ r + 1 = k := by omega
        by_cases hk : k = 0
        · subst hk; simp
        · simp [h1, hk, show k ≤ r by omega, show k ≤ r + 1 by omega]
    intro l r e k hs
    rcases l with _ | l <;> rcases r with _ | r
    · omega
    · exact hleft r e k (by omega)
    · -- right box empty: swap the boxes
      rw [show (.inl (l + 1, 0) : (ℕ × ℕ) ⊕ ℕ) = swapBoxes (.inl (0, l + 1)) from rfl,
        cnt_swapBoxes, cntFormula_comm, show l + 1 + 0 + 1 + e = 0 + (l + 1) + 1 + e by omega]
      exact hleft l e k (by omega)
    · -- both boxes non-empty
      rw [show l + 1 + (r + 1) + 1 + e = (l + 1 + (r + 1) + e) + 1 by omega, cnt_succ]
      simp only [step, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      rw [show l + 1 + (r + 1) + e = l + (r + 1) + 1 + e by omega, ih l (r + 1) e k (by omega)]
      rw [show l + (r + 1) + 1 + e = l + 1 + r + 1 + e by omega, ih (l + 1) r e k (by omega)]
      simp only [cntFormula]
      have A : (if k ≤ r + 1 then (l + 1 + (r + 1) - k).choose (l + 1) * 2 ^ (e + k) else 0) =
          (if k ≤ r + 1 then (l + (r + 1) - k).choose l * 2 ^ (e + k) else 0) +
            (if k ≤ r then (l + 1 + r - k).choose (l + 1) * 2 ^ (e + k) else 0) := by
        by_cases h1 : k ≤ r + 1
        · obtain ⟨j, hj⟩ : ∃ j, r + 1 - k = j := ⟨_, rfl⟩
          rw [if_pos h1, if_pos h1, show l + 1 + (r + 1) - k = (l + j) + 1 by omega,
            show l + (r + 1) - k = l + j by omega, Nat.choose_succ_succ']
          by_cases h2 : k ≤ r
          · rw [if_pos h2, show l + 1 + r - k = l + j by omega]; ring
          · obtain rfl : j = 0 := by omega
            rw [if_neg h2, Nat.add_zero, Nat.choose_succ_self]; ring
        · rw [if_neg h1, if_neg h1, if_neg (by omega)]
      have B : (if k ≤ l + 1 then (l + 1 + (r + 1) - k).choose (r + 1) * 2 ^ (e + k) else 0) =
          (if k ≤ l then (l + (r + 1) - k).choose (r + 1) * 2 ^ (e + k) else 0) +
            (if k ≤ l + 1 then (l + 1 + r - k).choose r * 2 ^ (e + k) else 0) := by
        by_cases h1 : k ≤ l + 1
        · obtain ⟨j, hj⟩ : ∃ j, l + 1 - k = j := ⟨_, rfl⟩
          rw [if_pos h1, if_pos h1, show l + 1 + (r + 1) - k = (r + j) + 1 by omega,
            show l + 1 + r - k = r + j by omega, Nat.choose_succ_succ']
          by_cases h2 : k ≤ l
          · rw [if_pos h2, show l + (r + 1) - k = r + j by omega]; ring
          · obtain rfl : j = 0 := by omega
            rw [if_neg h2, Nat.add_zero, Nat.choose_succ_self]; ring
        · rw [if_neg h1, if_neg h1, if_neg (by omega)]
      rw [A, B]
      ring

/-- The closed form of `cnt` from the non-final state `.inl (l, r)` after `l + r + 1 + e`
picks. -/
theorem cnt_inl (l r e k : ℕ) : cnt (.inl (l, r)) (l + r + 1 + e) k = cntFormula l r e k :=
  cnt_inl_aux _ l r e k rfl

/-- Enough picks always end the run. -/
theorem foldl_isInr : ∀ (L : List Bool) (l r : ℕ), l + r + 1 ≤ L.length →
    ∃ k, L.foldl step (.inl (l, r)) = .inr k
  | [], _, _, h => by simp at h
  | b :: L, l, r, h => by
    simp only [List.length_cons] at h
    simp only [List.foldl_cons]
    cases b
    · by_cases hr : r = 0
      · exact ⟨l, by simp [step, hr, foldl_inr]⟩
      · simpa [step, hr] using foldl_isInr L l (r - 1) (by omega)
    · by_cases hl : l = 0
      · exact ⟨r, by simp [step, hl, foldl_inr]⟩
      · simpa [step, hl] using foldl_isInr L (l - 1) r (by omega)

/-- The value of a state is bounded by the initial box size. -/
def bnd : (ℕ × ℕ) ⊕ ℕ → ℕ
  | .inl (l, r) => max l r
  | .inr k => k

theorem bnd_foldl (N : ℕ) : ∀ (L : List Bool) (s : (ℕ × ℕ) ⊕ ℕ), bnd s ≤ N →
    bnd (L.foldl step s) ≤ N
  | [], _, h => h
  | b :: L, s, h => by
    refine bnd_foldl N L _ ?_
    rcases s with ⟨l, r⟩ | k
    · cases b <;> simp only [step] <;> split_ifs <;> simp [bnd] at h ⊢ <;> omega
    · exact h

theorem remaining_le (N : ℕ) (ω : Fin (2 * N + 1) → Bool) : remaining N ω ≤ N := by
  have := bnd_foldl N (List.ofFn ω) (.inl (N, N)) (by simp [bnd])
  unfold remaining
  split
  · next k hk => rw [hk] at this; exact this
  · exact Nat.zero_le _

theorem remaining_eq_iff (N k : ℕ) (ω : Fin (2 * N + 1) → Bool) :
    remaining N ω = k ↔ (List.ofFn ω).foldl step (.inl (N, N)) = .inr k := by
  obtain ⟨j, hj⟩ := foldl_isInr (List.ofFn ω) N N (by simp; omega)
  unfold remaining
  rw [hj]
  simp

theorem card_remaining_eq (N k : ℕ) (hk : k ≤ N) :
    #{ω : Fin (2 * N + 1) → Bool | remaining N ω = k} = 2 * (2 * N - k).choose N * 2 ^ k := by
  have h1 : #{ω : Fin (2 * N + 1) → Bool | remaining N ω = k} =
      cnt (.inl (N, N)) (2 * N + 1) k := by
    unfold cnt
    congr 1
    ext ω
    simp [remaining_eq_iff]
  rw [h1, show 2 * N + 1 = N + N + 1 + 0 by omega, cnt_inl, cntFormula, if_pos hk,
    show N + N - k = 2 * N - k by omega]
  ring

theorem scottish_book_193.variants.distribution (N k : ℕ) (hk : k ≤ N) :
    (#{ω : Fin (2 * N + 1) → Bool | remaining N ω = k} : ℚ) / 2 ^ (2 * N + 1) =
      (2 * N - k).choose N / 2 ^ (2 * N - k) := by
  rw [card_remaining_eq N k hk, show 2 * N + 1 = (2 * N - k) + (k + 1) by omega, pow_add]
  push_cast
  field_simp
  ring

/-- The count of `remaining ≤ m` as a sum of the exact counts. -/
theorem card_remaining_le (N m : ℕ) (hm : m ≤ N) :
    #{ω : Fin (2 * N + 1) → Bool | remaining N ω ≤ m} =
      ∑ k ∈ range (m + 1), 2 * (2 * N - k).choose N * 2 ^ k := by
  rw [card_eq_sum_card_fiberwise (f := remaining N) (t := range (m + 1))
    (fun ω hω ↦ by simp at hω ⊢; omega)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← card_remaining_eq N k (by simp at hk; omega), filter_filter]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h ↦ h.2
  · intro h; exact ⟨by simp at hk; omega, h⟩

/-- The sum of `remaining` over all runs as a weighted sum of the exact counts. -/
theorem sum_remaining (N : ℕ) :
    ∑ ω : Fin (2 * N + 1) → Bool, remaining N ω =
      ∑ k ∈ range (N + 1), k * (2 * (2 * N - k).choose N * 2 ^ k) := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (N + 1)) (g := remaining N)
    (fun ω _ ↦ by simpa [Nat.lt_succ_iff] using remaining_le N ω)]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← card_remaining_eq N k (by simp at hk; omega), sum_congr rfl
    (g := fun _ ↦ k) (fun ω hω ↦ (mem_filter.1 hω).2), sum_const, smul_eq_mul, mul_comm]

theorem scottish_book_193.variants.fifty :
    let P : ℕ → ℚ := fun m ↦ (#{ω : Fin (2 * 50 + 1) → Bool | remaining 50 ω ≤ m} : ℚ) / 2 ^ 101
    let E : ℚ := (∑ ω : Fin (2 * 50 + 1) → Bool, (remaining 50 ω : ℚ)) / 2 ^ 101
    13 / 2 ≤ E ∧ E < 15 / 2 ∧ P 5 < 1 / 2 ∧ 1 / 2 ≤ P 6 := by
  intro P E
  have hE : E = ((∑ k ∈ range 51, k * (2 * (100 - k).choose 50 * 2 ^ k) : ℕ) : ℚ) / 2 ^ 101 := by
    simp only [E]
    rw [← sum_remaining 50]
    push_cast
    rfl
  have hP : ∀ m ≤ 50, P m = ((∑ k ∈ range (m + 1), 2 * (100 - k).choose 50 * 2 ^ k : ℕ) : ℚ) /
      2 ^ 101 := fun m hm ↦ by
    simp only [P]
    rw [card_remaining_le 50 m hm]
  have s1 : 13 * 2 ^ 100 ≤ ∑ k ∈ range 51, k * (2 * (100 - k).choose 50 * 2 ^ k) := by decide
  have s2 : ∑ k ∈ range 51, k * (2 * (100 - k).choose 50 * 2 ^ k) < 15 * 2 ^ 100 := by decide
  have s5 : 2 * ∑ k ∈ range 6, 2 * (100 - k).choose 50 * 2 ^ k < 2 ^ 101 := by decide
  have s6 : 2 ^ 101 ≤ 2 * ∑ k ∈ range 7, 2 * (100 - k).choose 50 * 2 ^ k := by decide
  rw [hP 5 (by norm_num), hP 6 (by norm_num), hE]
  generalize (∑ k ∈ range 51, k * (2 * (100 - k).choose 50 * 2 ^ k)) = S at s1 s2 ⊢
  generalize (∑ k ∈ range 6, 2 * (100 - k).choose 50 * 2 ^ k) = T5 at s5 ⊢
  generalize (∑ k ∈ range 7, 2 * (100 - k).choose 50 * 2 ^ k) = T6 at s6 ⊢
  have c1 := (Nat.cast_le (α := ℚ)).2 s1
  have c2 := (Nat.cast_lt (α := ℚ)).2 s2
  have c5 := (Nat.cast_lt (α := ℚ)).2 s5
  have c6 := (Nat.cast_le (α := ℚ)).2 s6
  push_cast at c1 c2 c5 c6
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [div_lt_iff₀ (by positivity)]; linarith
  · rw [le_div_iff₀ (by positivity)]; linarith

end Funktor.ScottishBook193
