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
import FormalConjectures.ScottishBook.«92»

/-!
# Scottish Book Problem 92: two monotone weightings with different limits

Proof of `ScottishBook92.scottish_book_92`. Mazur's addendum (Mauldin, 2nd ed. 2015,
p. 176) states the result without proof; the construction is ours. Index by `K = k + 2` and cut
`K ≥ 2` into dyadic blocks `[2^m, 2^(m+1))`, `m ≥ 1`. The weight `ε` is `2^(-m)` on block `m`
(each block has weight `1`), `s` is `1` on the first half of each block and `0` on the second,
and `ε'` equals `ε` on first halves and `ε / 2` on second halves. Both weights are positive,
nonincreasing and not summable. With `P = Σ ε` and `Q = Σ ε s` over `[0, n]` we have
`|Q - P / 2| ≤ 1/2` (exact values at block ends, monotonicity in between) and `P → ∞`, so the
`ε`-means tend to `1/2`; since `ε' s = ε s` and `Σ ε' = (P + Q) / 2`, the `ε'`-means
`2Q / (P + Q)` tend to `2/3`.
-/

open ScottishBook92

namespace Funktor.ScottishBook92

open Finset Filter Topology

/-- The weight `2^(-m)` on the dyadic block `[2^m, 2^(m+1))`, where `m = Nat.log 2 K`
(only `K ≥ 2` is used). -/
noncomputable def e (K : ℕ) : ℝ := 1 / 2 ^ Nat.log 2 K

/-- `1` on the first half of each dyadic block, `0` on the second half (only `K ≥ 2` is used). -/
noncomputable def t (K : ℕ) : ℝ := if 2 * K < 3 * 2 ^ Nat.log 2 K then 1 else 0

lemma e_pos (K : ℕ) : 0 < e K := by
  unfold e
  positivity

lemma t_eq (K : ℕ) : t K = 0 ∨ t K = 1 := by
  unfold t
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma t_nonneg (K : ℕ) : 0 ≤ t K := by rcases t_eq K with h | h <;> simp [h]

lemma t_le_one (K : ℕ) : t K ≤ 1 := by rcases t_eq K with h | h <;> simp [h]

lemma block_e (j : ℕ) : ∑ K ∈ Ico (2 ^ (j + 1)) (2 ^ (j + 1 + 1)), e K = 1 := by
  have hA : ∀ K ∈ Ico (2 ^ (j + 1)) (2 ^ (j + 1 + 1)), e K = 1 / 2 ^ (j + 1) := by
    intro K hK
    rw [mem_Ico] at hK
    rw [e, Nat.log_eq_of_pow_le_of_lt_pow hK.1 hK.2]
  have hp : 2 ^ (j + 1 + 1) = 2 ^ (j + 1) * 2 := pow_succ 2 (j + 1)
  rw [sum_congr rfl hA, sum_const, Nat.card_Ico, nsmul_eq_mul,
    show 2 ^ (j + 1 + 1) - 2 ^ (j + 1) = 2 ^ (j + 1) by omega]
  push_cast
  rw [mul_one_div_cancel (by positivity)]

lemma block_et (j : ℕ) : ∑ K ∈ Ico (2 ^ (j + 1)) (2 ^ (j + 1 + 1)), e K * t K = 1 / 2 := by
  have hp : 2 ^ (j + 1) = 2 ^ j * 2 := pow_succ 2 j
  have hp2 : 2 ^ (j + 1 + 1) = 2 ^ j * 4 := by ring
  rw [← sum_Ico_consecutive _ (show 2 ^ (j + 1) ≤ 3 * 2 ^ j by omega)
    (show 3 * 2 ^ j ≤ 2 ^ (j + 1 + 1) by omega)]
  have hA : ∀ K ∈ Ico (2 ^ (j + 1)) (3 * 2 ^ j), e K * t K = 1 / 2 ^ (j + 1) := by
    intro K hK
    rw [mem_Ico] at hK
    have hl : Nat.log 2 K = j + 1 := Nat.log_eq_of_pow_le_of_lt_pow hK.1 (by omega)
    rw [e, t, hl, if_pos (by omega), mul_one]
  have hB : ∀ K ∈ Ico (3 * 2 ^ j) (2 ^ (j + 1 + 1)), e K * t K = 0 := by
    intro K hK
    rw [mem_Ico] at hK
    have hl : Nat.log 2 K = j + 1 := Nat.log_eq_of_pow_le_of_lt_pow (by omega) hK.2
    rw [t, hl, if_neg (by omega), mul_zero]
  rw [sum_congr rfl hA, sum_congr rfl hB, sum_const, sum_const_zero, Nat.card_Ico, nsmul_eq_mul,
    add_zero, show 3 * 2 ^ j - 2 ^ (j + 1) = 2 ^ j by omega]
  push_cast
  rw [pow_succ]
  field_simp

lemma partial_sums (j : ℕ) : ∑ K ∈ Ico 2 (2 ^ (j + 1)), e K = j ∧
    ∑ K ∈ Ico 2 (2 ^ (j + 1)), e K * t K = j / 2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : 2 ≤ 2 ^ (j + 1) := Nat.le_self_pow (Nat.succ_ne_zero j) 2
    have h2 : 2 ^ (j + 1) ≤ 2 ^ (j + 1 + 1) := Nat.pow_le_pow_right two_pos (by omega)
    rw [← sum_Ico_consecutive _ h1 h2, ← sum_Ico_consecutive _ h1 h2, ih.1, ih.2, block_e,
      block_et]
    push_cast
    constructor <;> ring

lemma sum_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ k ∈ range (n + 1), f (k + 2) = ∑ K ∈ Ico 2 (n + 3), f K := by
  rw [sum_Ico_eq_sum_range, show n + 3 - 2 = n + 1 by omega]
  exact sum_congr rfl fun k _ ↦ by rw [add_comm]

/-- Partial sums `Σ_{k ≤ n} e (k + 2)` of the weights. -/
noncomputable def P (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), e (k + 2)

/-- Partial sums `Σ_{k ≤ n} e (k + 2) * t (k + 2)` of the weighted sequence. -/
noncomputable def Q (n : ℕ) : ℝ := ∑ k ∈ range (n + 1), e (k + 2) * t (k + 2)

lemma P_eq (n : ℕ) : P n = ∑ K ∈ Ico 2 (n + 3), e K := sum_shift e n

lemma Q_eq (n : ℕ) : Q n = ∑ K ∈ Ico 2 (n + 3), e K * t K :=
  sum_shift (fun K ↦ e K * t K) n

lemma disc (n : ℕ) : |Q n - P n / 2| ≤ 1 / 2 := by
  set N := n + 3 with hN
  obtain ⟨j, hj⟩ : ∃ j, Nat.log 2 N = j + 1 :=
    ⟨Nat.log 2 N - 1, by have := Nat.log_pos one_lt_two (show 2 ≤ N by omega); omega⟩
  have h1 : 2 ^ (j + 1) ≤ N := hj ▸ Nat.pow_log_le_self 2 (by omega)
  have h2 : N ≤ 2 ^ (j + 1 + 1) := by
    have := Nat.lt_pow_succ_log_self one_lt_two N
    rw [hj] at this
    exact this.le
  have hsub1 : Ico 2 (2 ^ (j + 1)) ⊆ Ico 2 N := Ico_subset_Ico le_rfl h1
  have hsub2 : Ico 2 N ⊆ Ico 2 (2 ^ (j + 1 + 1)) := Ico_subset_Ico le_rfl h2
  obtain ⟨a1, b1⟩ := partial_sums j
  obtain ⟨a2, b2⟩ := partial_sums (j + 1)
  have he1 := sum_le_sum_of_subset_of_nonneg hsub1 (fun K _ _ ↦ (e_pos K).le)
  have he2 := sum_le_sum_of_subset_of_nonneg hsub2 (fun K _ _ ↦ (e_pos K).le)
  have ht1 := sum_le_sum_of_subset_of_nonneg hsub1
    (fun K _ _ ↦ mul_nonneg (e_pos K).le (t_nonneg K))
  have ht2 := sum_le_sum_of_subset_of_nonneg hsub2
    (fun K _ _ ↦ mul_nonneg (e_pos K).le (t_nonneg K))
  rw [a1] at he1
  rw [a2] at he2
  rw [b1] at ht1
  rw [b2] at ht2
  rw [P_eq, Q_eq, ← hN]
  push_cast at he2 ht2
  rw [abs_le]
  constructor <;> linarith

lemma P_pos (n : ℕ) : 0 < P n := sum_pos (fun k _ ↦ e_pos _) ⟨0, by simp⟩

lemma tendsto_P : Tendsto P atTop atTop := by
  refine tendsto_atTop_atTop_of_monotone (fun a b hab ↦ ?_) fun b ↦ ?_
  · rw [P_eq, P_eq]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
      (fun K _ _ ↦ (e_pos K).le)
  · obtain ⟨j, hj⟩ := exists_nat_ge b
    refine ⟨2 ^ (j + 1), hj.trans ?_⟩
    rw [P_eq, ← (partial_sums j).1]
    exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico le_rfl (by omega))
      (fun K _ _ ↦ (e_pos K).le)

lemma tendsto_QP : Tendsto (fun n ↦ Q n / P n) atTop (𝓝 (1 / 2)) := by
  have h0 : Tendsto (fun n ↦ (Q n - P n / 2) / P n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      ((tendsto_const_nhds (x := (1 / 2 : ℝ))).div_atTop tendsto_P)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (P_pos n)]
    exact div_le_div_of_nonneg_right (disc n) (P_pos n).le
  have h1 := (tendsto_const_nhds (x := (1 / 2 : ℝ))).add h0
  rw [add_zero] at h1
  refine h1.congr fun n ↦ ?_
  have := (P_pos n).ne'
  field_simp
  ring

lemma e_le_of_log_lt {K K' : ℕ} (h : Nat.log 2 K < Nat.log 2 K') : e K' ≤ e K / 2 := by
  unfold e
  rw [div_div, ← pow_succ]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ one_le_two h)

lemma antitone_e : Antitone fun k ↦ e (k + 2) := fun a b hab ↦ by
  unfold e
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ one_le_two (Nat.log_mono_right (by omega)))

lemma antitone_e' : Antitone fun k ↦ e (k + 2) * (1 + t (k + 2)) / 2 := fun a b hab ↦ by
  simp only
  rcases (Nat.log_mono_right (b := 2) (show a + 2 ≤ b + 2 by omega)).lt_or_eq with hlt | heq
  · have := e_le_of_log_lt hlt
    have := e_pos (b + 2)
    have := e_pos (a + 2)
    nlinarith [t_nonneg (a + 2), t_le_one (b + 2)]
  · have he : e (b + 2) = e (a + 2) := by unfold e; rw [heq]
    rw [he]
    rcases t_eq (b + 2) with h | h
    · rw [h]
      nlinarith [t_nonneg (a + 2), e_pos (a + 2)]
    · have ha : t (a + 2) = 1 := by
        unfold t at h ⊢
        rw [heq]
        split_ifs at h with hb
        · rw [if_pos (by omega)]
        · norm_num at h
      rw [h, ha]

lemma not_summable_e : ¬ Summable fun k ↦ e (k + 2) := by
  intro hs
  obtain ⟨n, hn⟩ := (tendsto_P.eventually_gt_atTop (∑' k, e (k + 2))).exists
  exact absurd (hs.sum_le_tsum (range (n + 1)) fun k _ ↦ (e_pos _).le) (not_le.2 hn)

theorem scottish_book_92 : type_of% ScottishBook92.scottish_book_92 := by
  refine ⟨fun k ↦ t (k + 2), fun k ↦ e (k + 2), fun k ↦ e (k + 2) * (1 + t (k + 2)) / 2,
    1 / 2, 2 / 3, fun n ↦ t_eq _, ⟨fun n ↦ e_pos _, antitone_e, not_summable_e⟩,
    ⟨fun n ↦ by have := e_pos (n + 2); have := t_nonneg (n + 2); positivity, antitone_e',
      fun hs ↦ not_summable_e (Summable.of_nonneg_of_le (fun k ↦ (e_pos _).le) (fun k ↦ ?_)
        (hs.mul_left 2))⟩, tendsto_QP, ?_, by norm_num⟩
  · have := e_pos (k + 2)
    nlinarith [t_nonneg (k + 2)]
  · have hlim := (tendsto_QP.const_mul 2).div (tendsto_const_nhds.add tendsto_QP)
      (by norm_num : (1 : ℝ) + 1 / 2 ≠ 0)
    have hval : 2 * (1 / 2 : ℝ) / (1 + 1 / 2) = 2 / 3 := by norm_num
    rw [hval] at hlim
    refine hlim.congr fun n ↦ ?_
    have hP := P_pos n
    have hQ : 0 ≤ Q n := sum_nonneg fun k _ ↦ mul_nonneg (e_pos _).le (t_nonneg _)
    have hnum : ∑ k ∈ range (n + 1), e (k + 2) * (1 + t (k + 2)) / 2 * t (k + 2) = Q n :=
      sum_congr rfl fun k _ ↦ by rcases t_eq (k + 2) with h | h <;> rw [h] <;> ring
    have hden : ∑ k ∈ range (n + 1), e (k + 2) * (1 + t (k + 2)) / 2 = (P n + Q n) / 2 := by
      rw [P, Q, ← sum_add_distrib, sum_div]
      exact sum_congr rfl fun k _ ↦ by ring
    show 2 * (Q n / P n) / (1 + Q n / P n) = (∑ k ∈ range (n + 1), _) / ∑ k ∈ range (n + 1), _
    rw [hnum, hden]
    field_simp

end Funktor.ScottishBook92
