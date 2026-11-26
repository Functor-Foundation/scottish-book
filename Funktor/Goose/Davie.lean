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
import Funktor.Goose.Counting
import Funktor.Goose.Characters

/-!
# Davie's random choices (steps D3 and D4 of `Funktor/Goose/PLAN.md`)

* `exists_partition` (D3): a choice `aₙ : V n → ZMod 3` of one character `σⁿ_S = pair (aₙ S, S)`
  in each triple `{pair (b, S) : b ∈ ZMod 3}` such that all nontrivial character sums over the
  chosen characters are at most `2μₙ`, `μₙ = √(2ⁿ⁺¹(2n+3))`.
* `exists_signs` (D4): signs `εₙ₊₁ : V (n+1) → ZMod 2` making the mixed sums
  `∑_{S'} conj σⁿ⁺¹_{S'}(g) τⁿ_{S'}(h) (-1)^{ε S'}` at most `2μₙ₊₁`.

Both follow from the counting lemma `exists_good_choice`.
-/

namespace Funktor.Goose

open Finset ComplexConjugate Real

noncomputable section

/-- The threshold `μₙ = √(2ⁿ⁺¹ (2n + 3))`. -/
def mu (n : ℕ) : ℝ := Real.sqrt (2 ^ (n + 1) * (2 * n + 3))

lemma mu_nonneg (n : ℕ) : 0 ≤ mu n := Real.sqrt_nonneg _

lemma mu_sq (n : ℕ) : mu n ^ 2 = 2 ^ (n + 1) * (2 * n + 3) :=
  Real.sq_sqrt (by positivity)

lemma card_V (n : ℕ) : Fintype.card (V n) = 2 ^ n := by
  simp [V, ZMod.card]

lemma exp_two_gt_four : 4 < exp 2 := by
  have h := Real.exp_one_gt_d9
  have : exp 2 = exp 1 * exp 1 := by rw [← Real.exp_add]; norm_num
  rw [this]; nlinarith

lemma exp_three_gt : 18 < exp 3 := by
  have h := Real.exp_one_gt_d9
  have : exp 3 = exp 1 * exp 1 * exp 1 := by rw [← Real.exp_add, ← Real.exp_add]; norm_num
  rw [this]
  have h1 : (2.7 : ℝ) < exp 1 := by linarith
  have h2 : (2.7 : ℝ) * 2.7 < exp 1 * exp 1 := by nlinarith
  nlinarith

lemma four_pow_lt_exp (n : ℕ) : (4 : ℝ) ^ n ≤ exp (2 * n) := by
  rw [show (2 : ℝ) * n = n * 2 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) exp_two_gt_four.le n

/-- `4 · 2ⁿ < e^{2n+3}`. -/
lemma partition_bound (n : ℕ) : 4 * (2 : ℝ) ^ n < exp (2 * n + 3) := by
  rw [Real.exp_add]
  have h1 : (2 : ℝ) ^ n ≤ 4 ^ n := pow_le_pow_left₀ (by norm_num) (by norm_num) n
  have h2 := four_pow_lt_exp n
  have h3 := exp_three_gt
  have h4 : (0 : ℝ) < 2 ^ n := by positivity
  nlinarith

/-- `72 · 4ⁿ < e^{2n+5}`. -/
lemma signs_bound (n : ℕ) : 72 * (4 : ℝ) ^ n < exp (2 * n + 5) := by
  rw [show (2 : ℝ) * n + 5 = 2 * n + 3 + 2 by ring, Real.exp_add, Real.exp_add]
  have h2 := four_pow_lt_exp n
  have h3 := exp_three_gt
  have h4 := exp_two_gt_four
  have h5 : (0 : ℝ) < 4 ^ n := by positivity
  have h6 : (18 : ℝ) * 4 < exp 3 * exp 2 := mul_lt_mul'' h3 h4 (by norm_num) (by norm_num)
  have h7 : (4 : ℝ) ^ n * (exp 3 * exp 2) ≤ exp (2 * n) * (exp 3 * exp 2) :=
    mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith

lemma sum_e3_zero : ∑ r : ZMod 3, e3 r = 0 := by
  simpa using sum_e3 1

lemma sum_e2_zero : ∑ r : ZMod 2, e2 r = 0 := by
  simpa using sum_e2 1

lemma norm_e3 (r : ZMod 3) : ‖e3 r‖ = 1 := norm_stdAddChar r

lemma norm_e2 (r : ZMod 2) : ‖e2 r‖ = 1 := norm_stdAddChar r

lemma norm_prod_e2 {n : ℕ} (S h : V n) : ‖∏ i, e2 (S i * h i)‖ = 1 := by
  rw [norm_prod]; simp

/-- **D3: partition of the characters.** -/
theorem exists_partition (n : ℕ) : ∃ a : V n → ZMod 3, ∀ h : V n,
    ‖∑ S : V n, (∏ i, e2 (S i * h i)) * e3 (a S)‖ ≤ 2 * mu n := by
  refine exists_good_choice (K := V n) (R := ZMod 3) (σ := V n) (by simp)
    (fun h S ↦ ∏ i, e2 (S i * h i)) (fun h S ↦ (norm_prod_e2 S h).le) e3 (fun r ↦ (norm_e3 r).le)
    sum_e3_zero (mu n) (mu_nonneg n) ?_
  have key : mu n ^ 2 / (2 * (Fintype.card (V n) : ℝ)) = 2 * n + 3 := by
    rw [mu_sq, card_V]; push_cast; rw [pow_succ]; field_simp
  rw [neg_div, key, card_V]
  have hb := partition_bound n
  have he : 0 < exp (2 * (n : ℝ) + 3) := exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one he]
  push_cast
  linarith

/-! ### Indexing the characters -/

/-- `ZMod 2 → ZMod 3`, `0 ↦ 0`, `1 ↦ 1`. -/
def bit (b : ZMod 2) : ZMod 3 := (b.val : ZMod 3)

/-- Index of `σⁿ_S`. -/
def sigIdx {n : ℕ} (a : V n → ZMod 3) (S : V n) : G n := (a S, S)

/-- Index of `τⁿ_{S'}`: the two characters of the triple of `tail S'` other than `σ`. -/
def tauIdx {n : ℕ} (a : V n → ZMod 3) (S' : V (n + 1)) : G n :=
  (a (Fin.tail S') + 1 + bit (S' 0), Fin.tail S')

/-- **D4: signs.** -/
theorem exists_signs (n : ℕ) (a : V n → ZMod 3) (a' : V (n + 1) → ZMod 3) :
    ∃ ε : V (n + 1) → ZMod 2, ∀ (g : G (n + 1)) (h : G n),
      ‖∑ S' : V (n + 1), (conj (pair (sigIdx a' S') g) * pair (tauIdx a S') h) * e2 (ε S')‖ ≤
        2 * mu (n + 1) := by
  have := exists_good_choice (K := G (n + 1) × G n) (R := ZMod 2) (σ := V (n + 1))
    (by simp) (fun gh S' ↦ conj (pair (sigIdx a' S') gh.1) * pair (tauIdx a S') gh.2)
    (fun gh S' ↦ by rw [norm_mul, Complex.norm_conj, norm_pair, norm_pair, one_mul])
    e2 (fun r ↦ (norm_e2 r).le) sum_e2_zero (mu (n + 1)) (mu_nonneg _) ?_
  · obtain ⟨ε, hε⟩ := this
    exact ⟨ε, fun g h ↦ hε (g, h)⟩
  have key : mu (n + 1) ^ 2 / (2 * (Fintype.card (V (n + 1)) : ℝ)) = 2 * n + 5 := by
    rw [mu_sq, card_V]; push_cast; rw [pow_succ]; field_simp; ring
  rw [neg_div, key, Fintype.card_prod, card_G, card_G]
  have hb := signs_bound n
  have he : 0 < exp (2 * (n : ℝ) + 5) := exp_pos _
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one he]
  have : (4 : ℝ) * ((3 * 2 ^ (n + 1) * (3 * 2 ^ n) : ℕ) : ℝ) = 72 * 4 ^ n := by
    push_cast; rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring
  rw [this]
  exact hb

end

end Funktor.Goose
