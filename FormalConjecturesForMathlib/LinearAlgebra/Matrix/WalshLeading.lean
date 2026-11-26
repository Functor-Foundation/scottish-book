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

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.Data.Nat.Log

/-!
# Leading blocks of the Walsh–Sylvester matrix and the Clements–Lindström bound

The infinite matrix `(Nat.walshSign i j)`, with `walshSign i j = (-1) ^ popcount (i &&& j)`
(defined here by recursion on binary digits), restricted to `i, j < 2 ^ k` is the
Sylvester–Hadamard matrix of order `2 ^ k` in the natural order of indices. Its leading `n × n`
blocks `Matrix.walshLeading n R` satisfy, for `M = 2 ^ k` and `j ≤ M`,

  `det (walshLeading (M + j)) = det (walshLeading M) * (-2) ^ j * det (walshLeading j)`,

because the block `[[H, B], [C, D]]` has `D = -walshLeading j` and Schur complement
`D - C H⁻¹ B = -2 • walshLeading j` (here `H⁻¹ = Hᵀ / M`). Together with `det H ^ 2 = M ^ M` and
Gibbs' inequality for the weights `(3/4, 1/4)` this gives the lower bound of Clements and
Lindström (Proc. Amer. Math. Soc. 16 (1965)): `(3n) ^ n < 4 ^ n * det (walshLeading n) ^ 2`, i.e.
the largest `±1` determinant of order `n` exceeds `(3n/4) ^ (n/2)`.

## Main declarations

* `Nat.walshSign`, `Nat.walshSign_two_pow_add`, `Nat.sum_walshSign_mul`, `Nat.walshSign_comm`,
  `Nat.sum_walshSign_mul_left`.
* `Nat.div_two_pow_lt_two`, `Nat.one_add_neg_one_pow_add_of_lt_two`: the leading binary digit and
  the factor `1 + (-1) ^ (a + b)` in the induction step of `Nat.sum_walshSign_mul`.
* `Matrix.walshLeading`, `Matrix.walshLeading_mul_transpose`: `H Hᵀ = 2 ^ k • 1` at order `2 ^ k`.
* `Matrix.walshLeading_mul_inv_smul_transpose`, `Matrix.neg_walshLeading_sub_schur`: the right
  inverse `(2 ^ k)⁻¹ • Hᵀ` and the Schur complement `-2 • walshLeading j`.
* `Matrix.det_walshLeading_add`: the determinant recursion above.
* `Nat.three_pow_mul_pow_le`: `3 ^ M (M + j) ^ (M + j) ≤ 4 ^ (M + j) M ^ M j ^ j`.
* `Nat.exists_eq_two_pow_add_of_one_lt`, `Int.three_mul_add_pow_lt_four_pow_mul`,
  `Matrix.det_walshLeading_two_pow_add_sq`: the steps of the induction below.
* `Matrix.three_mul_pow_lt_four_pow_mul_det_walshLeading_sq`: the Clements–Lindström bound.
-/

@[expose] public section

open Finset

namespace Nat

/-- The Walsh sign `(-1) ^ popcount (i &&& j)`, defined by recursion on the binary digits. -/
def walshSign (i j : ℕ) : ℤ :=
  if i = 0 then 1 else (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * walshSign (i / 2) (j / 2)
termination_by i
decreasing_by omega

theorem walshSign_zero_left (j : ℕ) : walshSign 0 j = 1 := by
  rw [walshSign]; simp

theorem walshSign_eq (i j : ℕ) :
    walshSign i j = (if i % 2 = 1 ∧ j % 2 = 1 then -1 else 1) * walshSign (i / 2) (j / 2) := by
  rcases eq_or_ne i 0 with rfl | hi
  · simp [walshSign_zero_left]
  · rw [walshSign, if_neg hi]

theorem walshSign_eq_one_or (i j : ℕ) : walshSign i j = 1 ∨ walshSign i j = -1 := by
  induction i using Nat.strong_induction_on generalizing j with
  | _ i ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · simp [walshSign_zero_left]
    · rw [walshSign_eq]
      rcases ih (i / 2) (by omega) (j / 2) with h | h <;> rw [h] <;> split_ifs <;> simp

theorem walshSign_two_pow_add (k : ℕ) :
    ∀ i c, i < 2 ^ k → c < 2 ^ k →
      walshSign (2 ^ k + i) c = walshSign i c ∧ walshSign i (2 ^ k + c) = walshSign i c ∧
        walshSign (2 ^ k + i) (2 ^ k + c) = -walshSign i c := by
  induction k with
  | zero =>
    intro i c hi hc
    simp only [pow_zero, Nat.lt_one_iff] at hi hc
    subst hi hc
    refine ⟨?_, ?_, ?_⟩ <;> rw [walshSign_eq] <;> simp [walshSign_zero_left]
  | succ k ih =>
    intro i c hi hc
    have hi' : i / 2 < 2 ^ k := by rw [pow_succ] at hi; omega
    have hc' : c / 2 < 2 ^ k := by rw [pow_succ] at hc; omega
    obtain ⟨h1, h2, h3⟩ := ih (i / 2) (c / 2) hi' hc'
    have e1 : (2 ^ (k + 1) + i) % 2 = i % 2 := by rw [pow_succ]; omega
    have e2 : (2 ^ (k + 1) + i) / 2 = 2 ^ k + i / 2 := by rw [pow_succ]; omega
    have e3 : (2 ^ (k + 1) + c) % 2 = c % 2 := by rw [pow_succ]; omega
    have e4 : (2 ^ (k + 1) + c) / 2 = 2 ^ k + c / 2 := by rw [pow_succ]; omega
    refine ⟨?_, ?_, ?_⟩
    · rw [walshSign_eq, e1, e2, h1, ← walshSign_eq]
    · rw [walshSign_eq, e3, e4, h2, ← walshSign_eq]
    · rw [walshSign_eq, e1, e2, e3, e4, h3, walshSign_eq i c, mul_neg]

/-- On the columns `c < 2 ^ k` and `2 ^ k + c`, a row `x < 2 ^ (k + 1)` of the Walsh–Sylvester
matrix is the row `x % 2 ^ k`, on the second block with the sign `(-1) ^ (x / 2 ^ k)`. -/
theorem walshSign_mod_two_pow {k x c : ℕ} (hx : x < 2 ^ (k + 1)) (hc : c < 2 ^ k) :
    walshSign x c = walshSign (x % 2 ^ k) c ∧
      walshSign x (2 ^ k + c) = (-1) ^ (x / 2 ^ k) * walshSign (x % 2 ^ k) c := by
  rcases lt_or_ge x (2 ^ k) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h, pow_zero, one_mul]
    exact ⟨rfl, (walshSign_two_pow_add k x c h hc).2.1⟩
  · obtain ⟨x', rfl⟩ := Nat.exists_eq_add_of_le h
    have hx' : x' < 2 ^ k := by rw [pow_succ] at hx; omega
    have hdiv : (2 ^ k + x') / 2 ^ k = 1 := by
      rw [Nat.add_comm, Nat.add_div_right _ (by positivity), Nat.div_eq_of_lt hx']
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt hx', hdiv, pow_one, neg_one_mul]
    exact ⟨(walshSign_two_pow_add k x' c hx' hc).1, (walshSign_two_pow_add k x' c hx' hc).2.2⟩

/-- The inner product of two rows of the Walsh–Sylvester matrix of order `2 ^ (k + 1)` through the
rows of order `2 ^ k`. -/
theorem sum_range_two_pow_succ_walshSign_mul {k r s : ℕ} (hr : r < 2 ^ (k + 1))
    (hs : s < 2 ^ (k + 1)) :
    ∑ c ∈ range (2 ^ (k + 1)), walshSign r c * walshSign s c =
      (1 + (-1) ^ (r / 2 ^ k + s / 2 ^ k)) *
        ∑ c ∈ range (2 ^ k), walshSign (r % 2 ^ k) c * walshSign (s % 2 ^ k) c := by
  rw [pow_succ, mul_two, sum_range_add, add_mul, one_mul, mul_sum]
  congr 1
  · refine sum_congr rfl fun c hc ↦ ?_
    obtain ⟨hr1, -⟩ := walshSign_mod_two_pow hr (mem_range.1 hc)
    obtain ⟨hs1, -⟩ := walshSign_mod_two_pow hs (mem_range.1 hc)
    rw [hr1, hs1]
  · refine sum_congr rfl fun c hc ↦ ?_
    obtain ⟨-, hr2⟩ := walshSign_mod_two_pow hr (mem_range.1 hc)
    obtain ⟨-, hs2⟩ := walshSign_mod_two_pow hs (mem_range.1 hc)
    rw [hr2, hs2, pow_add]
    ring

/-- The leading binary digit: if `r < 2 ^ (k + 1)`, then `r / 2 ^ k < 2`. -/
theorem div_two_pow_lt_two {k r : ℕ} (hr : r < 2 ^ (k + 1)) : r / 2 ^ k < 2 :=
  Nat.div_lt_of_lt_mul (by rwa [← pow_succ])

/-- For binary digits `a, b < 2`, `1 + (-1) ^ (a + b)` is `2` if `a = b` and `0` otherwise. -/
theorem one_add_neg_one_pow_add_of_lt_two {R : Type*} [Ring R] {a b : ℕ} (ha : a < 2)
    (hb : b < 2) : 1 + (-1 : R) ^ (a + b) = if a = b then 2 else 0 := by
  rcases (by omega : a = 0 ∨ a = 1) with rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl <;> simp [one_add_one_eq_two]

/-- Orthogonality of the rows of the Walsh–Sylvester matrix of order `2 ^ k`. -/
theorem sum_walshSign_mul (k : ℕ) :
    ∀ r s, r < 2 ^ k → s < 2 ^ k →
      ∑ c ∈ range (2 ^ k), walshSign r c * walshSign s c = if r = s then (2 : ℤ) ^ k else 0 := by
  induction k with
  | zero =>
    intro r s hr hs
    simp only [pow_zero, Nat.lt_one_iff] at hr hs
    subst hr hs
    simp [walshSign_zero_left]
  | succ k ih =>
    intro r s hr hs
    have hM : 0 < 2 ^ k := by positivity
    rw [sum_range_two_pow_succ_walshSign_mul hr hs, ih _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM),
      one_add_neg_one_pow_add_of_lt_two (div_two_pow_lt_two hr) (div_two_pow_lt_two hs),
      ite_zero_mul_ite_zero]
    simp only [Nat.ext_div_mod_iff (2 ^ k) r s, pow_succ, mul_comm]

/-- The Walsh sign is symmetric. -/
theorem walshSign_comm : ∀ i j : ℕ, walshSign i j = walshSign j i := by
  intro i j
  induction h : i + j using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    rcases eq_or_ne i 0 with rfl | hi
    · rw [walshSign_zero_left]
      rcases eq_or_ne j 0 with rfl | hj
      · rw [walshSign_zero_left]
      · rw [walshSign_eq j 0, ← ih (j / 2) (by omega) 0 (j / 2) (by simp), walshSign_zero_left]
        simp
    · rw [walshSign_eq i j, walshSign_eq j i, ih (i / 2 + j / 2) (by omega) (i / 2) (j / 2) rfl]
      congr 1
      by_cases h1 : i % 2 = 1 <;> by_cases h2 : j % 2 = 1 <;> simp [h1, h2]

/-- Orthogonality of the columns of the Walsh–Sylvester matrix of order `2 ^ k`. -/
theorem sum_walshSign_mul_left (k : ℕ) (r s : ℕ) (hr : r < 2 ^ k) (hs : s < 2 ^ k) :
    ∑ c ∈ range (2 ^ k), walshSign c r * walshSign c s = if r = s then (2 : ℤ) ^ k else 0 := by
  simp_rw [walshSign_comm _ r, walshSign_comm _ s]
  exact sum_walshSign_mul k r s hr hs

end Nat

namespace Matrix

/-- The leading `n × n` block of the infinite Walsh–Sylvester matrix `(walshSign i j)`. -/
def walshLeading (n : ℕ) (R : Type*) [Ring R] : Matrix (Fin n) (Fin n) R :=
  of fun r c ↦ (Nat.walshSign r c : R)

variable {K : Type*} [Field K] [CharZero K]

theorem walshLeading_apply (n : ℕ) (R : Type*) [Ring R] (r c : Fin n) :
    walshLeading n R r c = (Nat.walshSign r c : R) := rfl

theorem walshLeading_mul_transpose (k : ℕ) (R : Type*) [CommRing R] :
    walshLeading (2 ^ k) R * (walshLeading (2 ^ k) R)ᵀ = (2 ^ k : R) • 1 := by
  ext r s
  simp only [mul_apply, transpose_apply, walshLeading_apply, smul_apply, one_apply, smul_eq_mul]
  have h := Nat.sum_walshSign_mul k r s r.2 s.2
  have h' : ∑ c : Fin (2 ^ k), ((Nat.walshSign r c : R) * (Nat.walshSign s c : R)) =
      ∑ c ∈ range (2 ^ k), ((Nat.walshSign r c * Nat.walshSign s c : ℤ) : R) := by
    push_cast
    exact Fin.sum_univ_eq_sum_range (fun c ↦ (Nat.walshSign r c : R) * (Nat.walshSign s c : R)) _
  rw [h', ← Int.cast_sum, h]
  by_cases hrs : r = s
  · subst hrs; simp
  · rw [if_neg (fun e ↦ hrs (Fin.ext e)), if_neg hrs]; simp

theorem reindex_walshLeading (R : Type*) [Ring R] (k j : ℕ) (hj : j ≤ 2 ^ k) :
    reindex finSumFinEquiv.symm finSumFinEquiv.symm (walshLeading (2 ^ k + j) R) =
      fromBlocks (walshLeading (2 ^ k) R) ((walshLeading (2 ^ k) R).submatrix id (Fin.castLE hj))
        ((walshLeading (2 ^ k) R).submatrix (Fin.castLE hj) id) (-walshLeading j R) := by
  have h := Nat.walshSign_two_pow_add k
  ext (a | b) (c | d) <;>
    simp only [reindex_apply, submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
      finSumFinEquiv_apply_right, fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁,
      fromBlocks_apply₂₂, walshLeading_apply, Fin.val_castAdd, Fin.val_natAdd, Fin.val_castLE,
      id, neg_apply]
  · rw [(h a d a.2 (by omega)).2.1]
  · rw [(h b c (by omega) c.2).1]
  · rw [(h b d (by omega) (by omega)).2.2, Int.cast_neg]

/-- The matrix `(2 ^ k)⁻¹ • Hᵀ` is a right inverse of `H = walshLeading (2 ^ k) K`. -/
theorem walshLeading_mul_inv_smul_transpose (k : ℕ) :
    walshLeading (2 ^ k) K * ((2 ^ k : K)⁻¹ • (walshLeading (2 ^ k) K)ᵀ) = 1 := by
  rw [mul_smul_comm, walshLeading_mul_transpose, smul_smul,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- The Schur complement of the block `walshLeading (2 ^ k)` in the reindexed
`walshLeading (2 ^ k + j)` is `-2 • walshLeading j`. -/
theorem neg_walshLeading_sub_schur (k j : ℕ) (hj : j ≤ 2 ^ k) :
    -walshLeading j K - (walshLeading (2 ^ k) K).submatrix (Fin.castLE hj) id *
        ((2 ^ k : K)⁻¹ • (walshLeading (2 ^ k) K)ᵀ) *
        (walshLeading (2 ^ k) K).submatrix id (Fin.castLE hj) =
      (-2 : K) • walshLeading j K := by
  set H := walshLeading (2 ^ k) K
  have hC : H.submatrix (Fin.castLE hj) id * Hᵀ = (H * Hᵀ).submatrix (Fin.castLE hj) id := by
    ext r s; simp [mul_apply]
  simp only [Matrix.mul_smul, Matrix.smul_mul, hC, H, walshLeading_mul_transpose]
  ext r s
  simp only [sub_apply, neg_apply, smul_apply, mul_apply, submatrix_apply, one_apply, id,
    smul_eq_mul]
  rw [Finset.sum_eq_single (Fin.castLE hj r)]
  · simp only [if_true, walshLeading_apply, Fin.val_castLE]
    field_simp
    ring
  · intro b _ hb; rw [if_neg (Ne.symm hb)]; simp
  · simp

theorem det_walshLeading_add (k j : ℕ) (hj : j ≤ 2 ^ k) :
    det (walshLeading (2 ^ k + j) K) =
      det (walshLeading (2 ^ k) K) * ((-2) ^ j * det (walshLeading j K)) := by
  rw [← det_reindex_self finSumFinEquiv.symm, reindex_walshLeading K k j hj]
  have hinv := walshLeading_mul_inv_smul_transpose (K := K) k
  let _ : Invertible (walshLeading (2 ^ k) K) := invertibleOfRightInverse _ _ hinv
  rw [det_fromBlocks₁₁, invOf_eq_right_inv hinv, neg_walshLeading_sub_schur k j hj, det_smul,
    Fintype.card_fin]

theorem det_walshLeading_two_pow_sq (k : ℕ) (R : Type*) [CommRing R] :
    det (walshLeading (2 ^ k) R) ^ 2 = (2 ^ k : R) ^ 2 ^ k := by
  have h := congrArg det (walshLeading_mul_transpose k R)
  rw [det_mul, det_transpose, det_smul, det_one, mul_one, Fintype.card_fin] at h
  rw [sq, h]

theorem map_walshLeading_int (n : ℕ) (R : Type*) [CommRing R] :
    (walshLeading n ℤ).map (Int.castRingHom R) = walshLeading n R := by
  ext r c; simp [walshLeading_apply]

theorem det_walshLeading_int_add (k j : ℕ) (hj : j ≤ 2 ^ k) :
    det (walshLeading (2 ^ k + j) ℤ) =
      det (walshLeading (2 ^ k) ℤ) * ((-2) ^ j * det (walshLeading j ℤ)) := by
  have e : ∀ m, ((det (walshLeading m ℤ) : ℤ) : ℚ) = det (walshLeading m ℚ) := fun m ↦ by
    rw [← map_walshLeading_int m ℚ, ← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
  apply Int.cast_injective (α := ℚ)
  rw [Int.cast_mul, Int.cast_mul, Int.cast_pow, e, e, e, det_walshLeading_add k j hj]
  norm_num

/-- Weighted AM-GM (Gibbs' inequality for the weights `(3/4, 1/4)`):
`3 ^ M (M + j) ^ (M + j) ≤ 4 ^ (M + j) M ^ M j ^ j`. -/
theorem _root_.Nat.three_pow_mul_pow_le (M j : ℕ) (hM : 0 < M) (hj : 0 < j) :
    3 ^ M * (M + j) ^ (M + j) ≤ 4 ^ (M + j) * M ^ M * j ^ j := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  set s : ℝ := M + j with hs
  have hspos : 0 < s := by positivity
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := M / s) (w₂ := j / s)
    (p₁ := 3 * s / (4 * M)) (p₂ := s / (4 * j)) (by positivity) (by positivity) (by positivity)
    (by positivity) (by rw [← add_div, ← hs, div_self hspos.ne'])
  have hsum : M / s * (3 * s / (4 * M)) + j / s * (s / (4 * j)) = 1 := by
    field_simp; ring
  rw [hsum] at h
  have h1 := Real.rpow_le_one (by positivity) h hspos.le
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ hspos.ne', div_mul_cancel₀ _ hspos.ne',
    Real.rpow_natCast, Real.rpow_natCast, div_pow, div_pow, div_mul_div_comm,
    div_le_one (by positivity)] at h1
  have h2 : ((3 ^ M * (M + j) ^ (M + j) : ℕ) : ℝ) ≤ ((4 ^ (M + j) * M ^ M * j ^ j : ℕ) : ℝ) := by
    push_cast
    calc (3 : ℝ) ^ M * s ^ (M + j) = (3 * s) ^ M * s ^ j := by rw [mul_pow, pow_add]; ring
      _ ≤ (4 * M) ^ M * (4 * j) ^ j := h1
      _ = 4 ^ (M + j) * M ^ M * j ^ j := by rw [mul_pow, mul_pow, pow_add]; ring
  exact_mod_cast h2

/-- Every `n > 1` is `2 ^ k + j` with `1 ≤ j ≤ 2 ^ k` (take `k = Nat.log 2 (n - 1)`). -/
theorem _root_.Nat.exists_eq_two_pow_add_of_one_lt {n : ℕ} (hn : 1 < n) :
    ∃ k j, n = 2 ^ k + j ∧ 1 ≤ j ∧ j ≤ 2 ^ k := by
  obtain ⟨k, hM1, hM2⟩ : ∃ k, 2 ^ k ≤ n - 1 ∧ n - 1 < 2 ^ k * 2 :=
    ⟨Nat.log 2 (n - 1), Nat.pow_log_le_self 2 (by omega),
      by rw [← pow_succ]; exact Nat.lt_pow_succ_log_self (by norm_num) _⟩
  exact ⟨k, n - 2 ^ k, by omega, by omega, by omega⟩

/-- The inductive step of the Clements–Lindström bound: if `(3j) ^ j < D`, `0 < M` and `0 < j`,
then `(3 (M + j)) ^ (M + j) < 4 ^ (M + j) M ^ M D`. -/
theorem _root_.Int.three_mul_add_pow_lt_four_pow_mul {M j : ℕ} (hM : 0 < M) (hj : 0 < j)
    {D : ℤ} (h : (3 * (j : ℤ)) ^ j < D) :
    (3 * ((M + j : ℕ) : ℤ)) ^ (M + j) < 4 ^ (M + j) * ((M : ℤ) ^ M * D) := by
  have hAM : (3 : ℤ) ^ M * ((M + j : ℕ) : ℤ) ^ (M + j) ≤ 4 ^ (M + j) * M ^ M * j ^ j := by
    exact_mod_cast Nat.three_pow_mul_pow_le M j hM hj
  calc (3 * ((M + j : ℕ) : ℤ)) ^ (M + j) = 3 ^ j * (3 ^ M * ((M + j : ℕ) : ℤ) ^ (M + j)) := by
        rw [mul_pow, pow_add]; ring
    _ ≤ 3 ^ j * (4 ^ (M + j) * M ^ M * j ^ j) := by gcongr
    _ = 4 ^ (M + j) * M ^ M * (3 * j) ^ j := by rw [mul_pow]; ring
    _ < 4 ^ (M + j) * M ^ M * D := by gcongr
    _ = 4 ^ (M + j) * ((M : ℤ) ^ M * D) := by ring

/-- The squared determinant recursion: for `j ≤ 2 ^ k`,
`det (walshLeading (2 ^ k + j)) ^ 2 = (2 ^ k) ^ 2 ^ k * (4 ^ j * det (walshLeading j) ^ 2)`. -/
theorem det_walshLeading_two_pow_add_sq (k j : ℕ) (hj : j ≤ 2 ^ k) :
    det (walshLeading (2 ^ k + j) ℤ) ^ 2 =
      ((2 ^ k : ℕ) : ℤ) ^ 2 ^ k * (4 ^ j * det (walshLeading j ℤ) ^ 2) := by
  have h4 : ((-2 : ℤ) ^ j) ^ 2 = 4 ^ j := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [det_walshLeading_int_add k j hj, mul_pow, det_walshLeading_two_pow_sq k ℤ, mul_pow, h4]
  push_cast; ring

/-- The lower bound of Clements and Lindström: the leading `n × n` block of the Walsh–Sylvester
matrix has `(3n)ⁿ < 4ⁿ det²`, i.e. `|det| > (3n/4)^(n/2)`. -/
theorem three_mul_pow_lt_four_pow_mul_det_walshLeading_sq (n : ℕ) (hn : 1 ≤ n) :
    (3 * n : ℤ) ^ n < 4 ^ n * det (walshLeading n ℤ) ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases eq_or_lt_of_le hn with rfl | hn2
    · simp [det_unique, walshLeading_apply, Nat.walshSign_zero_left]
    obtain ⟨k, j, rfl, hj1, hjM⟩ := Nat.exists_eq_two_pow_add_of_one_lt hn2
    rw [det_walshLeading_two_pow_add_sq k j hjM]
    exact Int.three_mul_add_pow_lt_four_pow_mul (Nat.two_pow_pos k) hj1
      (ih j (Nat.lt_add_of_pos_left (Nat.two_pow_pos k)) hj1)

end Matrix
