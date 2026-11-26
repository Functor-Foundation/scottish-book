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

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Algebra.Order.Star.Real

/-!
# Hadamard's determinant bound and the second moment of `±1` determinants

* `Real.prod_le_pow_sum_div_card`: AM-GM in the form `∏ zᵢ ≤ (∑ zᵢ / n) ^ n`.
* `Matrix.det_sq_le_trace_div_pow`: for a real square matrix of order `n`,
  `det A ^ 2 ≤ (trace (A * Aᵀ) / n) ^ n` (the eigenvalues of `A * Aᵀ` are non-negative, their
  product is `det A ^ 2` and their sum is the trace).
* `Matrix.det_sq_le_card_pow`: Hadamard's bound `det A ^ 2 ≤ n ^ n` when all `|A i j| ≤ 1`.
* `Matrix.ofSigns`: the `±1` matrix attached to a boolean matrix.
* `Matrix.det_ofSigns_sq_eq_sum`: the Leibniz expansion of `det ^ 2` as a double sum over pairs
  of permutations, and `Matrix.sum_prod_ofSigns_mul_ofSigns`: summed over all sign matrices, the
  term of the pair `(σ, τ)` is `2 ^ (n * n)` if `σ = τ` and `0` otherwise.
* `Matrix.sum_det_ofSigns_sq`: the sum of `det ^ 2` over all `2 ^ (n * n)` sign matrices is
  `2 ^ (n * n) * n!` (the cross terms of the Leibniz expansion cancel), and hence
  `Matrix.exists_factorial_le_det_ofSigns_sq`: some sign matrix has `n! ≤ det ^ 2`.
-/

@[expose] public section

open Finset

namespace Real

/-- AM-GM in the form `∏ zᵢ ≤ (∑ zᵢ / n) ^ n` for non-negative reals indexed by a finite type of
cardinality `n`. -/
theorem prod_le_pow_sum_div_card {ι : Type*} [Fintype ι] (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i) :
    ∏ i, z i ≤ ((∑ i, z i) / Fintype.card ι) ^ Fintype.card ι := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn' : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have key := Real.geom_mean_le_arith_mean (Finset.univ : Finset ι) (fun _ ↦ (1 : ℝ)) z
    (fun _ _ ↦ zero_le_one) (by simp [hn']) (fun i _ ↦ hz i)
  simp only [Real.rpow_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    one_mul] at key
  have hprod : 0 ≤ ∏ i, z i := Finset.prod_nonneg fun i _ ↦ hz i
  have h2 : ((∏ i, z i) ^ ((Fintype.card ι : ℝ)⁻¹)) ^ Fintype.card ι = ∏ i, z i := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hprod, inv_mul_cancel₀ hn'.ne', Real.rpow_one]
  rw [← h2]
  exact pow_le_pow_left₀ (Real.rpow_nonneg hprod _) key _

end Real

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `det A ^ 2 ≤ (trace (A * Aᵀ) / n) ^ n` for a real square matrix of order `n`. -/
theorem det_sq_le_trace_div_pow (A : Matrix ι ι ℝ) :
    A.det ^ 2 ≤ ((A * Aᵀ).trace / Fintype.card ι) ^ Fintype.card ι := by
  have hPSD : (A * Aᴴ).PosSemidef := posSemidef_self_mul_conjTranspose A
  have hdet : (A * Aᴴ).det = A.det ^ 2 := by
    rw [det_mul, conjTranspose_eq_transpose_of_trivial, det_transpose, sq]
  have hev := hPSD.isHermitian.det_eq_prod_eigenvalues
  have htr := hPSD.isHermitian.trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id] at hev htr
  rw [← hdet, hev, ← conjTranspose_eq_transpose_of_trivial, htr]
  exact Real.prod_le_pow_sum_div_card _ hPSD.eigenvalues_nonneg

omit [DecidableEq ι] in
/-- The trace of `A * Aᵀ` is the sum of the squares of the entries. -/
theorem trace_mul_transpose_self {R : Type*} [CommRing R] (A : Matrix ι ι R) :
    (A * Aᵀ).trace = ∑ i, ∑ j, A i j ^ 2 := by
  simp [trace, mul_apply, sq]

/-- **Hadamard's bound**: a real square matrix of order `n` with entries of absolute value at most
`1` has `det A ^ 2 ≤ n ^ n`. -/
theorem det_sq_le_card_pow (A : Matrix ι ι ℝ) (hA : ∀ i j, |A i j| ≤ 1) :
    A.det ^ 2 ≤ (Fintype.card ι : ℝ) ^ Fintype.card ι := by
  refine (det_sq_le_trace_div_pow A).trans ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have htr : (A * Aᵀ).trace ≤ (Fintype.card ι : ℝ) ^ 2 := by
    rw [trace_mul_transpose_self]
    calc ∑ i, ∑ j, A i j ^ 2 ≤ ∑ _i : ι, ∑ _j : ι, (1 : ℝ) := by
          gcongr with i _ j _
          rw [← sq_abs]
          exact pow_le_one₀ (abs_nonneg _) (hA i j)
      _ = (Fintype.card ι : ℝ) ^ 2 := by simp [sq]
  have htr0 : 0 ≤ (A * Aᵀ).trace := by
    rw [trace_mul_transpose_self]; positivity
  gcongr
  rw [div_le_iff₀ hn, ← sq]
  exact htr

/-- The `±1` matrix attached to a boolean matrix: `1` for `true`, `-1` for `false`. -/
def ofSigns {m n : Type*} (s : Matrix m n Bool) : Matrix m n ℤ :=
  fun i j ↦ if s i j then 1 else -1

/-- The square of a sign `±1` given by a boolean is `1`. -/
theorem sign_mul_self_ite (b : Bool) : (if b then (1 : ℤ) else -1) * (if b then 1 else -1) = 1 := by
  cases b <;> simp

/-- `∑_r ε (r a) ε (r b)` over all sign vectors `r : ι → Bool`, where `ε` is the sign. -/
theorem sum_sign_mul_sign (a b : ι) :
    ∑ r : ι → Bool, (if r a then (1 : ℤ) else -1) * (if r b then 1 else -1) =
      if a = b then 2 ^ Fintype.card ι else 0 := by
  split_ifs with hab
  · subst hab
    rw [Finset.sum_congr rfl fun r _ ↦ sign_mul_self_ite (r a)]
    simp
  · refine Finset.sum_involution (fun r _ ↦ Function.update r a (!r a)) ?_ ?_ ?_ ?_
    · intro r _
      simp only [Function.update_self, Function.update_of_ne (Ne.symm hab)]
      rcases r a with _ | _ <;> rcases r b with _ | _ <;> simp
    · intro r _ _ h
      have := congrFun h a
      simp at this
    · intro r _; exact Finset.mem_univ _
    · intro r _
      ext x
      by_cases hx : x = a
      · subst hx; simp
      · simp [Function.update_of_ne hx]

/- ### The second moment of sign determinants -/

/-- The Leibniz expansion of `det ^ 2` for a sign matrix, as a double sum over pairs of
permutations. -/
theorem det_ofSigns_sq_eq_sum (s : Matrix ι ι Bool) :
    (ofSigns s).det ^ 2 = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
      (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
        ∏ i, (ofSigns s i (σ i) * ofSigns s i (τ i)) := by
  rw [← det_transpose, det_apply', sq, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ ?_
  simp only [transpose_apply, Finset.prod_mul_distrib, Int.cast_id]
  ring

/-- Summed over all sign matrices, `∏ᵢ ε(s i (σ i)) ε(s i (τ i))` is `2 ^ (n * n)` if `σ = τ`
and `0` otherwise: the rows are independent sign vectors. -/
theorem sum_prod_ofSigns_mul_ofSigns (σ τ : Equiv.Perm ι) :
    ∑ s : Matrix ι ι Bool, ∏ i, (ofSigns s i (σ i) * ofSigns s i (τ i)) =
      if σ = τ then 2 ^ (Fintype.card ι * Fintype.card ι) else 0 := by
  refine (Fintype.prod_sum fun i (r : ι → Bool) ↦
    (if r (σ i) then (1 : ℤ) else -1) * (if r (τ i) then 1 else -1)).symm.trans ?_
  simp_rw [sum_sign_mul_sign]
  split_ifs with h
  · subst h; simp [pow_mul]
  · obtain ⟨i, hi⟩ : ∃ i, σ i ≠ τ i := by
      by_contra hc; push Not at hc; exact h (Equiv.ext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The sum of `det ^ 2` over all `2 ^ (n * n)` sign matrices of order `n` is `2 ^ (n * n) * n!`. -/
theorem sum_det_ofSigns_sq :
    ∑ s : Matrix ι ι Bool, (ofSigns s).det ^ 2 =
      2 ^ (Fintype.card ι * Fintype.card ι) * (Fintype.card ι).factorial := by
  set n := Fintype.card ι
  calc ∑ s : Matrix ι ι Bool, (ofSigns s).det ^ 2
      = ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
          (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
            ∑ s : Matrix ι ι Bool, ∏ i, (ofSigns s i (σ i) * ofSigns s i (τ i)) := by
        simp_rw [det_ofSigns_sq_eq_sum, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_comm
    _ = ∑ σ : Equiv.Perm ι, (2 : ℤ) ^ (n * n) := by
        simp_rw [sum_prod_ofSigns_mul_ofSigns]
        simp [← Units.val_mul, n]
    _ = 2 ^ (n * n) * n.factorial := by
        simp [Fintype.card_perm, mul_comm, n]

/-- Some sign matrix of order `n` has `n! ≤ det ^ 2`: the average of `det ^ 2` is `n!`. -/
theorem exists_factorial_le_det_ofSigns_sq :
    ∃ s : Matrix ι ι Bool, ((Fintype.card ι).factorial : ℤ) ≤ (ofSigns s).det ^ 2 := by
  by_contra! h
  have hlt : ∑ s : Matrix ι ι Bool, (ofSigns s).det ^ 2 <
      ∑ _s : Matrix ι ι Bool, ((Fintype.card ι).factorial : ℤ) :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ h s
  rw [sum_det_ofSigns_sq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hcard : (Fintype.card (Matrix ι ι Bool) : ℤ) = 2 ^ (Fintype.card ι * Fintype.card ι) := by
    have h1 : Fintype.card (Matrix ι ι Bool) = Fintype.card (ι → ι → Bool) :=
      Fintype.card_congr (Equiv.refl _)
    rw [h1, Fintype.card_fun, Fintype.card_fun]
    simp [pow_mul]
  rw [hcard] at hlt
  exact lt_irrefl _ hlt

end Matrix
