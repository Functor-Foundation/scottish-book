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
import FormalConjectures.ScottishBook.«118»
import FormalConjecturesForMathlib.LinearAlgebra.Matrix.HadamardBound
import FormalConjecturesForMathlib.LinearAlgebra.Matrix.WalshLeading

/-!
# Scottish Book Problem 118: Hadamard's bound and the asymptotics of `log Δ(n)`

We prove two of the readings recorded in `FormalConjectures/ScottishBook/118.lean`:

* `scottish_book_118.variants.hadamard_bound`: `Δ(n) ^ 2 ≤ n ^ n`. For a `±1` matrix `A`,
  `det A ^ 2 = det (A Aᵀ)` is the product of the (non-negative) eigenvalues of `A Aᵀ`, whose sum is
  `trace (A Aᵀ) = n ^ 2`; the AM-GM inequality gives `det A ^ 2 ≤ n ^ n`.
* `scottish_book_118.variants.log_asymptotic`: `log Δ(n) / ((n / 2) log n) → 1`. The upper bound is
  Hadamard's. For the lower bound we do not use the construction of Clements and Lindström: the
  average of `det A ^ 2` over all `2 ^ (n ^ 2)` sign matrices is `n!` (the cross terms of the
  Leibniz expansion cancel), so `Δ(n) ^ 2 ≥ n! ≥ n ^ n / e ^ n`, which already gives the
  logarithmic asymptotics.
* `scottish_book_118.variants.clements_lindstrom`: `(3n) ^ n < 4 ^ n Δ(n) ^ 2`. The leading
  `n × n` block of the Walsh–Sylvester matrix `((-1) ^ popcount (i &&& j))` has, for
  `n = 2 ^ k + j` with `1 ≤ j ≤ 2 ^ k`, `det² = (2 ^ k) ^ (2 ^ k) · 4 ^ j · det_j²` (Schur
  complement `-2 • (leading j-block)`), and Gibbs' inequality for the weights `(3/4, 1/4)` closes
  the induction. This is our own proof of the bound reported in the commentary; we have not seen
  the argument of [CL65].

The general facts (AM-GM, `Matrix.det_sq_le_card_pow`, `Matrix.sum_det_ofSigns_sq`) live in
`FormalConjecturesForMathlib/LinearAlgebra/Matrix/HadamardBound.lean`.
-/

open ScottishBook118 Matrix Filter Topology Finset

namespace Funktor.ScottishBook118

lemma natAbs_det_le_maxDet {n : ℕ} (s : Matrix (Fin n) (Fin n) Bool) :
    (signMatrix s).det.natAbs ≤ maxDet n :=
  Finset.le_sup (f := fun s : Matrix (Fin n) (Fin n) Bool ↦ (signMatrix s).det.natAbs)
    (Finset.mem_univ s)

/-- There is a sign matrix attaining `Δ(n)`. -/
lemma exists_maxDet (n : ℕ) : ∃ s : Matrix (Fin n) (Fin n) Bool,
    (signMatrix s).det.natAbs = maxDet n := by
  obtain ⟨s, -, hs⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Matrix (Fin n) (Fin n) Bool))
    Finset.univ_nonempty (fun s ↦ (signMatrix s).det.natAbs)
  exact ⟨s, hs.symm⟩

/- ### Hadamard's bound and the second moment (from the library) -/

theorem scottish_book_118.variants.hadamard_bound (n : ℕ) : maxDet n ^ 2 ≤ n ^ n := by
  obtain ⟨s, hs⟩ := exists_maxDet n
  have h := Matrix.det_sq_le_card_pow ((signMatrix s).map (Int.cast : ℤ → ℝ)) fun i j ↦ by
    simp only [Matrix.map_apply, signMatrix]; split_ifs <;> simp
  have hdet : ((signMatrix s).map (Int.cast : ℤ → ℝ)).det = ((signMatrix s).det : ℝ) :=
    (RingHom.map_det (Int.castRingHom ℝ) (signMatrix s)).symm
  rw [hdet, Fintype.card_fin] at h
  have : ((maxDet n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by
    rw [← hs, Nat.cast_natAbs, Int.cast_abs, sq_abs]
    exact h
  exact_mod_cast this

/-- `n! ≤ Δ(n) ^ 2`: some sign matrix has `det ^ 2` at least the average `n!`. -/
theorem factorial_le_maxDet_sq (n : ℕ) : n.factorial ≤ maxDet n ^ 2 := by
  obtain ⟨s, hs⟩ := Matrix.exists_factorial_le_det_ofSigns_sq (ι := Fin n)
  rw [Fintype.card_fin] at hs
  have h1 : (signMatrix s).det.natAbs ≤ maxDet n := natAbs_det_le_maxDet s
  have h2 : ((n.factorial : ℕ) : ℤ) ≤ (((signMatrix s).det.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]; exact hs
  exact (Nat.cast_le.mp h2).trans (Nat.pow_le_pow_left h1 2)

/- ### The logarithmic asymptotics -/

theorem scottish_book_118.variants.log_asymptotic :
    Tendsto (fun n : ℕ ↦ Real.log (maxDet n) / ((n / 2 : ℝ) * Real.log n)) atTop (𝓝 1) := by
  -- bounds `1 - 1 / log n ≤ ratio ≤ 1` for `n ≥ 2`
  have hlog : Tendsto (fun n : ℕ ↦ Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlow : Tendsto (fun n : ℕ ↦ 1 - (Real.log n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_inv_atTop_zero.comp hlog)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hlogpos : 0 < Real.log n := Real.log_pos hn1
    have hnpos : (0 : ℝ) < n := by linarith
    have hden : 0 < (n / 2 : ℝ) * Real.log n := by positivity
    -- `n ^ n / e ^ n ≤ n! ≤ Δ(n) ^ 2`
    have hfac : (n : ℝ) ^ n / Real.exp n ≤ n.factorial := by
      have := Real.pow_div_factorial_le_exp (x := (n : ℝ)) hnpos.le n
      have hf : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
      rw [div_le_iff₀ hf] at this
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith
    have hD : (n.factorial : ℝ) ≤ (maxDet n : ℝ) ^ 2 := by exact_mod_cast factorial_le_maxDet_sq n
    have hDpos : (0 : ℝ) < (maxDet n : ℝ) ^ 2 :=
      lt_of_lt_of_le (by exact_mod_cast n.factorial_pos) hD
    have hlogD : (n : ℝ) * (Real.log n - 1) ≤ 2 * Real.log (maxDet n) := by
      have h1 : Real.log ((n : ℝ) ^ n / Real.exp n) ≤ Real.log ((maxDet n : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) (hfac.trans hD)
      rw [Real.log_div (by positivity) (Real.exp_pos _).ne', Real.log_pow, Real.log_exp,
        Real.log_pow] at h1
      push_cast at h1
      linarith
    rw [le_div_iff₀ hden]
    have : (1 - (Real.log n)⁻¹) * ((n / 2 : ℝ) * Real.log n) = (n : ℝ) * (Real.log n - 1) / 2 := by
      field_simp
    rw [this]
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) < n := by exact_mod_cast hn
    have hlogpos : 0 < Real.log n := Real.log_pos hn1
    have hnpos : (0 : ℝ) < n := by linarith
    have hden : 0 < (n / 2 : ℝ) * Real.log n := by positivity
    have hH : ((maxDet n : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ n := by
      exact_mod_cast scottish_book_118.variants.hadamard_bound n
    have hD : (1 : ℝ) ≤ (maxDet n : ℝ) ^ 2 := by
      have := factorial_le_maxDet_sq n
      have h1 : 1 ≤ maxDet n ^ 2 := le_trans n.factorial_pos this
      exact_mod_cast h1
    have h1 : Real.log ((maxDet n : ℝ) ^ 2) ≤ Real.log ((n : ℝ) ^ n) :=
      Real.log_le_log (by linarith) hH
    rw [Real.log_pow, Real.log_pow] at h1
    rw [div_le_iff₀ hden]
    push_cast at h1
    linarith

/- ### The lower bound of Clements and Lindström -/

/-- The Walsh–Sylvester sign pattern as a boolean matrix encodes `Matrix.walshLeading`. -/
lemma signMatrix_walsh (n : ℕ) :
    signMatrix (fun r c : Fin n ↦ decide (Nat.walshSign r c = 1)) = Matrix.walshLeading n ℤ := by
  ext r c
  rw [Matrix.walshLeading_apply]
  rcases Nat.walshSign_eq_one_or r c with h | h <;> simp [signMatrix, h]

theorem scottish_book_118.variants.clements_lindstrom (n : ℕ) (hn : 1 ≤ n) :
    (3 * n) ^ n < 4 ^ n * maxDet n ^ 2 := by
  have h := Matrix.three_mul_pow_lt_four_pow_mul_det_walshLeading_sq n hn
  have hle := natAbs_det_le_maxDet (fun r c : Fin n ↦ decide (Nat.walshSign r c = 1))
  rw [signMatrix_walsh] at hle
  have hsq : (Matrix.walshLeading n ℤ).det ^ 2 ≤ (maxDet n : ℤ) ^ 2 := by
    rw [← Int.natAbs_sq]
    exact_mod_cast Nat.pow_le_pow_left hle 2
  have h2 : ((3 * n : ℕ) : ℤ) ^ n < 4 ^ n * (maxDet n : ℤ) ^ 2 := by
    push_cast
    exact h.trans_le (by gcongr)
  exact_mod_cast h2

end Funktor.ScottishBook118
