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
import Funktor.P130.System
import FormalConjecturesForMathlib.LinearAlgebra.Matrix.Sylvester

/-!
# The system is not a Sidon system

With `c_{pair(j,k)} = H_{jk}` (`H = Matrix.sylvester q ℝ`, of size `M = 2^q`, `j, k < M`),
`∑ c_n f_n(t) = 2 ∑ H_{jk} u_j(t) v_k(t)` is at most `2 M^{3/2}` in absolute value while `∑ |c_n| = M²`.
-/

open Real Finset

namespace Funktor.P130

theorem card_cube (q : ℕ) : Fintype.card (Fin q → ZMod 2) = 2 ^ q := by simp

/-- A numbering of `(ZMod 2)^q`. -/
noncomputable def cubeEquiv (q : ℕ) : (Fin q → ZMod 2) ≃ Fin (2 ^ q) :=
  Fintype.equivFinOfCardEq (card_cube q)

/-- The Hadamard matrix indexed by naturals (zero outside `[0, 2^q)²`). -/
noncomputable def Hn (q j k : ℕ) : ℝ :=
  if h : j < 2 ^ q ∧ k < 2 ^ q then
    Matrix.sylvester q ℝ ((cubeEquiv q).symm ⟨j, h.1⟩) ((cubeEquiv q).symm ⟨k, h.2⟩)
  else 0

theorem Hn_cube (q : ℕ) (a b : Fin q → ZMod 2) :
    Hn q (cubeEquiv q a) (cubeEquiv q b) = Matrix.sylvester q ℝ a b := by
  rw [Hn, dif_pos ⟨(cubeEquiv q a).isLt, (cubeEquiv q b).isLt⟩]
  simp

theorem sum_range_cube (q : ℕ) (G : ℕ → ℝ) :
    ∑ j ∈ range (2 ^ q), G j = ∑ a, G (cubeEquiv q a) := by
  rw [Finset.sum_range (fun j ↦ G j)]
  exact ((cubeEquiv q).sum_comp (fun i ↦ G i)).symm

open Matrix in
/-- The bilinear form of the Sylvester–Hadamard matrix
(from `Matrix.IsHadamard.dotProduct_mulVec_sq_le`). -/
theorem abs_sum_sylvester_le {q : ℕ} (x y : (Fin q → ZMod 2) → ℝ) :
    |∑ a, ∑ b, Matrix.sylvester q ℝ a b * x a * y b| ≤
      Real.sqrt (2 ^ q) * Real.sqrt (∑ a, x a ^ 2) * Real.sqrt (∑ b, y b ^ 2) := by
  have e : ∑ a, ∑ b, Matrix.sylvester q ℝ a b * x a * y b = x ⬝ᵥ Matrix.sylvester q ℝ *ᵥ y := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hsq : ∀ z : (Fin q → ZMod 2) → ℝ, z ⬝ᵥ z = ∑ a, z a ^ 2 := fun z ↦ by simp [dotProduct, sq]
  have h := Matrix.isHadamard_sylvester.dotProduct_mulVec_sq_le x y
  rw [Matrix.card_zmod_two_pow, hsq, hsq] at h
  push_cast at h
  have h1 : 0 ≤ ∑ a, x a ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  rw [e, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
  exact Real.abs_le_sqrt h

theorem abs_sum_Hn_le (q : ℕ) (x y : ℕ → ℝ) (hx : ∀ j, |x j| ≤ 1) (hy : ∀ k, |y k| ≤ 1) :
    |∑ j ∈ range (2 ^ q), ∑ k ∈ range (2 ^ q), Hn q j k * x j * y k| ≤
      2 ^ q * Real.sqrt (2 ^ q) := by
  rw [sum_range_cube]
  simp_rw [sum_range_cube q (fun k ↦ Hn q _ k * x _ * y k), Hn_cube]
  refine (abs_sum_sylvester_le _ _).trans ?_
  have hsq : ∀ z : ℕ → ℝ, (∀ j, |z j| ≤ 1) → ∑ a : Fin q → ZMod 2, z (cubeEquiv q a) ^ 2 ≤ 2 ^ q := by
    intro z hz
    calc _ ≤ ∑ _a : Fin q → ZMod 2, (1 : ℝ) :=
          Finset.sum_le_sum fun a _ ↦ (sq_le_one_iff_abs_le_one _).2 (hz _)
      _ = 2 ^ q := by simp
  calc _ ≤ Real.sqrt (2 ^ q) * Real.sqrt (2 ^ q) * Real.sqrt (2 ^ q) := by
        gcongr
        · exact hsq x hx
        · exact hsq y hy
    _ = 2 ^ q * Real.sqrt (2 ^ q) := by rw [Real.mul_self_sqrt (by positivity)]

/-- Reindexing `[0, M²)` by pairs. -/
theorem sum_range_sq_unpair (M : ℕ) (G : ℕ → ℕ → ℝ) (hG : ∀ j k, ¬ (j < M ∧ k < M) → G j k = 0) :
    ∑ n ∈ range (M ^ 2), G n.unpair.1 n.unpair.2 = ∑ j ∈ range M, ∑ k ∈ range M, G j k := by
  rw [← Finset.sum_product']
  have hinj : ∀ p ∈ range M ×ˢ range M, ∀ p' ∈ range M ×ˢ range M,
      Nat.pair p.1 p.2 = Nat.pair p'.1 p'.2 → p = p' := fun p _ p' _ h ↦ by
    have := congrArg Nat.unpair h
    simpa using this
  have := Finset.sum_image (f := fun n ↦ G n.unpair.1 n.unpair.2) hinj
  simp only [Nat.unpair_pair] at this
  rw [← this]
  symm
  apply Finset.sum_subset
  · intro n hn
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hn
    obtain ⟨h1, h2⟩ := mem_product.1 hp
    rw [mem_range] at h1 h2 ⊢
    calc Nat.pair p.1 p.2 < (max p.1 p.2 + 1) ^ 2 := Nat.pair_lt_max_add_one_sq _ _
      _ ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) _
  · intro n _ hni
    apply hG
    rintro ⟨h1, h2⟩
    exact hni (mem_image.2 ⟨(n.unpair.1, n.unpair.2),
      mem_product.2 ⟨mem_range.2 h1, mem_range.2 h2⟩, Nat.pair_unpair n⟩)

/-- The non-Sidon coefficients. -/
noncomputable def cH (q n : ℕ) : ℝ := Hn q n.unpair.1 n.unpair.2

theorem Hn_eq_zero {q j k : ℕ} (h : ¬ (j < 2 ^ q ∧ k < 2 ^ q)) : Hn q j k = 0 := by
  rw [Hn, dif_neg h]

theorem sum_cH_f (q : ℕ) (t : ℝ) :
    ∑ n ∈ range ((2 ^ q) ^ 2), cH q n * f n t =
      2 * ∑ j ∈ range (2 ^ q), ∑ k ∈ range (2 ^ q), Hn q j k * u j t * v k t := by
  have := sum_range_sq_unpair (2 ^ q) (fun j k ↦ Hn q j k * (2 * u j t * v k t))
    fun j k h ↦ by rw [Hn_eq_zero h, zero_mul]
  rw [Finset.mul_sum]
  simp_rw [Finset.mul_sum]
  convert this using 2
  · rfl
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring

theorem sum_abs_cH (q : ℕ) : ∑ n ∈ range ((2 ^ q) ^ 2), |cH q n| = ((2 : ℝ) ^ q) ^ 2 := by
  have := sum_range_sq_unpair (2 ^ q) (fun j k ↦ |Hn q j k|)
    fun j k h ↦ by rw [Hn_eq_zero h, abs_zero]
  rw [show (fun n ↦ |cH q n|) = fun n ↦ |Hn q n.unpair.1 n.unpair.2| from rfl, this]
  have h1 : ∀ j ∈ range (2 ^ q), ∀ k ∈ range (2 ^ q), |Hn q j k| = 1 := by
    intro j hj k hk
    rw [Hn, dif_pos ⟨mem_range.1 hj, mem_range.1 hk⟩, Matrix.abs_sylvester_apply]
  rw [Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun k hk ↦ h1 j hj k hk]
  simp [sq]

/-- **No Sidon constant.** -/
theorem not_sidon {γ : ℝ} (hγ : 0 < γ) :
    ∃ (n : ℕ) (c : ℕ → ℝ), ∀ t, |∑ k ∈ range n, c k * f k t| < γ * ∑ k ∈ range n, |c k| := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (4 / γ ^ 2) (by norm_num : (1 : ℝ) < 2)
  refine ⟨(2 ^ q) ^ 2, cH q, fun t ↦ ?_⟩
  rw [sum_cH_f, sum_abs_cH, abs_mul, abs_two]
  have hb := abs_sum_Hn_le q (fun j ↦ u j t) (fun k ↦ v k t) (abs_u_le · t) (abs_v_le · t)
  set M : ℝ := 2 ^ q
  have hM : 0 < M := by positivity
  set r := Real.sqrt M
  have hr : 0 < r := Real.sqrt_pos.2 hM
  have hrr : r * r = M := Real.mul_self_sqrt hM.le
  have hγr : 2 < γ * r := by
    have h1 : 4 < γ ^ 2 * M := by
      rw [div_lt_iff₀ (by positivity)] at hq; linarith
    nlinarith [mul_pos hγ hr]
  calc 2 * |∑ j ∈ range (2 ^ q), ∑ k ∈ range (2 ^ q), Hn q j k * u j t * v k t|
      ≤ 2 * (M * r) := by linarith
    _ < γ * M ^ 2 := by
        rw [sq, ← hrr]
        nlinarith [mul_pos hr hr, mul_pos (mul_pos hr hr) hr]

end Funktor.P130
