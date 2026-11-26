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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Elementary estimates for Kac's theorem

* Orthogonality: `∫₀¹ cos (4π a x) cos (4π b x) dx = [a = b] / 2` for positive integers, hence
  `∫₀¹ (∑_{k ∈ F} cos (4π r_k x))² dx = |F| / 2` for `r` injective on `F`.
* Taylor: `‖e^{iu} - (1 + iu) e^{-u²/2}‖ ≤ 2 |u|³` for `|u| ≤ 1`, and `‖(1 + iu) e^{-u²/2}‖ ≤ 1`.
  The first bound combines `norm_exp_mul_I_sub_quadratic_le` (the expansion of `e^{iu}` to
  second order), `abs_exp_neg_sq_div_two_sub_le` (that of `e^{-u²/2}` to first order in `u²`)
  and `norm_one_add_mul_I_le`.
* Telescoping: `‖∏ a - ∏ b‖ ≤ ∑ ‖a - b‖` when all factors have norm at most `1`.
-/

@[expose] public section

open Complex Real MeasureTheory intervalIntegral Finset

namespace Lacunary

theorem integral_cos_two_pi_int (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * π * m * x) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hc : (2 * π * m : ℝ) ≠ 0 := by
      have : (m : ℝ) ≠ 0 := by exact_mod_cast hm
      positivity
    rw [intervalIntegral.integral_comp_mul_left (fun x ↦ Real.cos x) hc, integral_cos]
    have : Real.sin (2 * π * m) = 0 := by
      rw [show 2 * π * m = ((2 * m : ℤ) : ℝ) * π by push_cast; ring]
      exact Real.sin_int_mul_pi _
    simp [this]

theorem integral_cos_mul_cos (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∫ x in (0 : ℝ)..1, Real.cos (4 * π * a * x) * Real.cos (4 * π * b * x) =
      if a = b then 1 / 2 else 0 := by
  have hprod : ∀ x : ℝ, Real.cos (4 * π * a * x) * Real.cos (4 * π * b * x) =
      (Real.cos (2 * π * ((2 * a - 2 * b : ℤ) : ℝ) * x) +
        Real.cos (2 * π * ((2 * a + 2 * b : ℤ) : ℝ) * x)) / 2 := by
    intro x
    have e1 : 2 * π * ((2 * a - 2 * b : ℤ) : ℝ) * x = 4 * π * a * x - 4 * π * b * x := by
      push_cast; ring
    have e2 : 2 * π * ((2 * a + 2 * b : ℤ) : ℝ) * x = 4 * π * a * x + 4 * π * b * x := by
      push_cast; ring
    rw [e1, e2, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hprod]
  rw [intervalIntegral.integral_div, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_cos_two_pi_int, integral_cos_two_pi_int]
  have h2 : (2 * a + 2 * b : ℤ) ≠ 0 := by omega
  rw [if_neg h2]
  by_cases hab : a = b
  · subst hab; simp
  · have h1 : (2 * a - 2 * b : ℤ) ≠ 0 := by omega
    rw [if_neg h1, if_neg hab]; simp

theorem integral_sq_sum_cos {r : ℕ → ℕ} {F : Finset ℕ} (hr : ∀ k ∈ F, 0 < r k)
    (hinj : Set.InjOn r F) :
    ∫ x in (0 : ℝ)..1, (∑ k ∈ F, Real.cos (4 * π * r k * x)) ^ 2 = F.card / 2 := by
  simp_rw [sq, Finset.sum_mul_sum]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
    Continuous.intervalIntegrable (by fun_prop) _ _]
  have hin : ∀ k,
      ∫ x in (0 : ℝ)..1, ∑ l ∈ F, Real.cos (4 * π * r k * x) * Real.cos (4 * π * r l * x)
      = ∑ l ∈ F, ∫ x in (0 : ℝ)..1, Real.cos (4 * π * r k * x) * Real.cos (4 * π * r l * x) :=
    fun k ↦ intervalIntegral.integral_finsetSum fun l _ ↦
      (by fun_prop : Continuous fun x : ℝ ↦
        Real.cos (4 * π * r k * x) * Real.cos (4 * π * r l * x)).intervalIntegrable _ _
  simp_rw [hin]
  have : ∀ k ∈ F,
      ∑ l ∈ F, ∫ x in (0 : ℝ)..1, Real.cos (4 * π * r k * x) * Real.cos (4 * π * r l * x)
        = 1 / 2 := by
    intro k hk
    rw [Finset.sum_eq_single k]
    · rw [integral_cos_mul_cos _ _ (hr k hk) (hr k hk), if_pos rfl]
    · intro l hl hlk
      rw [integral_cos_mul_cos _ _ (hr k hk) (hr l hl), if_neg]
      exact fun h ↦ hlk (hinj hl hk h.symm)
    · intro h; exact absurd hk h
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  ring

/-- `‖(1 + iu) e^{-u²/2}‖ ≤ 1`. -/
theorem norm_one_add_mul_I_mul_exp_le (u : ℝ) :
    ‖(1 + u * I) * (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ 1 := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have h1 : ‖(1 : ℂ) + u * I‖ = Real.sqrt (1 + u ^ 2) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq]; simp
  rw [h1]
  have h2 : Real.sqrt (1 + u ^ 2) ≤ Real.exp (u ^ 2 / 2) := by
    rw [Real.sqrt_le_left (by positivity), ← Real.exp_nat_mul]
    push_cast
    rw [show (2 : ℝ) * (u ^ 2 / 2) = u ^ 2 by ring]
    linarith [Real.add_one_le_exp (u ^ 2)]
  calc Real.sqrt (1 + u ^ 2) * Real.exp (-u ^ 2 / 2)
      ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) := by gcongr
    _ = 1 := by rw [← Real.exp_add]; ring_nf; simp

/-- Third-order Taylor bound for `e^{iu}`: `‖e^{iu} - (1 + iu - u²/2)‖ ≤ (2/9) |u|³`
for `|u| ≤ 1`. -/
theorem norm_exp_mul_I_sub_quadratic_le {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.exp (u * I) - (1 + u * I - u ^ 2 / 2)‖ ≤ 2 / 9 * |u| ^ 3 := by
  have hnu : ‖(u : ℂ) * I‖ = |u| := by simp
  have h := Complex.exp_bound (x := u * I) (hnu ▸ hu) (n := 3) (by norm_num)
  have hsum : ∑ m ∈ range 3, ((u : ℂ) * I) ^ m / (m.factorial : ℂ) = 1 + u * I - u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [hsum, hnu] at h
  norm_num at h
  linarith

/-- Second-order Taylor bound for the Gaussian factor:
`|e^{-u²/2} - 1 + u²/2| ≤ |u|³ / 4` for `|u| ≤ 1`. -/
theorem abs_exp_neg_sq_div_two_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.exp (-u ^ 2 / 2) - 1 + u ^ 2 / 2| ≤ |u| ^ 3 / 4 := by
  have hu2 : u ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg u) hu
  have h := Real.abs_exp_sub_one_sub_id_le (x := -u ^ 2 / 2)
    (by rw [abs_le]; constructor <;> nlinarith [sq_nonneg u])
  have h4 : |u| ^ 4 ≤ |u| ^ 3 := pow_le_pow_of_le_one (abs_nonneg u) hu (by norm_num)
  calc _ = |Real.exp (-u ^ 2 / 2) - 1 - -u ^ 2 / 2| := by ring_nf
    _ ≤ (-u ^ 2 / 2) ^ 2 := h
    _ = |u| ^ 4 / 4 := by rw [← sq_abs u]; ring
    _ ≤ |u| ^ 3 / 4 := by linarith

/-- `‖1 + iu‖ ≤ 1 + |u|`. -/
theorem norm_one_add_mul_I_le (u : ℝ) : ‖1 + u * I‖ ≤ 1 + |u| :=
  (norm_add_le _ _).trans (by simp)

/-- **Taylor.** `‖e^{iu} - (1 + iu) e^{-u²/2}‖ ≤ 2 |u|³` for `|u| ≤ 1`. -/
theorem norm_exp_mul_I_sub_le {u : ℝ} (hu : |u| ≤ 1) :
    ‖Complex.exp (u * I) - (1 + u * I) * (Real.exp (-u ^ 2 / 2) : ℂ)‖ ≤ 2 * |u| ^ 3 := by
  set R : ℝ := Real.exp (-u ^ 2 / 2) - 1 + u ^ 2 / 2 with hR
  have hkey : Complex.exp (u * I) - (1 + u * I) * (Real.exp (-u ^ 2 / 2) : ℂ) =
      Complex.exp (u * I) - (1 + u * I - u ^ 2 / 2) + ((u ^ 3 / 2 : ℝ) : ℂ) * I -
        (1 + u * I) * (R : ℂ) := by
    rw [hR]; push_cast; ring_nf
  have n2 : ‖((u ^ 3 / 2 : ℝ) : ℂ) * I‖ = |u| ^ 3 / 2 := by simp
  have n3 : ‖(1 + u * I) * (R : ℂ)‖ ≤ 2 * (|u| ^ 3 / 4) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul ((norm_one_add_mul_I_le u).trans (by linarith))
      (abs_exp_neg_sq_div_two_sub_le hu) (abs_nonneg _) (by norm_num)
  rw [hkey]
  refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) n3).trans ?_)
  rw [n2]
  nlinarith [norm_exp_mul_I_sub_quadratic_le hu, pow_nonneg (abs_nonneg u) 3]

/-- **Telescoping.** -/
theorem norm_prod_sub_prod_le {ι : Type*} (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 1) (hb : ∀ i ∈ s, ‖b i‖ ≤ 1) :
    ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    have ha' : ∀ i ∈ s, ‖a i‖ ≤ 1 := fun i hi ↦ ha i (mem_insert_of_mem hi)
    have hb' : ∀ i ∈ s, ‖b i‖ ≤ 1 := fun i hi ↦ hb i (mem_insert_of_mem hi)
    have hA : ‖∏ i ∈ s, a i‖ ≤ 1 := by
      rw [norm_prod]; exact prod_le_one (fun _ _ ↦ norm_nonneg _) ha'
    have e : a j * ∏ i ∈ s, a i - b j * ∏ i ∈ s, b i =
        (a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i) := by ring
    rw [e]
    calc ‖(a j - b j) * ∏ i ∈ s, a i + b j * (∏ i ∈ s, a i - ∏ i ∈ s, b i)‖
        ≤ ‖a j - b j‖ * ‖∏ i ∈ s, a i‖ + ‖b j‖ * ‖∏ i ∈ s, a i - ∏ i ∈ s, b i‖ := by
          refine (norm_add_le _ _).trans ?_
          rw [norm_mul, norm_mul]
      _ ≤ ‖a j - b j‖ * 1 + 1 * ∑ i ∈ s, ‖a i - b i‖ := by
          gcongr
          · exact hb j (mem_insert_self j s)
          · exact ih ha' hb'
      _ = _ := by ring

end Lacunary
