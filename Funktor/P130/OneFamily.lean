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
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Moments of one lacunary family

For distinct indices the frequencies `N t` have no vanishing signed sums, so Riesz products
integrate to `1`, `∫₀¹ exp (λ ∑ w_k cos (2π N_{φ k} x)) dx ≤ exp (2λ² ∑ w_k²)` for `|λ w_k| ≤ 1/2`, and
`∫₀¹ (∑ w_k cos (2π N_{φ k} x))^{2s} dx ≤ 4 (2s)! 4^s (∑ w_k²)^s`.
-/

open Complex Real MeasureTheory intervalIntegral Finset

namespace Funktor.P130

/-- A signed sum of distinct frequencies does not vanish. -/
theorem signed_sum_ne_zero {ι : Type*} [Fintype ι] [Nonempty ι] (φ : ι → ℕ)
    (hφ : Function.Injective φ) (ε : ι → Bool) : ∑ t, sgn (ε t) * (N (φ t) : ℤ) ≠ 0 := by
  classical
  obtain ⟨t₁, -, ht₁⟩ := Finset.exists_max_image univ φ univ_nonempty
  have habs : ∀ t, |sgn (ε t) * (N (φ t) : ℤ)| = N (φ t) := fun t ↦ by
    rw [abs_mul]; cases ε t <;> simp [sgn]
  have hsub : (univ.erase t₁).image φ ⊆ range (φ t₁) := by
    intro i hi
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hi
    have h1 := ht₁ t (mem_univ t)
    have h2 : φ t ≠ φ t₁ := fun h ↦ (mem_erase.1 ht).1 (hφ h)
    exact mem_range.2 (lt_of_le_of_ne h1 h2)
  have hlt : |∑ t ∈ univ.erase t₁, sgn (ε t) * (N (φ t) : ℤ)| < N (φ t₁) := by
    calc _ ≤ ∑ t ∈ univ.erase t₁, |sgn (ε t) * (N (φ t) : ℤ)| := Finset.abs_sum_le_sum_abs _ _
      _ = ((∑ i ∈ (univ.erase t₁).image φ, N i : ℕ) : ℤ) := by
          rw [Finset.sum_image (fun a _ b _ h ↦ hφ h)]; push_cast; simp_rw [habs]
      _ ≤ ((∑ i ∈ range (φ t₁), N i : ℕ) : ℤ) := by
          exact_mod_cast Finset.sum_le_sum_of_subset hsub
      _ < N (φ t₁) := by
          have := N_growth (M := 1) (t := φ t₁) (by omega)
          rw [one_mul] at this
          exact_mod_cast this
  rw [← Finset.add_sum_erase _ _ (mem_univ t₁)]
  intro h
  have h' : sgn (ε t₁) * (N (φ t₁) : ℤ) = -∑ t ∈ univ.erase t₁, sgn (ε t) * (N (φ t) : ℤ) := by
    linarith
  have := habs t₁
  rw [h', abs_neg] at this
  omega

/-- Products of cosines of distinct frequencies integrate to zero. -/
theorem integral_prod_cos_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (φ : ι → ℕ) (hφ : Function.Injective φ) :
    ∫ x in (0 : ℝ)..1, ∏ t, Real.cos (2 * π * N (φ t) * x) = 0 := by
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal]
  simp only [Complex.ofReal_prod, Complex.ofReal_zero]
  have hexp : ∀ x : ℝ, ∏ t, (Real.cos (2 * π * N (φ t) * x) : ℂ) =
      ∑ ε : ι → Bool, ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        Complex.exp (2 * π * I * ((∑ t, sgn (ε t) * (N (φ t) : ℤ) : ℤ) : ℂ) * x) := fun x ↦ by
    have := prod_cos_eq (fun t ↦ (N (φ t) : ℤ)) x
    push_cast at this ⊢
    exact this
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_eq_zero fun ε _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, integral_exp_ite, if_neg (signed_sum_ne_zero φ hφ ε),
    mul_zero]

theorem integral_prod_cos_eq_zero' {φ : ℕ → ℕ} {S : Finset ℕ} (hφ : Set.InjOn φ S)
    (hS : S.Nonempty) : ∫ x in (0 : ℝ)..1, ∏ k ∈ S, Real.cos (2 * π * N (φ k) * x) = 0 := by
  have : Nonempty S := hS.to_subtype
  simp_rw [← Finset.prod_coe_sort S]
  exact integral_prod_cos_eq_zero (fun t : S ↦ φ t) fun a b h ↦ Subtype.ext (hφ a.2 b.2 h)

/-- **Riesz products.** -/
theorem integral_prod_one_add_cos {φ : ℕ → ℕ} {K : Finset ℕ} (hφ : Set.InjOn φ K) (y : ℕ → ℝ) :
    ∫ x in (0 : ℝ)..1, ∏ k ∈ K, (1 + y k * Real.cos (2 * π * N (φ k) * x)) = 1 := by
  have hexp : ∀ x : ℝ, ∏ k ∈ K, (1 + y k * Real.cos (2 * π * N (φ k) * x)) =
      ∑ S ∈ K.powerset, (∏ k ∈ S, y k) * ∏ k ∈ S, Real.cos (2 * π * N (φ k) * x) := by
    intro x
    simp_rw [add_comm (1 : ℝ)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun S _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro S hS hne
    rw [intervalIntegral.integral_const_mul, integral_prod_cos_eq_zero'
      (hφ.mono (by simpa using mem_powerset.1 hS)) (nonempty_iff_ne_empty.2 hne), mul_zero]
  · intro h; exact absurd (empty_mem_powerset K) h

theorem exp_le_one_add_mul_exp {y : ℝ} (h1 : -(1 / 2) ≤ y) (h2 : y ≤ 1) :
    Real.exp y ≤ (1 + y) * Real.exp (2 * y ^ 2) := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_le]; constructor <;> linarith)
  have h3 : 1 + 2 * y ^ 2 ≤ Real.exp (2 * y ^ 2) := by linarith [Real.add_one_le_exp (2 * y ^ 2)]
  have h4 : Real.exp y ≤ 1 + y + y ^ 2 := by linarith [le_abs_self (Real.exp y - 1 - y)]
  have h5 : 0 ≤ 1 + y := by linarith
  calc Real.exp y ≤ 1 + y + y ^ 2 := h4
    _ ≤ (1 + y) * (1 + 2 * y ^ 2) := by nlinarith [mul_nonneg (sq_nonneg y) (by linarith : (0:ℝ) ≤ 1 + 2 * y)]
    _ ≤ (1 + y) * Real.exp (2 * y ^ 2) := mul_le_mul_of_nonneg_left h3 h5

/-- **Exponential moments** (sub-Gaussian bound). -/
theorem integral_exp_le {φ : ℕ → ℕ} {K : Finset ℕ} (hφ : Set.InjOn φ K) (w : ℕ → ℝ) (l : ℝ)
    (hl : ∀ k ∈ K, |l * w k| ≤ 1 / 2) :
    ∫ x in (0 : ℝ)..1, Real.exp (l * ∑ k ∈ K, w k * Real.cos (2 * π * N (φ k) * x)) ≤
      Real.exp (2 * l ^ 2 * ∑ k ∈ K, w k ^ 2) := by
  have hpt : ∀ x : ℝ, Real.exp (l * ∑ k ∈ K, w k * Real.cos (2 * π * N (φ k) * x)) ≤
      (∏ k ∈ K, (1 + l * w k * Real.cos (2 * π * N (φ k) * x))) *
        Real.exp (2 * l ^ 2 * ∑ k ∈ K, w k ^ 2) := by
    intro x
    rw [Finset.mul_sum, Real.exp_sum, Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod (fun k _ ↦ (Real.exp_pos _).le) fun k hk ↦ ?_
    set c := Real.cos (2 * π * N (φ k) * x)
    have hc : |c| ≤ 1 := Real.abs_cos_le_one _
    have hy : |l * w k * c| ≤ 1 / 2 := by
      rw [abs_mul]; nlinarith [hl k hk, abs_nonneg (l * w k), abs_nonneg c]
    have hy' := abs_le.1 hy
    have hc2 : c ^ 2 ≤ 1 := by nlinarith [sq_abs c, abs_nonneg c]
    calc Real.exp (l * (w k * c)) = Real.exp (l * w k * c) := by ring_nf
      _ ≤ (1 + l * w k * c) * Real.exp (2 * (l * w k * c) ^ 2) :=
          exp_le_one_add_mul_exp (by linarith) (by linarith)
      _ ≤ (1 + l * w k * c) * Real.exp (2 * l ^ 2 * w k ^ 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by linarith)
          have : (l * w k * c) ^ 2 = l ^ 2 * w k ^ 2 * c ^ 2 := by ring
          rw [this]
          nlinarith [mul_nonneg (sq_nonneg l) (sq_nonneg (w k))]
  calc _ ≤ ∫ x in (0 : ℝ)..1, (∏ k ∈ K, (1 + l * w k * Real.cos (2 * π * N (φ k) * x))) *
        Real.exp (2 * l ^ 2 * ∑ k ∈ K, w k ^ 2) :=
        intervalIntegral.integral_mono_on (by norm_num)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ hpt x
    _ = _ := by
        rw [intervalIntegral.integral_mul_const, integral_prod_one_add_cos hφ (fun k ↦ l * w k),
          one_mul]

theorem pow_le_factorial_mul_exp (z : ℝ) (s : ℕ) :
    z ^ (2 * s) ≤ (2 * s).factorial * (Real.exp z + Real.exp (-z)) := by
  have h1 := Real.pow_div_factorial_le_exp (x := |z|) (abs_nonneg z) (2 * s)
  have h2 : Real.exp |z| ≤ Real.exp z + Real.exp (-z) := by
    rcases abs_cases z with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;>
      linarith [Real.exp_pos z, Real.exp_pos (-z)]
  have h3 : z ^ (2 * s) = |z| ^ (2 * s) := by rw [pow_mul, pow_mul, sq_abs]
  have hf : (0 : ℝ) < (2 * s).factorial := by exact_mod_cast Nat.factorial_pos _
  rw [h3]
  rw [div_le_iff₀ hf] at h1
  nlinarith

/-- **Moments of one family.** -/
theorem integral_pow_le {φ : ℕ → ℕ} {K : Finset ℕ} (hφ : Set.InjOn φ K) (w : ℕ → ℝ) {s : ℕ}
    (hs : 0 < s) :
    ∫ x in (0 : ℝ)..1, (∑ k ∈ K, w k * Real.cos (2 * π * N (φ k) * x)) ^ (2 * s) ≤
      4 * (2 * s).factorial * 4 ^ s * (∑ k ∈ K, w k ^ 2) ^ s := by
  set σ2 := ∑ k ∈ K, w k ^ 2
  have hσ0 : 0 ≤ σ2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hw : ∀ k ∈ K, w k = 0 := fun k hk ↦
      pow_eq_zero_iff two_ne_zero |>.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0.symm k hk
    have : ∀ x : ℝ, ∑ k ∈ K, w k * Real.cos (2 * π * N (φ k) * x) = 0 := fun x ↦
      sum_eq_zero fun k hk ↦ by rw [hw k hk, zero_mul]
    simp_rw [this]
    rw [← h0]
    simp [hs.ne']
  set σ := Real.sqrt σ2
  have hσ : 0 < σ := Real.sqrt_pos.2 hpos
  have hσsq : σ ^ 2 = σ2 := Real.sq_sqrt hσ0
  set l := 1 / (2 * σ)
  have hl0 : 0 < l := by positivity
  have hl : ∀ k ∈ K, |l * w k| ≤ 1 / 2 := by
    intro k hk
    have hwk : |w k| ≤ σ := Real.abs_le_sqrt (single_le_sum (fun _ _ ↦ sq_nonneg _) hk)
    rw [abs_mul, abs_of_pos hl0]
    calc l * |w k| ≤ l * σ := mul_le_mul_of_nonneg_left hwk hl0.le
      _ = 1 / 2 := by simp only [l]; field_simp
  have hl' : ∀ k ∈ K, |(-l) * w k| ≤ 1 / 2 := fun k hk ↦ by
    rw [neg_mul, abs_neg]; exact hl k hk
  have h2 : 2 * l ^ 2 * σ2 = 1 / 2 := by rw [← hσsq]; simp only [l]; field_simp
  have hE := integral_exp_le hφ w l hl
  have hE' := integral_exp_le hφ w (-l) hl'
  rw [neg_sq, h2] at hE'
  rw [h2] at hE
  set S : ℝ → ℝ := fun x ↦ ∑ k ∈ K, w k * Real.cos (2 * π * N (φ k) * x)
  have hScont : Continuous S := by fun_prop
  have hpt : ∀ x, S x ^ (2 * s) ≤
      (2 * σ) ^ (2 * s) * (2 * s).factorial * (Real.exp (l * S x) + Real.exp (-l * S x)) := by
    intro x
    have := pow_le_factorial_mul_exp (l * S x) s
    rw [mul_pow, ← neg_mul] at this
    have hlp : l ^ (2 * s) * (2 * σ) ^ (2 * s) = 1 := by
      rw [← mul_pow]; simp only [l]; field_simp; simp
    calc S x ^ (2 * s) = (2 * σ) ^ (2 * s) * (l ^ (2 * s) * S x ^ (2 * s)) := by
          rw [← mul_assoc, mul_comm ((2 * σ) ^ (2 * s)), hlp, one_mul]
      _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left this (by positivity)
  have hint : ∫ x in (0 : ℝ)..1, S x ^ (2 * s) ≤
      (2 * σ) ^ (2 * s) * (2 * s).factorial * (2 * Real.exp (1 / 2)) := by
    calc _ ≤ ∫ x in (0 : ℝ)..1,
          (2 * σ) ^ (2 * s) * (2 * s).factorial * (Real.exp (l * S x) + Real.exp (-l * S x)) :=
          intervalIntegral.integral_mono_on (by norm_num)
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _) fun x _ ↦ hpt x
      _ = (2 * σ) ^ (2 * s) * (2 * s).factorial *
          ((∫ x in (0 : ℝ)..1, Real.exp (l * S x)) + ∫ x in (0 : ℝ)..1, Real.exp (-l * S x)) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
            (Continuous.intervalIntegrable (by fun_prop) _ _)
            (Continuous.intervalIntegrable (by fun_prop) _ _)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          linarith
  have he : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have hpow : (2 * σ) ^ (2 * s) = 4 ^ s * σ2 ^ s := by
    rw [← hσsq, pow_mul, mul_pow, mul_pow]; norm_num
  calc _ ≤ (2 * σ) ^ (2 * s) * (2 * s).factorial * (2 * Real.exp (1 / 2)) := hint
    _ ≤ (2 * σ) ^ (2 * s) * (2 * s).factorial * 4 := by gcongr; linarith
    _ = _ := by rw [hpow]; ring

end Funktor.P130
