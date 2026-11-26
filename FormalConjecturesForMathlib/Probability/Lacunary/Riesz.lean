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

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Riesz products without resonances

If `r` is super-increasing on a finite set `F` (every `r k`, `k ∈ F`, exceeds the sum of the `r j`
with `j ∈ F`, `j < k`), then no signed sum `∑_{k ∈ S} ±r k` over a nonempty `S ⊆ F` vanishes, so
`∫₀¹ ∏_{k ∈ S} sin (2π r_k x) dx = 0` for `S ≠ ∅` and `∫₀¹ ∏_{k ∈ F} (1 + c sin (2π r_k x)) dx = 1`.
The non-vanishing (`signed_sum_ne_zero`) combines `SuperInc.sum_erase_max'_lt` (the largest element
dominates the others) with `sum_sub_sum_sdiff_ne_zero` (a dominating term makes every signed sum
nonzero), via `Finset.sum_le_sum_erase_of_subset`.
The expansion `prod_sin_eq` of a product of sines into exponentials uses
`Complex.prod_exp_div_const`, `Complex.prod_neg_exp_div_const` and `exp_sum_mul_exp_neg_sum`.
Used for the central limit theorem for lacunary sums (`Lacunary.tendsto_law`).
-/

@[expose] public section

open Complex Real MeasureTheory intervalIntegral Finset

namespace Lacunary

/-- `r` is super-increasing on `F`. -/
def SuperInc (r : ℕ → ℕ) (F : Finset ℕ) : Prop :=
  ∀ k ∈ F, ∑ j ∈ F.filter (· < k), r j < r k

theorem integral_exp_int (m : ℤ) (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * I * m * x) = 0 := by
  have hc : (2 * π * I * m : ℂ) ≠ 0 := by
    have : (m : ℂ) ≠ 0 := by exact_mod_cast hm
    simp [Real.pi_ne_zero, I_ne_zero, this]
  have := integral_exp_mul_complex (a := 0) (b := 1) hc
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero] at this
  rw [this]
  have h1 : Complex.exp (2 * π * I * m) = 1 := by
    rw [show (2 * π * I * m : ℂ) = m * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I]
  simp [h1]

/- ### Signed sums dominated by one term -/

/-- A sum of nonnegative terms over a subset of `s` avoiding `a` is at most the sum over
`s.erase a`. -/
theorem _root_.Finset.sum_le_sum_erase_of_subset {ι β : Type*} [AddCommMonoid β] [PartialOrder β]
    [IsOrderedAddMonoid β] {f : ι → β} (hf : ∀ i, 0 ≤ f i) [DecidableEq ι] {s t : Finset ι}
    {a : ι} (ht : t ⊆ s) (ha : a ∉ t) : ∑ i ∈ t, f i ≤ ∑ i ∈ s.erase a, f i :=
  sum_le_sum_of_subset_of_nonneg (fun _ hi ↦ mem_erase.2 ⟨fun h ↦ ha (h ▸ hi), ht hi⟩)
    fun i _ _ ↦ hf i

/-- If a term `f M`, `M ∈ S`, exceeds the sum of the other (nonnegative) terms over `S`, then no
signed sum `∑_{k ∈ T} f k - ∑_{k ∈ S \ T} f k` with `T ⊆ S` vanishes. -/
theorem sum_sub_sum_sdiff_ne_zero {f : ℕ → ℤ} (hf : ∀ i, 0 ≤ f i) {S T : Finset ℕ} {M : ℕ}
    (hMS : M ∈ S) (hlt : ∑ j ∈ S.erase M, f j < f M) (hT : T ⊆ S) :
    ∑ k ∈ T, f k - ∑ k ∈ S \ T, f k ≠ 0 := by
  by_cases hMT : M ∈ T
  · have h1 := single_le_sum (fun i _ ↦ hf i) hMT
    have h2 := sum_le_sum_erase_of_subset hf (sdiff_subset (s := S) (t := T))
      fun h ↦ (mem_sdiff.1 h).2 hMT
    omega
  · have h1 := single_le_sum (fun i _ ↦ hf i) (mem_sdiff.2 ⟨hMS, hMT⟩)
    have h2 := sum_le_sum_erase_of_subset hf hT hMT
    omega

/-- On a super-increasing set, the largest element of a nonempty subset `S` exceeds the sum of
the other elements of `S`. -/
theorem SuperInc.sum_erase_max'_lt {r : ℕ → ℕ} {F S : Finset ℕ} (hF : SuperInc r F)
    (hS : S ⊆ F) (hne : S.Nonempty) :
    ∑ j ∈ S.erase (S.max' hne), (r j : ℤ) < r (S.max' hne) := by
  have hsub : S.erase (S.max' hne) ⊆ F.filter (· < S.max' hne) := fun j hj ↦
    mem_filter.2 ⟨hS (mem_of_mem_erase hj),
      lt_of_le_of_ne (S.le_max' j (mem_of_mem_erase hj)) (ne_of_mem_erase hj)⟩
  calc ∑ j ∈ S.erase (S.max' hne), (r j : ℤ) ≤ ∑ j ∈ F.filter (· < S.max' hne), (r j : ℤ) :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ < r (S.max' hne) := by exact_mod_cast hF _ (hS (S.max'_mem hne))

/-- A signed sum over a nonempty subset of a super-increasing set does not vanish. -/
theorem signed_sum_ne_zero {r : ℕ → ℕ} {F S T : Finset ℕ} (hF : SuperInc r F) (hS : S ⊆ F)
    (hne : S.Nonempty) (hT : T ⊆ S) :
    (∑ k ∈ T, (r k : ℤ)) - ∑ k ∈ S \ T, (r k : ℤ) ≠ 0 := by
  exact sum_sub_sum_sdiff_ne_zero (fun _ ↦ by positivity) (S.max'_mem hne)
    (hF.sum_erase_max'_lt hS hne) hT

/-- The sine as a sum of two exponentials. -/
theorem sin_eq_exp (θ : ℝ) :
    (Real.sin θ : ℂ) = Complex.exp (θ * I) / (2 * I) + (-(Complex.exp (-(θ * I))) / (2 * I)) := by
  rw [Complex.ofReal_sin, Complex.sin, neg_mul]
  field_simp
  linear_combination (Complex.exp (-(θ * I)) - Complex.exp (θ * I)) * Complex.I_sq

/-- A product of quotients `e^{f k} / c` is `(1 / c)^{#s} e^{∑ f k}`. -/
theorem _root_.Complex.prod_exp_div_const {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    ∏ k ∈ s, Complex.exp (f k) / c = (1 / c) ^ s.card * Complex.exp (∑ k ∈ s, f k) := by
  rw [Complex.exp_sum, Finset.prod_div_distrib, Finset.prod_const, div_eq_mul_inv, one_div,
    inv_pow, mul_comm]

/-- A product of quotients `-e^{f k} / c` is `(-1 / c)^{#s} e^{∑ f k}`. -/
theorem _root_.Complex.prod_neg_exp_div_const {ι : Type*} (s : Finset ι) (f : ι → ℂ) (c : ℂ) :
    ∏ k ∈ s, -Complex.exp (f k) / c = (-1 / c) ^ s.card * Complex.exp (∑ k ∈ s, f k) := by
  rw [Complex.exp_sum, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  ring

/-- The phases `e^{i θ_k}` over `T` and `e^{-i θ_k}` over `U`, with `θ_k = 2π r_k x`, multiply to
`e^{2π i m x}` for the integer `m = ∑_{k ∈ T} r k - ∑_{k ∈ U} r k`. -/
theorem exp_sum_mul_exp_neg_sum (r : ℕ → ℕ) (T U : Finset ℕ) (x : ℝ) :
    Complex.exp (∑ k ∈ T, ↑(2 * π * r k * x) * I) *
      Complex.exp (∑ k ∈ U, -(↑(2 * π * r k * x) * I)) =
      Complex.exp (2 * π * I * (((∑ k ∈ T, (r k : ℤ)) - ∑ k ∈ U, (r k : ℤ) : ℤ) : ℂ) * x) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  simp only [Finset.sum_neg_distrib, ← Finset.sum_mul]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  ring

/-- A product of sines as a sum of exponentials. -/
theorem prod_sin_eq (r : ℕ → ℕ) (S : Finset ℕ) (x : ℝ) :
    ∏ k ∈ S, (Real.sin (2 * π * r k * x) : ℂ) =
      ∑ T ∈ S.powerset, (1 / (2 * I)) ^ T.card * (-1 / (2 * I)) ^ (S \ T).card *
        Complex.exp
          (2 * π * I * (((∑ k ∈ T, (r k : ℤ)) - ∑ k ∈ S \ T, (r k : ℤ) : ℤ) : ℂ) * x) := by
  simp_rw [sin_eq_exp]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [Complex.prod_exp_div_const, Complex.prod_neg_exp_div_const, ← exp_sum_mul_exp_neg_sum]
  ring

theorem integral_prod_sin_eq_zero {r : ℕ → ℕ} {F S : Finset ℕ} (hF : SuperInc r F) (hS : S ⊆ F)
    (hne : S.Nonempty) :
    ∫ x in (0 : ℝ)..1, ∏ k ∈ S, (Real.sin (2 * π * r k * x) : ℂ) = 0 := by
  simp_rw [prod_sin_eq]
  rw [intervalIntegral.integral_finsetSum fun T _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  refine Finset.sum_eq_zero fun T hT ↦ ?_
  rw [intervalIntegral.integral_const_mul,
    integral_exp_int _ (signed_sum_ne_zero hF hS hne (mem_powerset.1 hT)), mul_zero]

/-- **Riesz products without resonances.** -/
theorem integral_prod_one_add {r : ℕ → ℕ} {F : Finset ℕ} (hF : SuperInc r F) (c : ℂ) :
    ∫ x in (0 : ℝ)..1, ∏ k ∈ F, (1 + c * Real.sin (2 * π * r k * x)) = 1 := by
  have hexp : ∀ x : ℝ, ∏ k ∈ F, (1 + c * Real.sin (2 * π * r k * x)) =
      ∑ T ∈ F.powerset, c ^ T.card * ∏ k ∈ T, (Real.sin (2 * π * r k * x) : ℂ) := by
    intro x
    simp_rw [add_comm (1 : ℂ)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun T _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  rw [Finset.sum_eq_single ∅]
  · simp
  · intro T hT hne
    rw [intervalIntegral.integral_const_mul,
      integral_prod_sin_eq_zero hF (mem_powerset.1 hT) (nonempty_iff_ne_empty.2 hne), mul_zero]
  · intro h; exact absurd (empty_mem_powerset F) h

end Lacunary
