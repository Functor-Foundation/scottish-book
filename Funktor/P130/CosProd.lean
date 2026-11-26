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
import FormalConjecturesForMathlib.Probability.Lacunary.Riesz

/-!
# Integrals of products of cosines

`∫₀¹ ∏_{t < m} cos (2π a_t x) dx = 2^{-m} #{ε ∈ {±1}^m : ∑ ε_t a_t = 0}` for integers `a_t`, and a
dissociation lemma: for a sequence growing fast from `t₀` on, a vanishing combination with small
total coefficient has zero coefficients from `t₀` on.
-/

open Complex Real MeasureTheory intervalIntegral Finset

namespace Funktor.P130

/-- The sign of a boolean. -/
def sgn (b : Bool) : ℤ := if b then 1 else -1

theorem cos_eq_sum_bool (θ : ℝ) :
    (Real.cos θ : ℂ) = ∑ b : Bool, Complex.exp ((sgn b * θ : ℝ) * I) / 2 := by
  rw [Fintype.sum_bool, Complex.ofReal_cos, Complex.cos]
  simp only [sgn, if_true, Bool.false_eq_true, if_false]
  push_cast
  ring_nf

/-- A product of cosines as a sum of exponentials. -/
theorem prod_cos_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℤ) (x : ℝ) :
    ∏ t, (Real.cos (2 * π * a t * x) : ℂ) =
      ∑ ε : ι → Bool, ((2 : ℂ) ^ Fintype.card ι)⁻¹ *
        Complex.exp (2 * π * I * ((∑ t, sgn (ε t) * a t : ℤ) : ℂ) * x) := by
  simp_rw [cos_eq_sum_bool]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [Finset.prod_div_distrib, prod_const, card_univ, ← Complex.exp_sum, div_eq_inv_mul]
  congr 2
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  ring

theorem integral_exp_ite (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Complex.exp (2 * π * I * m * x) = if m = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp
  · exact Lacunary.integral_exp_int _ h

/-- **Products of cosines.** -/
theorem integral_prod_cos {m : ℕ} (a : Fin m → ℤ) :
    ∫ x in (0 : ℝ)..1, ∏ t, (Real.cos (2 * π * a t * x) : ℂ) =
      ((2 : ℂ) ^ m)⁻¹ * ((univ.filter fun ε : Fin m → Bool ↦ ∑ t, sgn (ε t) * a t = 0).card : ℂ) := by
  have hexp : ∀ x : ℝ, ∏ t, (Real.cos (2 * π * a t * x) : ℂ) =
      ∑ ε : Fin m → Bool, ((2 : ℂ) ^ m)⁻¹ *
        Complex.exp (2 * π * I * ((∑ t, sgn (ε t) * a t : ℤ) : ℂ) * x) := by
    intro x; rw [prod_cos_eq, Fintype.card_fin]
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun ε _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  simp_rw [intervalIntegral.integral_const_mul]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun ε _ ↦ ?_
  rw [integral_exp_ite]
  split_ifs <;> simp

/-- **Dissociation.** If from `t₀` on every `N t` exceeds `M` times the sum of the earlier ones, a
vanishing combination with total coefficient at most `M` has zero coefficients from `t₀` on. -/
theorem coeff_eq_zero_of_sum_eq_zero {N : ℕ → ℕ} {M t₀ : ℕ}
    (hN : ∀ t, t₀ ≤ t → M * ∑ i ∈ range t, N i < N t) (S : Finset ℕ) (δ : ℕ → ℤ)
    (hδ : ∑ i ∈ S, |δ i| ≤ M) (h0 : ∑ i ∈ S, δ i * N i = 0) :
    ∀ i ∈ S, t₀ ≤ i → δ i = 0 := by
  by_contra hcon
  push Not at hcon
  set T := S.filter fun i ↦ t₀ ≤ i ∧ δ i ≠ 0 with hT
  have hTne : T.Nonempty := by
    obtain ⟨i, hi, hti, hδi⟩ := hcon
    exact ⟨i, mem_filter.2 ⟨hi, hti, hδi⟩⟩
  set t := T.max' hTne
  have htT : t ∈ T := T.max'_mem hTne
  obtain ⟨htS, htt₀, hδt⟩ := mem_filter.1 htT
  -- the terms above `t` vanish
  have habove : ∀ i ∈ S, t < i → δ i = 0 := by
    intro i hi hit
    by_contra h
    have : i ∈ T := mem_filter.2 ⟨hi, htt₀.trans hit.le, h⟩
    exact absurd (T.le_max' i this) (not_le.2 hit)
  -- split the sum at `t`
  have hsplit : δ t * N t = -∑ i ∈ S.filter (· < t), δ i * N i := by
    have h1 : ∑ i ∈ S, δ i * N i = δ t * N t + ∑ i ∈ S.filter (· < t), δ i * N i := by
      rw [← Finset.sum_filter_add_sum_filter_not S (· < t)]
      rw [show S.filter (fun i ↦ ¬ i < t) = insert t ((S.filter fun i ↦ ¬ i < t).erase t) by
        rw [insert_erase (mem_filter.2 ⟨htS, lt_irrefl t⟩)]]
      rw [sum_insert (notMem_erase t _)]
      have : ∑ i ∈ (S.filter fun i ↦ ¬ i < t).erase t, δ i * N i = 0 := by
        refine sum_eq_zero fun i hi ↦ ?_
        obtain ⟨hne, hi'⟩ := mem_erase.1 hi
        obtain ⟨hiS, hit⟩ := mem_filter.1 hi'
        rw [habove i hiS (lt_of_le_of_ne (not_lt.1 hit) (Ne.symm hne)), zero_mul]
      rw [this]; ring
    linarith
  have hbound : |∑ i ∈ S.filter (· < t), δ i * N i| ≤ M * ∑ i ∈ range t, N i := by
    calc |∑ i ∈ S.filter (· < t), δ i * N i| ≤ ∑ i ∈ S.filter (· < t), |δ i| * N i := by
          refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun i _ ↦ ?_))
          rw [abs_mul, Nat.abs_cast]
      _ ≤ ∑ i ∈ S.filter (· < t), |δ i| * ((∑ j ∈ range t, N j : ℕ) : ℤ) := by
          refine sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hit := (mem_filter.1 hi).2
          exact_mod_cast single_le_sum (f := N) (fun _ _ ↦ Nat.zero_le _) (mem_range.2 hit)
      _ ≤ (∑ i ∈ S, |δ i|) * ((∑ j ∈ range t, N j : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          exact mul_le_mul_of_nonneg_right
            (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ ↦ abs_nonneg _)
            (by positivity)
      _ ≤ M * ∑ i ∈ range t, N i := by
          push_cast
          exact mul_le_mul_of_nonneg_right hδ (by positivity)
  have hlt := hN t htt₀
  have h1 : (N t : ℤ) ≤ |δ t * N t| := by
    rw [abs_mul, Nat.abs_cast]
    have : 1 ≤ |δ t| := Int.one_le_abs hδt
    nlinarith [Nat.cast_nonneg (α := ℤ) (N t)]
  rw [hsplit, abs_neg] at h1
  have : (M : ℤ) * ∑ i ∈ range t, (N i : ℤ) < N t := by exact_mod_cast hlt
  push_cast at hbound
  linarith

/-- The sequence of frequencies: `N t = 4 (t + 1) (N 0 + ⋯ + N (t - 1)) + 1`. -/
def partialN : ℕ → ℕ
  | 0 => 0
  | t + 1 => partialN t + (4 * (t + 1) * partialN t + 1)

/-- The frequencies. -/
def N (t : ℕ) : ℕ := 4 * (t + 1) * partialN t + 1

theorem partialN_eq (t : ℕ) : partialN t = ∑ i ∈ range t, N i := by
  induction t with
  | zero => rfl
  | succ t ih => rw [partialN, sum_range_succ, ← ih, N]

theorem N_pos (t : ℕ) : 0 < N t := Nat.succ_pos _

theorem N_growth {M t : ℕ} (hM : M ≤ 4 * (t + 1)) : M * ∑ i ∈ range t, N i < N t := by
  rw [← partialN_eq, N]
  exact Nat.lt_succ_of_le (Nat.mul_le_mul_right _ hM)

end Funktor.P130
