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
import Funktor.Open.P20_1.SmallCases

/-!
# Scottish Book Problem 20.1 over the real numbers: `k₁ = 1` and `kₙ ≥ 3` for `n ≥ 3`

A binary cubic form over `ℝ` has a linear factor (`not_irreducible_binary_cubic`, from a real root
of a cubic, `exists_cubic_root`), and the cubic form `x₀ x₁² - x₂³` is irreducible
(`irreducible_cubicF`).
-/

namespace Funktor.Open.P20_1

open MvPolynomial ScottishBook20_1

section field

variable {K : Type} [Field K]

theorem not_irreducible_mul' {σ : Type} {p q : MvPolynomial σ K}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) : ¬ Irreducible (p * q) := by
  intro h
  rcases h.isUnit_or_isUnit rfl with u | u
  · have := u.map (constantCoeff (R := K) (σ := σ))
    simp [hp] at this
  · have := u.map (constantCoeff (R := K) (σ := σ))
    simp [hq] at this

theorem not_irreducible_const' {σ : Type} (c : K) : ¬ Irreducible (C c : MvPolynomial σ K) := by
  intro h
  by_cases h0 : c = 0
  · rw [h0, C_0] at h
    exact not_irreducible_zero h
  · exact h.not_isUnit ((IsUnit.mk0 c h0).map C)

theorem not_hasIrreducibleRestriction_zero' (n : ℕ) :
    ¬ HasIrreducibleRestriction K (n + 1) 0 := by
  intro h
  obtain ⟨P, hP⟩ := h (X 0) (X_prime (R := K) (i := (0 : Fin (n + 1)))).irreducible
  obtain ⟨c, hc⟩ := C_surjective (Fin 0) (restrict P (X 0 : MvPolynomial (Fin (n + 1)) K))
  rw [← hc] at hP
  exact not_irreducible_const' c hP

end field

theorem real_one : type_of% scottish_book_20_1.variants.real_one := by
  refine ⟨hasIrreducibleRestriction_self ℝ 1, fun k hk ↦ ?_⟩
  by_contra hlt
  obtain rfl : k = 0 := by omega
  exact not_hasIrreducibleRestriction_zero' 0 hk

theorem exists_cubic_root (a b c d : ℝ) (ha : a ≠ 0) :
    ∃ r : ℝ, a * r ^ 3 + b * r ^ 2 + c * r + d = 0 := by
  have key : ∀ B C D : ℝ, ∃ r : ℝ, r ^ 3 + B * r ^ 2 + C * r + D = 0 := by
    intro B C D
    obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (|B| + |C| + |D|) := ⟨_, rfl⟩
    have hM1 : 1 ≤ M := by
      rw [hM]
      linarith [abs_nonneg B, abs_nonneg C, abs_nonneg D]
    have hMM : M ≤ M ^ 2 := by nlinarith
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    have e : (|B| + |C| + |D|) * M ^ 2 = M ^ 3 - M ^ 2 := by
      have : |B| + |C| + |D| = M - 1 := by linarith
      rw [this]
      ring
    have b1 : |B * M ^ 2| ≤ |B| * M ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg M)]
    have c1 : |C * M| ≤ |C| * M ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ M)]
      exact mul_le_mul_of_nonneg_left hMM (abs_nonneg C)
    have d1 : |D| ≤ |D| * M ^ 2 := le_mul_of_one_le_right (abs_nonneg D) hM2
    have hcont : Continuous fun t : ℝ ↦ t ^ 3 + B * t ^ 2 + C * t + D := by fun_prop
    have hpos : (0 : ℝ) ≤ M ^ 3 + B * M ^ 2 + C * M + D := by
      have := (abs_le.mp b1).1
      have := (abs_le.mp c1).1
      have := (abs_le.mp (le_refl |D|)).1
      nlinarith [sq_nonneg M]
    have hneg : (-M) ^ 3 + B * (-M) ^ 2 + C * (-M) + D ≤ 0 := by
      have := (abs_le.mp b1).2
      have := (abs_le.mp c1).1
      have := (abs_le.mp (le_refl |D|)).2
      nlinarith [sq_nonneg M]
    obtain ⟨r, -, hr⟩ := intermediate_value_Icc (by linarith : -M ≤ M) hcont.continuousOn
      (show (0 : ℝ) ∈ Set.Icc ((-M) ^ 3 + B * (-M) ^ 2 + C * (-M) + D)
        (M ^ 3 + B * M ^ 2 + C * M + D) from ⟨hneg, hpos⟩)
    exact ⟨r, hr⟩
  obtain ⟨r, hr⟩ := key (b / a) (c / a) (d / a)
  refine ⟨r, ?_⟩
  have : a * r ^ 3 + b * r ^ 2 + c * r + d = a * (r ^ 3 + b / a * r ^ 2 + c / a * r + d / a) := by
    field_simp
  rw [this, hr, mul_zero]

/-- A binary cubic form over `ℝ` is not irreducible. -/
theorem not_irreducible_binary_cubic (a b c d : ℝ) :
    ¬ Irreducible (C a * X 0 ^ 3 + C b * (X 0 ^ 2 * X 1) + C c * (X 0 * X 1 ^ 2) + C d * X 1 ^ 3 :
      MvPolynomial (Fin 2) ℝ) := by
  by_cases ha : a = 0
  · have : (C a * X 0 ^ 3 + C b * (X 0 ^ 2 * X 1) + C c * (X 0 * X 1 ^ 2) + C d * X 1 ^ 3 :
        MvPolynomial (Fin 2) ℝ) = X 1 * (C b * X 0 ^ 2 + C c * (X 0 * X 1) + C d * X 1 ^ 2) := by
      rw [ha]
      simp
      ring
    rw [this]
    exact not_irreducible_mul' (by simp) (by simp)
  · obtain ⟨r, hr⟩ := exists_cubic_root a b c d ha
    have hd : d = -(a * r ^ 3 + b * r ^ 2 + c * r) := by linarith
    have : (C a * X 0 ^ 3 + C b * (X 0 ^ 2 * X 1) + C c * (X 0 * X 1 ^ 2) + C d * X 1 ^ 3 :
        MvPolynomial (Fin 2) ℝ) = (X 0 - C r * X 1) *
          (C a * X 0 ^ 2 + C (b + a * r) * (X 0 * X 1) + C (c + b * r + a * r ^ 2) * X 1 ^ 2) := by
      rw [hd]
      simp only [map_neg, map_add, map_mul, map_pow]
      ring
    rw [this]
    exact not_irreducible_mul' (by simp) (by simp)

/-- The cubic form `x₀ x₁² - x₂³` in `m + 3` variables. -/
noncomputable def cubicF (m : ℕ) : MvPolynomial (Fin (m + 3)) ℝ :=
  X 0 * X 1 ^ 2 - X 2 ^ 3

theorem irreducible_cubicF (m : ℕ) : Irreducible (cubicF m) := by
  have key : finSuccEquiv ℝ (m + 2) (cubicF m) =
      Polynomial.C (X 0 ^ 2) * Polynomial.X + Polynomial.C (-(X 1 ^ 3)) := by
    have h1 : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
    have h2 : (2 : Fin (m + 3)) = (1 : Fin (m + 2)).succ := rfl
    rw [cubicF, h1, h2]
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_neg]
    ring
  have hX : (X 0 ^ 2 : MvPolynomial (Fin (m + 2)) ℝ) ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hirr : Irreducible (finSuccEquiv ℝ (m + 2) (cubicF m)) := by
    rw [key]
    apply Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff (Polynomial.degree_linear hX)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ,
      add_zero]
    rw [isRelPrime_comm]
    refine IsRelPrime.pow_left ?_
    rw [(X_prime (R := ℝ) (i := (0 : Fin (m + 2)))).irreducible.isRelPrime_iff_not_dvd]
    intro hdvd
    have hdvd' : (X 0 : MvPolynomial (Fin (m + 2)) ℝ) ∣ X 1 :=
      X_prime.dvd_of_dvd_pow ((dvd_neg).mp hdvd)
    obtain ⟨q, hq⟩ := hdvd'
    have := congrArg (eval (fun i : Fin (m + 2) ↦ if i = 0 then (0 : ℝ) else 1)) hq
    simp at this
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℝ (m + 2)).toMulEquiv).mp hirr

theorem real_lower_bound : type_of% scottish_book_20_1.variants.real_lower_bound := by
  intro n hn k hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨P, hP⟩ := hk (cubicF m) (irreducible_cubicF m)
  by_contra hk3
  have hres : restrict P (cubicF m) =
      (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) ^ 2 - (∑ i, C (P i 2) * X i) ^ 3 := by
    simp [restrict, cubicF]
  rw [hres] at hP
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simp at hP
  · have e : (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) ^ 2 - (∑ i, C (P i 2) * X i) ^ 3 =
        (C (P 0 0 * P 0 1 ^ 2 - P 0 2 ^ 3) * X 0) * (X 0 * X 0 : MvPolynomial (Fin 1) ℝ) := by
      simp only [Fin.sum_univ_one, map_sub, map_mul, map_pow]
      ring
    rw [e] at hP
    exact not_irreducible_mul' (by simp) (by simp) hP
  · have e : (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) ^ 2 - (∑ i, C (P i 2) * X i) ^ 3 =
        (C (P 0 0 * P 0 1 ^ 2 - P 0 2 ^ 3) * X 0 ^ 3 +
          C (P 1 0 * P 0 1 ^ 2 + 2 * P 0 0 * P 0 1 * P 1 1 - 3 * P 0 2 ^ 2 * P 1 2) *
            (X 0 ^ 2 * X 1) +
          C (2 * P 1 0 * P 0 1 * P 1 1 + P 0 0 * P 1 1 ^ 2 - 3 * P 0 2 * P 1 2 ^ 2) *
            (X 0 * X 1 ^ 2) +
          C (P 1 0 * P 1 1 ^ 2 - P 1 2 ^ 3) * X 1 ^ 3 : MvPolynomial (Fin 2) ℝ) := by
      simp only [Fin.sum_univ_two, map_sub, map_mul, map_pow, map_add, map_ofNat]
      ring
    rw [e] at hP
    exact not_irreducible_binary_cubic _ _ _ _ hP

/-- The polynomial `x₀ x₁² - 1`. -/
noncomputable def cubicCurve : MvPolynomial (Fin 2) ℝ := X 0 * X 1 ^ 2 - 1

theorem irreducible_cubicCurve : Irreducible cubicCurve := by
  have key : finSuccEquiv ℝ 1 cubicCurve =
      Polynomial.C (X 0 ^ 2) * Polynomial.X + Polynomial.C (-1) := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [cubicCurve, h1]
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_neg,
      map_one]
    ring
  have hX : (X 0 ^ 2 : MvPolynomial (Fin 1) ℝ) ≠ 0 := pow_ne_zero 2 (X_ne_zero 0)
  have hirr : Irreducible (finSuccEquiv ℝ 1 cubicCurve) := by
    rw [key]
    apply Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff (Polynomial.degree_linear hX)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ,
      add_zero]
    exact isUnit_one.neg.isRelPrime_left
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℝ 1).toMulEquiv).mp hirr

theorem not_irreducible_restrict_cubicCurve (P : Fin 1 → Fin 2 → ℝ) :
    ¬ Irreducible (restrict P cubicCurve) := by
  have hres : restrict P cubicCurve = C (P 0 0 * P 0 1 ^ 2) * X 0 ^ 3 - 1 := by
    simp [restrict, cubicCurve]
    ring
  rw [hres]
  by_cases h0 : P 0 0 * P 0 1 ^ 2 = 0
  · rw [h0]
    have : (C 0 * X 0 ^ 3 - 1 : MvPolynomial (Fin 1) ℝ) = C (-1) := by simp
    rw [this]
    exact not_irreducible_const' _
  · obtain ⟨r, hr⟩ := exists_cubic_root (P 0 0 * P 0 1 ^ 2) 0 0 (-1) h0
    have hr1 : P 0 0 * P 0 1 ^ 2 * r ^ 3 = 1 := by linarith
    have hr0 : r ≠ 0 := by
      rintro rfl
      norm_num at hr1
    have hfac : (C (P 0 0 * P 0 1 ^ 2) * X 0 ^ 3 - 1 : MvPolynomial (Fin 1) ℝ) =
        (X 0 - C r) * (C (P 0 0 * P 0 1 ^ 2) * X 0 ^ 2 + C (P 0 0 * P 0 1 ^ 2 * r) * X 0 +
          C (P 0 0 * P 0 1 ^ 2 * r ^ 2)) := by
      have h1 : (1 : MvPolynomial (Fin 1) ℝ) = C (P 0 0 * P 0 1 ^ 2 * r ^ 3) := by
        rw [hr1, C_1]
      rw [h1]
      simp only [map_mul, map_pow]
      ring
    rw [hfac]
    intro h
    rcases h.isUnit_or_isUnit rfl with u | u
    · have := u.map (eval fun _ : Fin 1 ↦ r)
      simp at this
    · obtain ⟨w, -, hw⟩ := isUnit_iff_eq_C_of_isReduced.mp u
      have e0 := congrArg (eval fun _ : Fin 1 ↦ (0 : ℝ)) hw
      have e1 := congrArg (eval fun _ : Fin 1 ↦ r) hw
      simp at e0 e1
      have hc : P 0 0 * P 0 1 ^ 2 * r ^ 2 ≠ 0 := mul_ne_zero h0 (pow_ne_zero 2 hr0)
      apply hc
      nlinarith

theorem real_two : type_of% scottish_book_20_1.variants.real_two := by
  refine ⟨hasIrreducibleRestriction_self ℝ 2, fun k hk ↦ ?_⟩
  by_contra hlt
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact not_hasIrreducibleRestriction_zero' 1 hk
  · obtain ⟨P, hP⟩ := hk cubicCurve irreducible_cubicCurve
    exact not_irreducible_restrict_cubicCurve P hP

end Funktor.Open.P20_1
