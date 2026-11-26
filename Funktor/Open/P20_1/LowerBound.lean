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
import FormalConjectures.ScottishBook.«20_1»

/-!
# Scottish Book Problem 20.1: the lower bound `k_n ≥ 3` over `ℂ`

The quadratic form `x₀ x₁ - x₂²` is irreducible in `n ≥ 3` variables, and its restriction to the
span of at most two points is a binary quadratic form, which over `ℂ` is a product of two linear
forms (or zero), hence not irreducible.
-/

namespace Funktor.Open.P20_1

open MvPolynomial ScottishBook20_1

/-- A product of two polynomials vanishing at the origin is not irreducible. -/
theorem not_irreducible_mul {σ : Type} {p q : MvPolynomial σ ℂ}
    (hp : constantCoeff p = 0) (hq : constantCoeff q = 0) : ¬ Irreducible (p * q) := by
  intro h
  rcases h.isUnit_or_isUnit rfl with u | u
  · have := u.map (constantCoeff (R := ℂ) (σ := σ))
    simp [hp] at this
  · have := u.map (constantCoeff (R := ℂ) (σ := σ))
    simp [hq] at this

/-- A binary quadratic form over `ℂ` is not irreducible. -/
theorem not_irreducible_binary_quadratic (a b c : ℂ) :
    ¬ Irreducible (C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℂ) := by
  by_cases ha : a = 0
  · have : (C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        X 1 * (C b * X 0 + C c * X 1) := by
      rw [ha]; simp; ring
    rw [this]
    exact not_irreducible_mul (by simp) (by simp)
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (b ^ 2 - 4 * a * c)
    set r₁ := (-b + s) / (2 * a) with hr₁
    set r₂ := (-b - s) / (2 * a) with hr₂
    have hb : b = -(a * (r₁ + r₂)) := by rw [hr₁, hr₂]; field_simp; ring
    have hc : c = a * (r₁ * r₂) := by
      rw [hr₁, hr₂]; field_simp; linear_combination -hs
    have : (C a * X 0 ^ 2 + C b * (X 0 * X 1) + C c * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) =
        (C a * (X 0 - C r₁ * X 1)) * (X 0 - C r₂ * X 1) := by
      rw [hb, hc]; simp only [map_neg, map_mul, map_add]; ring
    rw [this]
    exact not_irreducible_mul (by simp) (by simp)

/-- The quadratic form `x₀ x₁ - x₂²` in `m + 3` variables. -/
noncomputable def quadric (m : ℕ) : MvPolynomial (Fin (m + 3)) ℂ :=
  X 0 * X 1 - X 2 ^ 2

theorem irreducible_quadric (m : ℕ) : Irreducible (quadric m) := by
  have key : finSuccEquiv ℂ (m + 2) (quadric m) =
      Polynomial.C (X 0) * Polynomial.X + Polynomial.C (-(X 1 ^ 2)) := by
    have h1 : (1 : Fin (m + 3)) = (0 : Fin (m + 2)).succ := rfl
    have h2 : (2 : Fin (m + 3)) = (1 : Fin (m + 2)).succ := rfl
    rw [quadric, h1, h2]
    simp only [map_sub, map_mul, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_neg]
    ring
  have hX : (X 0 : MvPolynomial (Fin (m + 2)) ℂ) ≠ 0 := X_ne_zero 0
  have hirr : Irreducible (finSuccEquiv ℂ (m + 2) (quadric m)) := by
    rw [key]
    apply Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff (Polynomial.degree_linear hX)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ,
      add_zero]
    rw [isRelPrime_comm,
      (X_prime (R := ℂ) (i := (0 : Fin (m + 2)))).irreducible.isRelPrime_iff_not_dvd]
    intro hdvd
    have hdvd' : (X 0 : MvPolynomial (Fin (m + 2)) ℂ) ∣ X 1 :=
      X_prime.dvd_of_dvd_pow ((dvd_neg).mp hdvd)
    obtain ⟨q, hq⟩ := hdvd'
    have := congrArg (eval (fun i : Fin (m + 2) ↦ if i = 0 then (0 : ℂ) else 1)) hq
    simp at this
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℂ (m + 2)).toMulEquiv).mp hirr

/-- Scottish Book Problem 20.1, lower bound over `ℂ`, as stated in
`FormalConjectures/ScottishBook/20_1.lean`. -/
theorem lower_bound : type_of% scottish_book_20_1.variants.lower_bound := by
  intro n hn k hk
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨P, hP⟩ := hk (quadric m) (irreducible_quadric m)
  by_contra hk3
  have hres : restrict P (quadric m) =
      (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) - (∑ i, C (P i 2) * X i) ^ 2 := by
    simp [restrict, quadric]
  rw [hres] at hP
  have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk' with rfl | rfl | rfl
  · simp at hP
  · have e : (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) - (∑ i, C (P i 2) * X i) ^ 2 =
        (C (P 0 0 * P 0 1 - P 0 2 ^ 2) * X 0) * (X 0 : MvPolynomial (Fin 1) ℂ) := by
      simp only [Fin.sum_univ_one, map_sub, map_mul, map_pow]
      ring
    rw [e] at hP
    exact not_irreducible_mul (by simp) (by simp) hP
  · have e : (∑ i, C (P i 0) * X i) * (∑ i, C (P i 1) * X i) - (∑ i, C (P i 2) * X i) ^ 2 =
        (C (P 0 0 * P 0 1 - P 0 2 ^ 2) * X 0 ^ 2 +
          C (P 0 0 * P 1 1 + P 1 0 * P 0 1 - 2 * P 0 2 * P 1 2) * (X 0 * X 1) +
          C (P 1 0 * P 1 1 - P 1 2 ^ 2) * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ) := by
      simp only [Fin.sum_univ_two, map_sub, map_mul, map_pow, map_add, map_ofNat]
      ring
    rw [e] at hP
    exact not_irreducible_binary_quadratic _ _ _ hP

end Funktor.Open.P20_1

#print axioms Funktor.Open.P20_1.lower_bound
