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
import Funktor.Open.P20_1.LowerBound

/-!
# Scottish Book Problem 20.1: the values `k₁ = 1` and `k₂ = 2` over `ℂ`

* `hasIrreducibleRestriction_self`: `n` points always suffice in `n` variables (take the
  coordinate vectors).
* `k_one`, `k_two`: the smallest admissible numbers of points for one and two variables.
-/

namespace Funktor.Open.P20_1

open MvPolynomial ScottishBook20_1

theorem restrict_id {K : Type} [CommRing K] {n : ℕ} (f : MvPolynomial (Fin n) K) :
    restrict (fun i j ↦ if i = j then (1 : K) else 0) f = f := by
  unfold restrict
  have h : (fun j : Fin n ↦ ∑ i, C (if i = j then (1 : K) else 0) * X i) = X := by
    funext j
    rw [Finset.sum_eq_single j (fun i _ hij ↦ by simp [hij]) (by simp)]
    simp
  rw [h, bind₁_X_left]
  rfl

theorem hasIrreducibleRestriction_self (K : Type) [Field K] (n : ℕ) :
    HasIrreducibleRestriction K n n :=
  fun f hf ↦ ⟨_, by rw [restrict_id]; exact hf⟩

theorem not_irreducible_const {σ : Type} (c : ℂ) : ¬ Irreducible (C c : MvPolynomial σ ℂ) := by
  intro h
  by_cases h0 : c = 0
  · rw [h0, C_0] at h
    exact not_irreducible_zero h
  · exact h.not_isUnit ((IsUnit.mk0 c h0).map C)

theorem not_irreducible_fin_zero (p : MvPolynomial (Fin 0) ℂ) : ¬ Irreducible p := by
  obtain ⟨c, rfl⟩ := C_surjective (Fin 0) p
  exact not_irreducible_const c

theorem not_hasIrreducibleRestriction_zero (n : ℕ) :
    ¬ HasIrreducibleRestriction ℂ (n + 1) 0 := by
  intro h
  obtain ⟨P, hP⟩ := h (X 0) (X_prime (R := ℂ) (i := (0 : Fin (n + 1)))).irreducible
  exact not_irreducible_fin_zero _ hP

theorem k_one : type_of% scottish_book_20_1.variants.one := by
  refine ⟨hasIrreducibleRestriction_self ℂ 1, fun k hk ↦ ?_⟩
  by_contra hlt
  obtain rfl : k = 0 := by omega
  exact not_hasIrreducibleRestriction_zero 0 hk

/-- The polynomial `x₀ x₁ - 1`. -/
noncomputable def hyperbola : MvPolynomial (Fin 2) ℂ := X 0 * X 1 - 1

theorem irreducible_hyperbola : Irreducible hyperbola := by
  have key : finSuccEquiv ℂ 1 hyperbola =
      Polynomial.C (X 0) * Polynomial.X + Polynomial.C (-1) := by
    have h1 : (1 : Fin 2) = (0 : Fin 1).succ := rfl
    rw [hyperbola, h1]
    simp only [map_sub, map_mul, finSuccEquiv_X_zero, finSuccEquiv_X_succ, map_neg, map_one]
    ring
  have hX : (X 0 : MvPolynomial (Fin 1) ℂ) ≠ 0 := X_ne_zero 0
  have hirr : Irreducible (finSuccEquiv ℂ 1 hyperbola) := by
    rw [key]
    apply Polynomial.irreducible_of_degree_eq_one_of_isRelPrime_coeff (Polynomial.degree_linear hX)
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_zero, mul_zero,
      Polynomial.coeff_C_zero, zero_add, Polynomial.coeff_X_one, mul_one, Polynomial.coeff_C_succ,
      add_zero]
    exact isUnit_one.neg.isRelPrime_left
  exact (MulEquiv.irreducible_iff (finSuccEquiv ℂ 1).toMulEquiv).mp hirr

theorem not_irreducible_restrict_hyperbola (P : Fin 1 → Fin 2 → ℂ) :
    ¬ Irreducible (restrict P hyperbola) := by
  have hres : restrict P hyperbola = C (P 0 0 * P 0 1) * X 0 ^ 2 - 1 := by
    simp [restrict, hyperbola]
    ring
  rw [hres]
  by_cases h0 : P 0 0 * P 0 1 = 0
  · rw [h0]
    have : (C 0 * X 0 ^ 2 - 1 : MvPolynomial (Fin 1) ℂ) = C (-1) := by simp
    rw [this]
    exact not_irreducible_const _
  · obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (P 0 0 * P 0 1)
    have hs0 : s ≠ 0 := by
      rintro rfl
      exact h0 (by rw [hs]; ring)
    have hfac : (C (P 0 0 * P 0 1) * X 0 ^ 2 - 1 : MvPolynomial (Fin 1) ℂ) =
        (C s * X 0 - 1) * (C s * X 0 + 1) := by
      rw [hs]
      simp only [map_mul]
      ring
    rw [hfac]
    intro h
    rcases h.isUnit_or_isUnit rfl with u | u
    · have := u.map (eval fun _ : Fin 1 ↦ s⁻¹)
      simp [hs0] at this
    · have := u.map (eval fun _ : Fin 1 ↦ -s⁻¹)
      simp [hs0] at this

theorem k_two : type_of% scottish_book_20_1.variants.two := by
  refine ⟨hasIrreducibleRestriction_self ℂ 2, fun k hk ↦ ?_⟩
  by_contra hlt
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact not_hasIrreducibleRestriction_zero 1 hk
  · obtain ⟨P, hP⟩ := hk hyperbola irreducible_hyperbola
    exact not_irreducible_restrict_hyperbola P hP

end Funktor.Open.P20_1
