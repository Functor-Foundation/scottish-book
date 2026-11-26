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
import Funktor.Open.P20_1.RealCases
import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.RealStep

/-!
# Scottish Book Problem 20.1 over the real numbers: `k_n = 3` for `n ≥ 3`

The upper bound over `ℝ` (`real_hasIrreducibleRestriction_three`). A polynomial `f` irreducible
over `ℝ` is either irreducible over `ℂ`, or of the form `r (a² + b²)` with `a + i b` irreducible
over `ℂ` and `a`, `b` linearly independent (`Bertini.irreducible_toC_or_sq_add_sq`). In both cases
the reduction to three variables with real data (`Bertini.exists_real_linear_to_three`) gives a
real 3-dimensional subspace on which `f` stays irreducible. Together with the lower bound of
`RealCases.lean` this gives `real`.
-/

namespace Funktor.Open.P20_1

open MvPolynomial ScottishBook20_1 Bertini

/-- The upper bound over `ℝ`: three points suffice in every dimension `n ≥ 3`. -/
theorem real_hasIrreducibleRestriction_three (n : ℕ) (hn : 3 ≤ n) :
    HasIrreducibleRestriction ℝ n 3 := by
  intro f hf
  have hcard : Nat.card (Fin n) = (n - 3) + 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  suffices h : ∃ φ : MvPolynomial (Fin n) ℝ →ₐ[ℝ] MvPolynomial (Fin 3) ℝ,
      IsLinearHom φ ∧ Irreducible (φ f) by
    obtain ⟨φ, hφ, hirr⟩ := h
    obtain ⟨P, hP⟩ := hφ.exists_matrix
    refine ⟨P, ?_⟩
    rw [restrict, bind₁, ← hP]
    exact hirr
  rcases irreducible_toC_or_sq_add_sq hf with hC | ⟨a, b, r, hr, hfab, hG, hind⟩
  · -- `f` is irreducible over `ℂ`
    have hG : Irreducible (cplx f 0) := by
      rw [cplx, map_zero, mul_zero, add_zero]
      exact hC
    obtain ⟨φ, hφ, hirr, -⟩ := exists_real_linear_to_three (n - 3) (Fin n) hcard f 0 hG
    refine ⟨φ, hφ, irreducible_of_irreducible_toC ?_⟩
    rw [cplx, map_zero, map_zero, mul_zero, add_zero] at hirr
    exact hirr
  · -- `f = r (a² + b²)`
    obtain ⟨φ, hφ, hirr, hindφ⟩ := exists_real_linear_to_three (n - 3) (Fin n) hcard a b hG
    refine ⟨φ, hφ, ?_⟩
    have hu : IsUnit (C r : MvPolynomial (Fin 3) ℝ) := (isUnit_iff_ne_zero.mpr hr).map C
    rw [hfab, map_mul, algHom_C, map_add, map_pow, map_pow]
    exact (irreducible_isUnit_mul hu).mpr (irreducible_sq_add_sq hirr (hindφ hind))

/-- Scottish Book Problem 20.1 over the real numbers: `k_n = 3` for every `n ≥ 3`. -/
theorem real : type_of% @scottish_book_20_1.variants.real := fun n hn ↦
  ⟨real_hasIrreducibleRestriction_three n hn, fun k hk ↦ real_lower_bound n hn k hk⟩

end Funktor.Open.P20_1
