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
import FormalConjecturesForMathlib.RingTheory.MvPolynomial.Bertini.Upper

/-!
# Scottish Book Problem 20.1: `k_n = 3` for `n ≥ 3` over the complex numbers

The upper bound `k_n ≤ 3`: every irreducible complex polynomial in `n ≥ 3` variables stays
irreducible on a suitable 3-dimensional linear subspace (`hasIrreducibleRestriction_three`). It
follows from the reduction to three variables by linear homomorphisms
(`Bertini.exists_linear_to_three`, a Bertini-type theorem for hyperplane sections through the
origin). Together with the lower bound of `LowerBound.lean` this gives `main`, and the sequence
`k_n` is bounded (`bounded`).
-/

namespace Funktor.Open.P20_1

open MvPolynomial ScottishBook20_1

/-- The upper bound: three points suffice in every dimension `n ≥ 3`. -/
theorem hasIrreducibleRestriction_three (n : ℕ) (hn : 3 ≤ n) :
    HasIrreducibleRestriction ℂ n 3 := by
  intro f hf
  have hcard : Nat.card (Fin n) = (n - 3) + 3 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fin]
    omega
  obtain ⟨φ, hφ, hirr⟩ := Bertini.exists_linear_to_three (K := ℂ) (n - 3) (Fin n) hcard f hf
  obtain ⟨P, hP⟩ := hφ.exists_matrix
  refine ⟨P, ?_⟩
  rw [restrict, bind₁, ← hP]
  exact hirr

/-- Scottish Book Problem 20.1 over the complex numbers: `k_n = 3` for every `n ≥ 3`. -/
theorem main : type_of% @scottish_book_20_1 := fun n hn ↦
  ⟨hasIrreducibleRestriction_three n hn, fun k hk ↦ lower_bound n hn k hk⟩

/-- The sequence `k_n` is bounded (by `3`). -/
theorem bounded : type_of% @scottish_book_20_1.variants.bounded := by
  refine ⟨3, fun n ↦ ?_⟩
  by_cases hn : 3 ≤ n
  · exact ⟨3, le_rfl, hasIrreducibleRestriction_three n hn⟩
  · exact ⟨n, by omega, hasIrreducibleRestriction_self ℂ n⟩

end Funktor.Open.P20_1
