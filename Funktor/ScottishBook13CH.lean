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
import FormalConjectures.ScottishBook.«13»
import Funktor.P13.Rudin
import FormalConjecturesForMathlib.SetTheory.Cardinal.AlephOneToType

/-!
# Scottish Book Problem 13: a nontrivial automorphism of `P(ℕ)/fin` under CH

Proof of `ScottishBook13.scottish_book_13.variants.automorphisms_CH` (W. Rudin, 1956). Under CH the
stages of the back-and-forth of `Funktor.P13.Rudin` are indexed by `ω₁`, whose initial segments are
countable and which is equinumerous with `Set ℕ` and with `ℕ → ℕ`.
-/

open Cardinal Set ScottishBook13

namespace Funktor.ScottishBook13

/-- Under CH, `P(ℕ)/fin` has an automorphism not induced by any map `ℕ → ℕ` (W. Rudin). -/
theorem scottish_book_13_automorphisms_CH :
    Cardinal.aleph.{0} 1 = Cardinal.continuum.{0} →
      ¬ ∀ F : Set ℕ → Set ℕ, IsAutMod F → IsTrivial F := by
  intro hCH hall
  have hW : #(Cardinal.aleph.{0} 1).ord.ToType = ℵ₁ := mk_ord_toType _
  have h₁ : #(Cardinal.aleph.{0} 1).ord.ToType = #(Set ℕ) := by rw [hW, mk_set_nat, hCH]
  have h₂ : #(Cardinal.aleph.{0} 1).ord.ToType = #(ℕ → ℕ) := by
    rw [hW, hCH, ← power_def, mk_nat, aleph0_power_aleph0]
  obtain ⟨e₁⟩ := Cardinal.eq.1 h₁
  obtain ⟨e₂⟩ := Cardinal.eq.1 h₂
  obtain ⟨F, hF, hnt⟩ :=
    ScottishBook13CH.exists_nonTrivial_autMod countable_Iio_ord_aleph_one e₁ e₁.surjective e₂
      e₂.surjective
  exact hnt (hall F hF)

end Funktor.ScottishBook13
