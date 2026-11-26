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
import FormalConjectures.ScottishBook.«95»

/-!
# Scottish Book Problem 95: the reals inside the symmetric group of `ℕ`

Proof of `ScottishBook95.scottish_book_95`, following the argument of Schreier and Ulam recalled in
Kallman's commentary (Mauldin 2015, p. 179).

* Every countable group embeds into `Perm ℕ` (Cayley's theorem).
* A countable product of copies of `Perm ℕ` embeds into `Perm ℕ`, through `(Σ _ : ℕ, ℕ) ≃ ℕ`
  (`scottish_book_95.variants.pi`); hence so does a countable product of countable groups.
* Every `ℚ`-vector space of cardinality at most `𝔠` embeds `ℚ`-linearly into `ℕ → ℚ`:
  `dim (ℕ → ℚ) = #(ℕ → ℚ) = 𝔠` by the Erdős–Kaplansky theorem (`rank_fun_infinite`).
  Apply this to `ℝ`.
-/

namespace Funktor.ScottishBook95

open Cardinal

/-- Variant: a countable product of copies of `S∞` embeds into `S∞`, through
`(Σ _ : ℕ, ℕ) ≃ ℕ`. -/
theorem scottish_book_95.variants.pi :
    ∃ φ : (ℕ → Equiv.Perm ℕ) →* Equiv.Perm ℕ, Function.Injective φ := by
  let e : (Σ _ : ℕ, ℕ) ≃ ℕ := Denumerable.eqv _
  refine ⟨e.permCongrHom.toMonoidHom.comp (Equiv.Perm.sigmaCongrRightHom fun _ : ℕ ↦ ℕ), ?_⟩
  exact e.permCongrHom.injective.comp Equiv.Perm.sigmaCongrRightHom_injective

/-- Every countable group embeds into `S∞` (Cayley, then `Perm G ↪ Perm ℕ`). -/
theorem exists_injective_perm_nat (G : Type*) [Group G] [Countable G] :
    ∃ φ : G →* Equiv.Perm ℕ, Function.Injective φ := by
  classical
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat G
  let e := Equiv.ofInjective f hf
  refine ⟨Equiv.Perm.ofSubtype.comp
    (e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G)), ?_⟩
  exact Equiv.Perm.ofSubtype_injective.comp
    (e.permCongrHom.injective.comp MulAction.toPerm_injective)

/-- A countable product of countable groups embeds into `S∞`. -/
theorem exists_injective_pi_perm_nat (G : ℕ → Type*) [∀ i, Group (G i)] [∀ i, Countable (G i)] :
    ∃ φ : (∀ i, G i) →* Equiv.Perm ℕ, Function.Injective φ := by
  choose ψ hψ using fun i ↦ exists_injective_perm_nat (G i)
  obtain ⟨Φ, hΦ⟩ := scottish_book_95.variants.pi
  refine ⟨Φ.comp (MonoidHom.pi fun i ↦ (ψ i).comp (Pi.evalMonoidHom G i)), ?_⟩
  exact hΦ.comp fun x y h ↦ funext fun i ↦ hψ i (congrFun h i)

/-- Every `ℚ`-vector space of cardinality at most `𝔠` embeds into `S∞`. -/
theorem exists_injective_of_module_rat (V : Type) [AddCommGroup V] [Module ℚ V] (hV : #V ≤ 𝔠) :
    ∃ φ : Multiplicative V →* Equiv.Perm ℕ, Function.Injective φ := by
  obtain ⟨f, hf⟩ : ∃ f : V →ₗ[ℚ] (ℕ → ℚ), Function.Injective f := by
    rw [← rank_le_iff_exists_linearMap, rank_fun_infinite, ← power_def, Cardinal.mkRat, mk_nat,
      aleph0_power_aleph0]
    exact (rank_le_card ℚ V).trans hV
  have : Countable (Multiplicative ℚ) := inferInstanceAs (Countable ℚ)
  obtain ⟨ψ, hψ⟩ := exists_injective_pi_perm_nat fun _ ↦ Multiplicative ℚ
  refine ⟨ψ.comp ((MulEquiv.funMultiplicative ℕ ℚ).toMonoidHom.comp
    (AddMonoidHom.toMultiplicative f.toAddMonoidHom)), ?_⟩
  exact hψ.comp <| (MulEquiv.funMultiplicative ℕ ℚ).injective.comp fun _ _ h ↦ hf h

/-- Scottish Book Problem 95 (Schreier–Ulam): the additive group of the reals is isomorphic to
a subgroup of the group of all permutations of `ℕ`. -/
theorem scottish_book_95 : ∃ φ : Multiplicative ℝ →* Equiv.Perm ℕ, Function.Injective φ :=
  exists_injective_of_module_rat ℝ mk_real.le

end Funktor.ScottishBook95
