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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 82 (H. Steinhaus)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 82 (August 6,
  1935) and its addendum dated October 12, 1935, which the 2015 commentary attributes to
  Steinhaus (orthogonality and lacunarity of centred independent functions, under integrability
  assumptions).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 163–164, commentary by
  D. Stroock: in a family of mutually independent functions all but countably many are constant
  almost everywhere (no integrability assumption is needed), and a sequence of independent random
  variables does not span `L²`.

Steinhaus defines a function `f(t)` on `0 ≤ t ≤ 1` to be independent of `y₁(t), …, yₙ(t)` if for
every function `F` of `n` variables and all numbers `α₁, β₁, α₂, β₂` the sets
`A = {t : α₁ < f(t) < β₁}` and `B = {t : α₂ < F(y₁(t), …, yₙ(t)) < β₂}` satisfy
`|A ∩ B| = |A| · |B|` (`IndepOf`), and asks: (1) is a family of mutually independent functions (each
independent of all the others) at most countable? (2) must such a system be complete and orthogonal,
or only complete?

The entry is a definition followed by two loosely worded questions, so both statements below are
readings of the entry following the commentary, not its literal content. Literally, (1) has a
trivial negative answer: any family of constant functions is mutually independent
(`mutuallyIndependent_const`); the commentary answers the question with the constants (almost
everywhere) set aside.

Modelling choices. `|·|` is Lebesgue measure on `[0, 1]` (`μ`); the functions are real valued and
Borel measurable on `ℝ` (only their values on `[0, 1]` matter), and `F` ranges over Borel functions,
so that the sets above are measurable. "Independent of all the others" means independent of every
finite list of other members of the family. Completeness in (2) is completeness in `L²[0, 1]`: the
closed linear span of the family is the whole space.
-/

@[expose] public section

namespace ScottishBook82

open MeasureTheory

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable abbrev μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- Steinhaus' independence: `f` is independent of `y₀, …, yₙ₋₁` if `|A ∩ B| = |A| · |B|` for
`A = {α₁ < f < β₁}` and `B = {α₂ < F(y₀, …, yₙ₋₁) < β₂}`, for every Borel `F` and all bounds. -/
def IndepOf {n : ℕ} (f : ℝ → ℝ) (y : Fin n → ℝ → ℝ) : Prop :=
  ∀ F : (Fin n → ℝ) → ℝ, Measurable F → ∀ α₁ β₁ α₂ β₂ : ℝ,
    μ ({t | α₁ < f t ∧ f t < β₁} ∩ {t | α₂ < F (fun m ↦ y m t) ∧ F (fun m ↦ y m t) < β₂}) =
      μ {t | α₁ < f t ∧ f t < β₁} * μ {t | α₂ < F (fun m ↦ y m t) ∧ F (fun m ↦ y m t) < β₂}

/-- A family of mutually independent functions: each member is independent of every finite list
of other members. -/
def MutuallyIndependent {ι : Type*} (y : ι → ℝ → ℝ) : Prop :=
  ∀ (i : ι) (n : ℕ) (j : Fin n → ι), (∀ m, j m ≠ i) → IndepOf (y i) (fun m ↦ y (j m))

/--
Question (1), read as in the commentary (Stroock, Mauldin 2015, pp. 163–164): in a family of
mutually independent measurable functions on `[0, 1]`, all but countably many are constant almost
everywhere.

A proof (rational intervals with measure strictly between `0` and `1`; within each class of indices
with a fixed interval and measure bounded away from `0` and `1`, the indicators are separated by a
fixed positive distance in the separable space `L¹[0, 1]`) is in `Funktor/ScottishBook82.lean`.
-/
@[category research solved, AMS 60]
theorem scottish_book_82.variants.countable {ι : Type} (y : ι → ℝ → ℝ)
    (hm : ∀ i, Measurable (y i)) (h : MutuallyIndependent y) :
    {i | ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c}.Countable := by
  sorry

/--
Question (2), read as in the commentary (Stroock, Mauldin 2015, pp. 163–164): a family of mutually
independent square integrable functions is never complete in `L²[0, 1]`, i.e. its closed linear
span is a proper subspace. Steinhaus's addendum (LA-6832; Mauldin 2015, p. 163) already gives this,
by lacunarity, for functions of a class `L` whose index is lost in the available scans (presumably
bounded functions).

A proof (for two non-constant members `yᵢ`, `yⱼ`, the product `(yᵢ - Eyᵢ)(yⱼ - Eyⱼ)` is a non-zero
vector orthogonal to every member; otherwise the span has dimension at most `2`) is in
`Funktor/ScottishBook82.lean`.
-/
@[category research solved, AMS 60]
theorem scottish_book_82.variants.not_complete {ι : Type} (y : ι → ℝ → ℝ)
    (hm : ∀ i, Measurable (y i)) (hy : ∀ i, MemLp (y i) 2 μ) (h : MutuallyIndependent y) :
    (Submodule.span ℝ (Set.range fun i ↦ (hy i).toLp (y i))).topologicalClosure ≠ ⊤ := by
  sorry

/-- Sanity check: `μ` is a probability measure. -/
@[category test, AMS 60]
theorem μ_univ : μ Set.univ = 1 := by
  simp [μ]

/-- Sanity check: any family of constant functions is mutually independent, so the literal question
(1) has a negative answer and the commentary's reading sets constants aside. -/
@[category test, AMS 60]
theorem mutuallyIndependent_const {ι : Type*} (c : ι → ℝ) :
    MutuallyIndependent fun i (_ : ℝ) ↦ c i := by
  intro i n j _ F _ α₁ β₁ α₂ β₂
  by_cases hc : α₁ < c i ∧ c i < β₁
  · simp [hc]
  · simp [hc]

/-- Sanity check: a single function, for instance a non-constant one, is a mutually independent
family, so the hypothesis does not force the functions to be constant. -/
@[category test, AMS 60]
theorem mutuallyIndependent_unique (f : ℝ → ℝ) : MutuallyIndependent fun (_ : Unit) ↦ f := by
  intro i n j hj F _ α₁ β₁ α₂ β₂
  obtain rfl : n = 0 := by
    by_contra hn
    exact hj ⟨0, Nat.pos_of_ne_zero hn⟩ (Subsingleton.elim _ _)
  have hF : ∀ t : ℝ, F (fun m : Fin 0 ↦ f t) = F Fin.elim0 := fun t ↦
    congrArg F (Subsingleton.elim _ _)
  simp only [hF]
  by_cases hc : α₂ < F Fin.elim0 ∧ F Fin.elim0 < β₂
  · simp [hc]
  · simp [hc]

end ScottishBook82
