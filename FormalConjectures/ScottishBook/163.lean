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
# Scottish Book Problem 163 (J. von Neumann)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 163 (July 4, 1937).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 163 and the
  commentary by D. Maharam (conditions for the existence of a measure by Maharam and by Kelley).
- [Ta08] M. Talagrand, *Maharam's problem*, Ann. of Math. 168 (2008): constructs an exhaustive
  submeasure not equivalent to any measure; by known reductions (Maharam; Balcar, Główczyński,
  Jech) this gives a σ-complete Boolean algebra with the countable chain condition that is weakly
  distributive but carries no strictly positive σ-additive measure. This answers von Neumann's
  question of 1937 negatively, as Maharam conjectured in her commentary.
-/

@[expose] public section

namespace ScottishBook163

/-- Condition (5): every family of pairwise disjoint elements is countable. -/
def CountableChainCondition (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ S : Set B, (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a ⊓ b = ⊥) → S.Countable

/-- Condition (6), the weak distributive law: if `a i 0 ≤ a i 1 ≤ ⋯` for every `i`, then
`⨅ i, ⨆ k, a i k = ⨆ φ, ⨅ i, a i (φ i)`. -/
def WeaklyDistributive (B : Type*) [CompleteBooleanAlgebra B] : Prop :=
  ∀ a : ℕ → ℕ → B, (∀ i, Monotone (a i)) →
    ⨅ i, ⨆ k, a i k = ⨆ φ : ℕ → ℕ, ⨅ i, a i (φ i)

/-- A measure in `B`: a real function, `0` at `⊥`, positive elsewhere, and countably additive on
sequences of pairwise disjoint elements. -/
def IsStrictlyPositiveMeasure {B : Type*} [CompleteBooleanAlgebra B] (μ : B → ℝ) : Prop :=
  μ ⊥ = 0 ∧ (∀ a, a ≠ ⊥ → 0 < μ a) ∧
    ∀ a : ℕ → B, Pairwise (fun i j ↦ a i ⊓ a j = ⊥) → HasSum (fun i ↦ μ (a i)) (μ (⨆ i, a i))

/--
Given a complete Boolean algebra `B`, when does there exist a measure in `B` (a real function, zero
at `0`, positive elsewhere, countably additive)? The countable chain condition (5) and the weak
distributive law (6) are necessary. Are (5) and (6) sufficient?

Negative in ZFC (Talagrand [Ta08]; his σ-complete example satisfies the countable chain condition,
hence is complete). The general question was answered by characterizations of Maharam and Kelley
(Maharam's commentary), which we do not state.
-/
@[category research solved, question, AMS 6 28]
theorem scottish_book_163 :
    ¬ ∀ (B : Type) [CompleteBooleanAlgebra B], CountableChainCondition B → WeaklyDistributive B →
      ∃ μ : B → ℝ, IsStrictlyPositiveMeasure μ := by
  sorry

/-- (5) and (6) are necessary ("as one verifies without difficulty"). -/
@[category research solved, AMS 6 28]
theorem scottish_book_163.variants.necessary (B : Type) [CompleteBooleanAlgebra B] (μ : B → ℝ)
    (hμ : IsStrictlyPositiveMeasure μ) :
    CountableChainCondition B ∧ WeaklyDistributive B := by
  sorry

end ScottishBook163
