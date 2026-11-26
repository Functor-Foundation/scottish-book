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
# Scottish Book Problem 67 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 67 (August 1, 1935)
  and the addendum of J. Schreier (August 24, 1935).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 147 (commentary:
  Schreier's solution was published; strategies for both games via a well-ordering of `E₀`).
  The order of moves (`A` first) is our reading of "in turn"; the strategies used in the proofs
  also win when `B` moves first.
-/

@[expose] public section

namespace ScottishBook67

open Cardinal

/-- `H` is a half of `X`: `H ⊆ X` and `X`, `H`, `X \ H` have the same cardinality. -/
def IsHalf {α : Type*} (H X : Set α) : Prop :=
  H ⊆ X ∧ #H = #X ∧ #↥(X \ H) = #X

/-- A strategy of player `A`: given the history `[E₀, …, Eₖ]` it proposes the next set. It is legal
if it always proposes a half of the last set when that set has the cardinality of `E₀ = α`. -/
def IsLegal {α : Type*} (σ : List (Set α) → Set α) : Prop :=
  ∀ (l : List (Set α)) (X : Set α), #X = #α → IsHalf (σ (l ++ [X])) X

/-- Game (1): `E₀ = α`, the players `A`, `B` choose in turn `Eₖ₊₁`, a half of `Eₖ` (`A` chooses
`E₁, E₃, …`); `A` wins if `⋂ Eₖ = ∅`. `σ` wins for `A` against every play of `B`. -/
def WinsGameOne {α : Type*} (σ : List (Set α) → Set α) : Prop :=
  ∀ E : ℕ → Set α, E 0 = Set.univ →
    (∀ k, Even k → E (k + 1) = σ ((List.range (k + 1)).map E)) →
    (∀ k, ¬ Even k → IsHalf (E (k + 1)) (E k)) → ⋂ k, E k = ∅

/-- `rest F k = E₀ \ (E₁ ∪ ⋯ ∪ Eₖ)` with `E₀ = α` and `F j` standing for `Eⱼ₊₁` (game (2)). -/
def rest {α : Type*} (F : ℕ → Set α) (k : ℕ) : Set α := Set.univ \ ⋃ j < k, F j

/-- Game (2): `E₁` is a half of `E₀ = α` and each later `Eᵢ` is a half of the part of `E₀` not yet
covered by `E₁, …, Eᵢ₋₁`; `A` chooses `E₁, E₃, …` and wins if `E₁ ∪ E₂ ∪ ⋯ = E₀`. Here `F k` stands
for `Eₖ₊₁`, and `σ` wins game (2) for `A` (it receives the history `[F₀, …, Fₖ₋₁, rest F k]`). -/
def WinsGameTwo {α : Type*} (σ : List (Set α) → Set α) : Prop :=
  ∀ F : ℕ → Set α,
    (∀ k, Even k → F k = σ ((List.range k).map F ++ [rest F k])) →
    (∀ k, ¬ Even k → IsHalf (F k) (rest F k)) → ⋃ k, F k = Set.univ

/--
(1) Is there a winning method for player `A` in game (1)? Banach notes that there is one when `E₀`
has cofinality `ω` and asks whether only then, in particular for `E₀ = ℝ`.

Positive for every infinite `E₀` (Schreier's addendum, which concerns game (1); strategy via a
well-ordering of `E₀` in the commentary of the 2015 edition). Read literally, the commentary's rules
(keep the elements of `X` with, for game (2) without, an immediate predecessor in `X`) do not give a
half when `X` has order type `ω`, so they fail for countable `E₀`; they work when `E₀` is
uncountable and well-ordered in the order type of its cardinal. The proofs use the parity of the
position inside blocks of type `ω` instead (`Funktor/ScottishBook67General.lean`).
-/
@[category research solved, question, AMS 3 91]
theorem scottish_book_67.parts.one (α : Type) [Infinite α] :
    ∃ σ : List (Set α) → Set α, IsLegal σ ∧ WinsGameOne σ := by
  sorry

/-- (2) The same for game (2). Positive for every infinite `E₀` (commentary of the 2015 edition). -/
@[category research solved, question, AMS 3 91]
theorem scottish_book_67.parts.two (α : Type) [Infinite α] :
    ∃ σ : List (Set α) → Set α, IsLegal σ ∧ WinsGameTwo σ := by
  sorry

/-- Game (1) for a countable set `E₀ = ℕ`, the case of cofinality `ω` in which Banach notes that
`A` has a winning method. A special case of `parts.one`, kept for its elementary proof. -/
@[category research solved, AMS 3 91]
theorem scottish_book_67.variants.nat_one :
    ∃ σ : List (Set ℕ) → Set ℕ, IsLegal σ ∧ WinsGameOne σ := by
  sorry

/-- Game (2) for a countable set `E₀ = ℕ`. A special case of `parts.two`, kept for its elementary
proof. -/
@[category research solved, AMS 3 91]
theorem scottish_book_67.variants.nat_two :
    ∃ σ : List (Set ℕ) → Set ℕ, IsLegal σ ∧ WinsGameTwo σ := by
  sorry

end ScottishBook67
