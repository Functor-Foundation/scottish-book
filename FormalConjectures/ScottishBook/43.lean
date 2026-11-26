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
# Scottish Book Problem 43 (Mazur): the Banach–Mazur game

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 43.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 43 and its
  addendum (Banach, August 4, 1935).
- J. C. Oxtoby, *The Banach–Mazur game and Banach category theorem*, Contributions to the Theory
  of Games III, Ann. of Math. Stud. 39 (1957), 159–163 (the first published proof).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Set

namespace ScottishBook43

/-- A history of the game: a list of moves; a move `(a, b)` stands for the interval `[a, b]`. -/
abbrev History := List (ℝ × ℝ)

/-- A legal history: nondegenerate intervals, each contained in the previous one. -/
def Nested (h : History) : Prop :=
  h.IsChain (fun I J ↦ I.1 ≤ J.1 ∧ J.2 ≤ I.2) ∧ ∀ I ∈ h, I.1 < I.2

/-- A legal move after the history `h`: a nondegenerate interval inside the last one. -/
def LegalMove (h : History) (I : ℝ × ℝ) : Prop :=
  I.1 < I.2 ∧ ∀ J ∈ h.getLast?, J.1 ≤ I.1 ∧ I.2 ≤ J.2

/-- A strategy (for either player) answers every legal history with a legal move. -/
def IsStrategy (σ : History → ℝ × ℝ) : Prop := ∀ h, Nested h → LegalMove h (σ h)

/-- The history after `n` moves when `A` (even moves) plays `σA` and `B` plays `σB`. -/
def history (σA σB : History → ℝ × ℝ) : ℕ → History
  | 0 => []
  | n + 1 => history σA σB n ++ [(if Even n then σA else σB) (history σA σB n)]

/-- The `n`-th move of the play. -/
def move (σA σB : History → ℝ × ℝ) (n : ℕ) : ℝ × ℝ :=
  (if Even n then σA else σB) (history σA σB n)

/-- The intersection of all intervals of the play. -/
def outcome (σA σB : History → ℝ × ℝ) : Set ℝ := ⋂ n, Icc (move σA σB n).1 (move σA σB n).2

/-- `A` wins with `σA` if the intersection always meets `E`. -/
def AWins (E : Set ℝ) (σA : History → ℝ × ℝ) : Prop :=
  IsStrategy σA ∧ ∀ σB, IsStrategy σB → (outcome σA σB ∩ E).Nonempty

/-- `B` wins with `σB` if the intersection never meets `E`. -/
def BWins (E : Set ℝ) (σB : History → ℝ × ℝ) : Prop :=
  IsStrategy σB ∧ ∀ σA, IsStrategy σA → outcome σA σB ∩ E = ∅

/--
Mazur's game: `A` chooses an interval `d₁`, `B` an interval `d₂ ⊆ d₁`, `A` an interval
`d₃ ⊆ d₂`, and so on; `A` wins if `⋂ dₙ` contains a point of `E`. If the complement of `E` is of
first category `A` can win; if `E` is of first category `B` can win. Is it true that `A` has a
winning strategy only for the sets `E` whose complement is of first category in some interval,
and `B` only for the sets of first category?

Answered affirmatively by Banach (addendum, August 4, 1935): Mazur's conjecture is true.
-/
@[category research solved, question, AMS 3 54 91]
theorem scottish_book_43 (E : Set ℝ) :
    ((∃ σA, AWins E σA) ↔ ∃ a b, a < b ∧ IsMeagre (Ioo a b \ E)) ∧
      ((∃ σB, BWins E σB) ↔ IsMeagre E) := by
  sorry

/--
Mazur's game on a complete metric space `X` with nonempty open sets as moves,
`U₀ ⊇ V₀ ⊇ U₁ ⊇ ⋯` (encoded as in the library `BanachMazur`: a
strategy of the first player maps the list of the second player's moves to the next move, and a
strategy of the second player maps the list of the first player's moves to the answer). The first
player wins if the intersection of the moves meets `E`. The first player has a winning strategy
iff `E` is comeagre in some nonempty open set (`U \ E` is meagre), and the second player iff `E` is
meagre (cf. Oxtoby 1957). For the second player this holds in every topological space; for the
first player some hypothesis on `X` is needed (a two-point indiscrete space; `ℚ` with `E = ∅`).
At `X = ℝ` this is a different, equivalent game: the moves are open sets rather than closed
intervals, and `U` replaces an interval `(a, b)`.
-/
@[category research solved, AMS 54 91]
theorem scottish_book_43.variants.complete_metric {X : Type*} [MetricSpace X] [CompleteSpace X]
    (E : Set X) :
    ((∃ τ, BanachMazur.IsStrategyOne τ ∧ BanachMazur.IsWinningOne τ Eᶜ) ↔
        ∃ U, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ E)) ∧
      ((∃ σ, BanachMazur.IsStrategy σ ∧ BanachMazur.IsWinning σ Eᶜ) ↔ IsMeagre E) := by
  sorry

end ScottishBook43
