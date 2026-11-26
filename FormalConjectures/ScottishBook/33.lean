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
# Scottish Book Problem 33 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 33.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 33 and its
  addendum (Ulam, August 1, 1935, communicating results of Szpilrajn, Fund. Math. 26).
- [Sz36] E. Szpilrajn, *Sur l'équivalence des suites d'ensembles et l'équivalence des fonctions*,
  Fund. Math. 26 (1936), 302–326 (cited in the commentary of the 2015 edition, p. 102, which
  answers both (a) and the first question of (b) negatively).
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook33

/-- Two sequences of sets of reals are equivalent if one bijection of `ℝ` maps each `Aₙ` onto
`Bₙ`. The entry says "one-to-one function of the reals into itself"; we read it as a bijection,
since equivalence should be symmetric and, with mere injections, the second question of (b) would be
trivial (every sequence is carried by an injection into the null Cantor set). The negative answer
also holds for injections: variant `injective`. -/
def SeqEquiv (A B : ℕ → Set ℝ) : Prop := ∃ f : ℝ ≃ ℝ, ∀ n, f '' A n = B n

/--
(b) Is every sequence of Lebesgue measurable sets equivalent to a sequence of Borel sets?

No (addendum: Szpilrajn; commentary of the 2015 edition citing [Sz36]): there are sequences of
projective sets and sequences of measurable sets not equivalent to any sequence of Borel sets.
Part (a) (projective sets; [Sz36] gives a sequence of sets that are both PCA and CPA) is not
stated, since projective sets are not available in Mathlib. The second question of (b), whether
some sequence is provably not equivalent to any sequence of measurable sets, is not stated either;
we read the commentary's "no" for (b) as answering its first question. Our own observation, not formalized and
not checked against [Sz36]: the answer to that second question is yes in ZFC (code the reals
bijectively by a set of `0-1` sequences of size continuum without a perfect subset; an equivalent
measurable sequence would agree with a Borel sequence off a null set, and the Lusin–Souslin theorem
would give a perfect subset).
-/
@[category research solved, question, AMS 3 28]
theorem scottish_book_33 :
    ∃ A : ℕ → Set ℝ, (∀ n, NullMeasurableSet (A n) volume) ∧
      ∀ B : ℕ → Set ℝ, (∀ n, MeasurableSet (B n)) → ¬ SeqEquiv A B := by
  sorry

/-- The same with the literal reading "one-to-one function of the reals into itself": no injection
`f : ℝ → ℝ` (not necessarily onto) carries the sequence onto a sequence of Borel sets. This is
stronger than the main statement. -/
@[category research solved, AMS 3 28]
theorem scottish_book_33.variants.injective :
    ∃ A : ℕ → Set ℝ, (∀ n, NullMeasurableSet (A n) volume) ∧
      ∀ B : ℕ → Set ℝ, (∀ n, MeasurableSet (B n)) →
        ¬ ∃ f : ℝ → ℝ, Function.Injective f ∧ ∀ n, f '' A n = B n := by
  sorry

end ScottishBook33
