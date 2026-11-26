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
# Scottish Book Problem 2 (Banach, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 2 and its
  commentary.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 2.
- [DO79] R. O. Davies, A. J. Ostaszewski, *Denumerable compact metric spaces admit
  isometry-invariant finitely additive measures*, Mathematika 26 (1979), 184–186.
- [To26] G. Tomkowicz, arXiv:2606.09783 (2026), preprint.
-/

@[expose] public section

namespace ScottishBook2

/-- A finitely additive probability measure on the Borel sets of `E` giving equal measure to
congruent (isometric) Borel sets. -/
def IsCongruenceInvariantMeasure {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μ : Set E → ℝ) : Prop :=
  (∀ A, MeasurableSet A → 0 ≤ μ A) ∧ μ Set.univ = 1 ∧
  (∀ A B, MeasurableSet A → MeasurableSet B → Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
  (∀ A B, MeasurableSet A → MeasurableSet B → Nonempty (A ≃ᵢ B) → μ A = μ B)

/--
(a) Can one define, in every compact metric space `E`, a finitely additive measure such that
congruent Borel sets have equal measure?

By a theorem of Tarski, (a) is equivalent to part (b) of the problem (whether `E` can be split
into `n` and into `m ≠ n` pairwise congruent Borel pieces with congruent pieces), which is not
stated separately. Yes for countable `E` [DO79]; open in general according to [DO79] and the
1981 commentary. A 2026 preprint [To26] claims a positive answer; it has not been refereed.
-/
@[category research open, question, AMS 28 51]
theorem scottish_book_2 :
    ∀ (E : Type) [MetricSpace E] [CompactSpace E] [Nonempty E] [MeasurableSpace E] [BorelSpace E],
      ∃ μ : Set E → ℝ, IsCongruenceInvariantMeasure μ := by
  sorry

/-- The countable case [DO79]. -/
@[category research solved, AMS 28 51]
theorem scottish_book_2.variants.countable :
    ∀ (E : Type) [MetricSpace E] [CompactSpace E] [Nonempty E] [Countable E] [MeasurableSpace E]
      [BorelSpace E], ∃ μ : Set E → ℝ, IsCongruenceInvariantMeasure μ := by
  sorry

end ScottishBook2
