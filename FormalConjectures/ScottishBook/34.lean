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
# Scottish Book Problem 34 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 34 and its
  commentary ("The answer is negative").
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 34.
- [GW78] E. Grzegorek, B. Węglorz, *Extensions of filters and fields of sets I*, J. Austral. Math.
  Soc. Ser. A 25 (1978), 275–290.
- [Gr93] E. Grzegorek, Acta Univ. Carolin. Math. Phys. 34 (1993), 47–49.
-/

@[expose] public section

open MeasureTheory Set

namespace ScottishBook34

/--
A class `K` of sets of reals (1) contains all Lebesgue measurable sets, (2) is closed under
differences, (3) is closed under countable unions, and (4) whenever the line is decomposed into
uncountably many disjoint uncountable sets belonging to `K`, some set in `K` contains exactly one
element of each of them. Is `K` the class of all subsets of the line?

No, in ZFC [GW78], [Gr93]: there is a proper σ-field containing the Lebesgue measurable sets
with the selector property.
-/
@[category research solved, question, AMS 3 28]
theorem scottish_book_34 :
    ¬ ∀ K : Set (Set ℝ),
      (∀ A, NullMeasurableSet A volume → A ∈ K) →
      (∀ A ∈ K, ∀ B ∈ K, A \ B ∈ K) →
      (∀ A : ℕ → Set ℝ, (∀ n, A n ∈ K) → ⋃ n, A n ∈ K) →
      (∀ F : Set (Set ℝ), ¬ F.Countable → F.PairwiseDisjoint id → ⋃₀ F = univ →
        (∀ P ∈ F, ¬ P.Countable ∧ P ∈ K) → ∃ S ∈ K, ∀ P ∈ F, ∃! x, x ∈ S ∩ P) →
      K = univ := by
  sorry

end ScottishBook34
