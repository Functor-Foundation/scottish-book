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
# Scottish Book Problem 127 (Kuratowski)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 127 and its
  commentary (R. Engelking).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 127.
- [Ro62] P. Roy, Bull. Amer. Math. Soc. 68 (1962); [Ro68] P. Roy, Trans. Amer. Math. Soc. 134
  (1968).
-/

@[expose] public section

namespace ScottishBook127

/--
In every `0`-dimensional metric space (in the sense of Menger–Urysohn: the clopen sets form a
base), is every closed set an intersection of a sequence of clopen sets? (Affirmative for separable
metric spaces.)

No: by the 1981 commentary of Engelking the question is equivalent to `ind X = 0 → Ind X = 0` for
metric spaces, and Roy [Ro62], [Ro68] constructed a metric space with `ind X = 0`, `Ind X = 1`.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_127 :
    ¬ ∀ (X : Type) [MetricSpace X], TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s} →
      ∀ F : Set X, IsClosed F → ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ F = ⋂ n, U n := by
  sorry

/-- The separable case, stated in the problem as known: the answer is affirmative. -/
@[category research solved, AMS 54]
theorem scottish_book_127.variants.separable (X : Type) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X]
    (h : TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}) (F : Set X)
    (hF : IsClosed F) : ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ F = ⋂ n, U n := by
  sorry

end ScottishBook127
