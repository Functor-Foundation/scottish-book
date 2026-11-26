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
# Scottish Book Problem 69 (Mazur, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 69.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 69 and its
  addendum (Mazur, December 21, 1936: "The answer is negative").
-/

@[expose] public section

namespace ScottishBook69

variable {E : Type*} [MetricSpace E]

/-- The sets `R₀ ⊇ R₁ ⊇ …` of the definition: `R₀` is the metric segment between `p` and `q`
(points `x` with `px + xq = pq`), and `Rₙ₊₁` consists of the points of `Rₙ` at distance at most
half the diameter of `Rₙ` from every point of `Rₙ`. -/
noncomputable def centerSets (p q : E) : ℕ → Set E
  | 0 => {x | dist p x + dist x q = dist p q}
  | n + 1 => {r | r ∈ centerSets p q n ∧
      ∀ x ∈ centerSets p q n, dist r x ≤ Metric.diam (centerSets p q n) / 2}

/-- `c` is the metric center of the pair `(p, q)`: the intersection of all `Rₙ` is `{c}`. -/
def IsMetricCenter (p q c : E) : Prop := ⋂ n, centerSets p q n = {c}

/--
Characterization of Banach spaces among metric spaces: let `E` be a complete metric space such that
(1) every pair `p, q` has exactly one metric center, and (2) for all `p, q` there is exactly one
`x` such that `q` is the metric center of `(p, x)`. Is `E` isometric to a Banach space?

Answered negatively by Mazur (addendum); the 2015 commentary gives the hyperbolic plane as a
counterexample. The sets `Rₙ` use `rx ≤ d(Rₙ)/2`, as in the 2015 edition and in the Mazur–Ulam
construction of midpoints; the OCR of LA-6832 shows `<`, which that OCR also prints for `≤` in
Problem 70 (with `<` the sets would be empty for a segment). The space is assumed nonempty: the
empty space satisfies (1) and (2) vacuously and is isometric to no Banach space, which would make
the negation trivial.
-/
@[category research solved, question, AMS 46 51]
theorem scottish_book_69 :
    ¬ ∀ (E : Type) [MetricSpace E] [CompleteSpace E] [Nonempty E],
      (∀ p q : E, ∃! c, IsMetricCenter p q c) → (∀ p q : E, ∃! x, IsMetricCenter p x q) →
      ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : NormedSpace ℝ F) (_ : CompleteSpace F),
        Nonempty (E ≃ᵢ F) := by
  sorry

end ScottishBook69
