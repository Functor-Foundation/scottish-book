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
# Scottish Book Problem 144 (Mazur, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 144, p. 244, and
  its solution by R. D. Mauldin, p. 245 (not marked as second-edition material).
- K. Kuratowski, *Topology*, Vol. I, Academic Press (1966), p. 144 (the theorem of Mazurkiewicz
  used in the solution).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 144.
-/

@[expose] public section

open MeasureTheory Set

namespace ScottishBook144

/--
Let `K` be a ball in a separable space of type `(B)`. Is there a one-to-one mapping of `K` into the
interval `(0, 1)` under which the image of every (nonempty) open set of `K` has positive measure?

Yes. Mauldin's solution gives a one-to-one Borel map of `K` onto the unit interval: a theorem of
Mazurkiewicz (Kuratowski, *Topology* I, p. 144) maps a dense `G_δ` subset of `K` homeomorphically
onto a conull set of irrationals, and a Borel bijection handles the rest. We take the open unit
ball of a nontrivial separable real Banach space (for the zero space the answer is no) and the open
interval `(0, 1)`, which is stronger than the closed one. "Measure" is read as Lebesgue outer
measure of the image, which needs no measurability; under this reading a cardinality argument
suffices (and it even gives images containing intervals). The reading with `f` Borel, as in
Mauldin's solution, is `variants.measurable`; the closed ball is `variants.closed_ball`. Complex
spaces are covered, since they are real Banach spaces.
-/
@[category research solved, question, AMS 28 46]
theorem scottish_book_144 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    ∃ f : E → ℝ, InjOn f (Metric.ball 0 1) ∧ MapsTo f (Metric.ball 0 1) (Ioo 0 1) ∧
      ∀ U : Set E, IsOpen U → U ⊆ Metric.ball 0 1 → U.Nonempty → 0 < volume (f '' U) := by
  sorry

/-- The same for the closed unit ball, with relatively open subsets. -/
@[category research solved, AMS 28 46]
theorem scottish_book_144.variants.closed_ball (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    ∃ f : E → ℝ, InjOn f (Metric.closedBall 0 1) ∧ MapsTo f (Metric.closedBall 0 1) (Ioo 0 1) ∧
      ∀ W : Set E, IsOpen W → (W ∩ Metric.closedBall 0 1).Nonempty →
        0 < volume (f '' (W ∩ Metric.closedBall 0 1)) := by
  sorry

/-- The reading of Mauldin's solution: `f` is Borel, so (Lusin–Souslin) the images of open sets
are Borel sets, and they have positive Lebesgue measure. (The proof in `Funktor/` gives images
that even contain intervals, as for the main statement.) -/
@[category research solved, AMS 28 46 54]
theorem scottish_book_144.variants.measurable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nontrivial E] [MeasurableSpace E]
    [BorelSpace E] :
    ∃ f : E → ℝ, Measurable f ∧ InjOn f (Metric.ball 0 1) ∧
      MapsTo f (Metric.ball 0 1) (Ioo 0 1) ∧ ∀ U : Set E, IsOpen U → U ⊆ Metric.ball 0 1 →
        U.Nonempty → MeasurableSet (f '' U) ∧ 0 < volume (f '' U) := by
  sorry

end ScottishBook144
