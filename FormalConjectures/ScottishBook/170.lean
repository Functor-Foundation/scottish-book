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
# Scottish Book Problem 170 (Szpilrajn)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 170.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 170 and its
  addendum ("Affirmative answer follows from an unpublished result of von Neumann").
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook170

/--
Is every plane set all of whose homeomorphic images (under homeomorphisms of the plane) are
Lebesgue measurable absolutely measurable, that is, measurable with respect to every Carathéodory
measure? (True for linear sets.)

Affirmative according to the addendum (an unpublished result of von Neumann). We read "absolutely
measurable" as universally measurable: null-measurable for every finite Borel measure on the plane
(for σ-finite measures this follows by passing to an equivalent finite measure). The hypothesis
uses only homeomorphisms of the whole plane, the weaker of the possible readings of "homeomorphic
plane images", so the statement also covers the reading with all embeddings of `E` into the plane.
-/
@[category research solved, question, AMS 28 54]
theorem scottish_book_170 (E : Set (ℝ × ℝ))
    (h : ∀ φ : (ℝ × ℝ) ≃ₜ (ℝ × ℝ), NullMeasurableSet (φ '' E) volume) :
    ∀ μ : Measure (ℝ × ℝ), IsFiniteMeasure μ → NullMeasurableSet E μ := by
  sorry

/-- The linear case, which the problem itself records as true: a set of reals all of whose images
under homeomorphisms of the line are Lebesgue measurable is measurable for every finite Borel
measure. -/
@[category research solved, AMS 28 54]
theorem scottish_book_170.variants.line (E : Set ℝ)
    (h : ∀ φ : ℝ ≃ₜ ℝ, NullMeasurableSet (φ '' E) volume) :
    ∀ μ : Measure ℝ, IsFiniteMeasure μ → NullMeasurableSet E μ := by
  sorry

end ScottishBook170
