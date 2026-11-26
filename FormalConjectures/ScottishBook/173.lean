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
# Scottish Book Problem 173 (M. Eidelheit)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 173 (July 23, 1938),
  and the commentary by R. D. Mauldin, p. 266: in an infinite-dimensional Hilbert space the
  invertible operators form a connected open set that is not dense.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 173,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [Ha67] P. R. Halmos, *A Hilbert space problem book*, Van Nostrand, Princeton (1967), Problem 109.
- [Bo90] R. Bouldin, *Closure of invertible operators on a Hilbert space*, Proc. Amer. Math. Soc.
  108 (1990), 721–726.
-/

@[expose] public section

namespace ScottishBook173

/--
Let `A` be the set of all bounded linear operators of a given Banach space into itself. Is the set
of operators in `A` with continuous inverses dense in `A` (in the operator norm)?

The answer depends on the space: positive in finite dimension (`variants.finiteDimensional`),
negative in every infinite-dimensional Hilbert space (the commentary, [Ha67]; `variants.hilbert`).
It is not negative for every infinite-dimensional Banach space (e.g. on spaces where every operator
is a scalar plus a compact operator, such as the Argyros–Haydon space, the invertible operators are
dense), so the negative answer is stated as: density fails for some real Banach space.

We read "operators with continuous inverses" as invertible elements of the algebra of bounded
operators. In Banach's terminology the inverse of a one-to-one operator is defined on its range,
so the problem may also mean operators bounded below; under that reading the answer is also
negative for some space (`variants.boundedBelow`).
-/
@[category research solved, question, AMS 46 47]
theorem scottish_book_173 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      Dense {T : E →L[ℝ] E | IsUnit T} := by
  sorry

/-- In a finite-dimensional real normed space the invertible operators are dense. -/
@[category research solved, AMS 46 47]
theorem scottish_book_173.variants.finiteDimensional (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Dense {T : E →L[ℝ] E | IsUnit T} := by
  sorry

/-- The non-density part of the commentary's statement (p. 266, [Ha67]), for real Hilbert spaces:
in every infinite-dimensional real Hilbert space the invertible operators are not dense. -/
@[category research solved, AMS 46 47]
theorem scottish_book_173.variants.hilbert (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) :
    ¬ Dense {T : E →L[ℝ] E | IsUnit T} := by
  sorry

/-- The problem read with Banach's notion of inverse (defined on the range): the operators that are
bounded below, `c ‖x‖ ≤ ‖T x‖` with `c > 0`, are not dense for some real Banach space. -/
@[category research solved, question, AMS 46 47]
theorem scottish_book_173.variants.boundedBelow :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      Dense {T : E →L[ℝ] E | ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖} := by
  sorry

end ScottishBook173
