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
# Scottish Book Problem 108 (Banach, Mazur, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 108, p. 195.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 108 and its
  addendum ("Affirmative answer (Krein)").
- [KMR40] M. Krein, D. Milman, M. Rutman, *A note on basis in Banach space* (Russian, English
  summary), Commun. Inst. Sci. Math. Méc. Univ. Kharkoff (4) 16 (1940) 106–110, Zbl 0023.13105.
-/

@[expose] public section

namespace ScottishBook108

/--
Let `E` be a Banach space with a (Schauder) basis and `H` a dense subset of `E`. (1) Is there a
basis all of whose terms belong to `H`? (2) The same if `H` is a linear subspace.

Answered affirmatively: the book has only the addendum "Affirmative answer", signed by Krein,
without a reference; see also [KMR40] (stability of bases under small perturbations). Part (2) is
a special case of part (1), stated separately as `variants.linear`. We use Mathlib's
`SchauderBasis` (the classical notion: continuous coordinate functionals, ordinary partial sums)
over `ℝ`; complex scalars are `variants.complex`.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_108 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (b : SchauderBasis ℝ E) (H : Set E) (hH : Dense H) :
    ∃ b' : SchauderBasis ℝ E, ∀ n, b' n ∈ H := by
  sorry

/-- Part (2): the same question when `H` is a dense linear subspace. A special case of part (1). -/
@[category research solved, AMS 46]
theorem scottish_book_108.variants.linear (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (b : SchauderBasis ℝ E) (H : Submodule ℝ E) (hH : Dense (H : Set E)) :
    ∃ b' : SchauderBasis ℝ E, ∀ n, b' n ∈ H := by
  sorry

/-- Part (1) for complex Banach spaces. -/
@[category research solved, AMS 46]
theorem scottish_book_108.variants.complex (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (b : SchauderBasis ℂ E) (H : Set E) (hH : Dense H) :
    ∃ b' : SchauderBasis ℂ E, ∀ n, b' n ∈ H := by
  sorry

end ScottishBook108
