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
# Scottish Book Problem 122 (Mazur, Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 122 and
  J. Diestel's commentary (2nd ed., pp. 216-218).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 122.
- [DR50] A. Dvoretzky, C. A. Rogers, *Absolute and unconditional convergence in normed linear
  spaces*, Proc. Nat. Acad. Sci. USA 36 (1950), no. 3, 192-197.
-/

@[expose] public section

namespace ScottishBook122

/--
Does every infinite-dimensional space of type `(B)` contain a series which converges
unconditionally but not absolutely?

Yes: Dvoretzky and Rogers [DR50] (Diestel's commentary, 2nd ed. p. 217: "this gives an affirmative
response to Problem 122"). Unconditional convergence of `Σ xₙ` is encoded as Mathlib's `Summable`
(convergence of the net of finite partial sums); in a complete space this is equivalent to
convergence under every ordering of the terms.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_122 (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) :
    ∃ x : ℕ → E, Summable x ∧ ¬ Summable fun n ↦ ‖x n‖ := by
  sorry

end ScottishBook122
