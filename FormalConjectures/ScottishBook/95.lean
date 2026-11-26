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
# Scottish Book Problem 95 (Schreier, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 95.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 95 and its
  addendum.
-/

@[expose] public section

namespace ScottishBook95

/--
Is the additive group of the real numbers isomorphic to a subgroup of the group of all
permutations of the natural numbers?

Answered affirmatively by Schreier and Ulam in an addendum in the Scottish Book (November 1935).
-/
@[category research solved, question, AMS 20]
theorem scottish_book_95 : ∃ φ : Multiplicative ℝ →* Equiv.Perm ℕ, Function.Injective φ := by
  sorry

/-- Variant: the group of all sequences of permutations of `ℕ` (the direct product of countably many
copies of `S∞`) is isomorphic to a subgroup of `S∞`. In the argument of Schreier and Ulam recalled
in Kallman's commentary (Mauldin 2015, p. 179) this is the step that puts into `S∞` the full
countable product of copies of the rationals, which is isomorphic to `ℝ` as a `ℚ`-vector space
(the restricted sum would be countable). -/
@[category textbook, AMS 20]
theorem scottish_book_95.variants.pi :
    ∃ φ : (ℕ → Equiv.Perm ℕ) →* Equiv.Perm ℕ, Function.Injective φ := by
  sorry

end ScottishBook95
