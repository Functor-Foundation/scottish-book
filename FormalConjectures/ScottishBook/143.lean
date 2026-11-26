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
# Scottish Book Problem 143 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015, pp. 241–244),
  Problem 143 and its commentary (R. M. Robinson).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 143.
-/

@[expose] public section

namespace ScottishBook143

/-- Mazur's class `K` of functions of two natural-number variables (Mazur says "integer-valued";
following Robinson, the variables are restricted to integers `≥ 0`): it contains `x`, `y`, `0`,
`x + 1` and `x y`, is closed under substitution `c(a(x, y), b(x, y))`, and under the recursion
`f(0, y) = 1`, `f(x + 1, y) = a(x, f(x, y))`. -/
inductive InK : (ℕ → ℕ → ℕ) → Prop
  | fst : InK fun x _ ↦ x
  | snd : InK fun _ y ↦ y
  | zero : InK fun _ _ ↦ 0
  | succ : InK fun x _ ↦ x + 1
  | mul : InK fun x y ↦ x * y
  | comp {a b c} : InK a → InK b → InK c → InK fun x y ↦ c (a x y) (b x y)
  | recur {a} : InK a → InK fun x _ ↦ Nat.rec (motive := fun _ ↦ ℕ) 1 (fun n acc ↦ a n acc) x

/--
Does the class `K` contain the function `sgn |x - y|`? (The LA-6832 scan omits the function;
Mauldin's edition prints it, and R. M. Robinson's commentary (2nd ed. 2015, p. 242) states: "The
particular function requested by Mazur was `sgn|x − y|`".) Note that the function defined by the
recursion rule does not depend on `y`.

Yes (Robinson's commentary: an affirmative solution; in fact `K` consists exactly of the primitive
recursive functions of two variables). Variables range over the natural numbers (the recursion is on
`x ≥ 0`).
-/
@[category research solved, question, AMS 3]
theorem scottish_book_143 : InK fun x y ↦ if x = y then 0 else 1 := by
  sorry

end ScottishBook143
