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
# Scottish Book Problem 153 (Mazur, 1936)

Mazur offered a live goose for the solution; P. Enflo received it in 1972.

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 153.
- [En73] P. Enflo, *A counterexample to the approximation problem in Banach spaces*,
  Acta Math. 130 (1973), 309–317.
-/

@[expose] public section

open unitInterval

namespace ScottishBook153

/--
Given a continuous function $f$ on the unit square and $\varepsilon > 0$, can one always find
points $a_1, \dots, a_n, b_1, \dots, b_n \in [0,1]$ and real numbers $c_1, \dots, c_n$ such that
$\left|f(x,y) - \sum_k c_k f(a_k, y) f(x, b_k)\right| \le \varepsilon$ on the whole square?

Mazur notes that the answer is yes when $f$ has a continuous first derivative in one of
the variables. The question is equivalent to Grothendieck's approximation problem and was
answered negatively by Enflo [En73].
-/
@[category research solved, question, AMS 46]
theorem scottish_book_153 :
    ¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε := by
  sorry

end ScottishBook153
