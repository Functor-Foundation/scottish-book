/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«153»
import Funktor.Goose.Assembly

/-!
# Scottish Book Problem 153: Mazur's goose

Proof of `ScottishBook153.scottish_book_153`, the negative answer to Mazur's question in his own
formulation (6 November 1936; prize: a live goose, awarded to P. Enflo in 1972).

The proof follows A. M. Davie's construction of a Banach space without the approximation property
(Bull. London Math. Soc. 5 (1973)), used through Grothendieck's trace idea in a concrete form:
`Funktor.Goose.not_mazur_of_obstruction` turns a bounded matrix `M` tending to zero in each index
uniformly in the other, together with absolutely summable weights `W` satisfying
`∑ W_ij M_aj M_ib = 0` for all `a, b` and `∑ W_ij M_ij ≠ 0`, into a continuous function on the
square without Mazur approximations; `Funktor.Goose.davie_not_mazur` supplies Davie's data.
See `Funktor/Goose/PLAN.md` for the architecture.
-/

open unitInterval

namespace Funktor.ScottishBook153

/-- Scottish Book Problem 153 (Mazur): there is a continuous function on the unit square and an
`ε > 0` such that no sum `∑ₖ cₖ f(aₖ, y) f(x, bₖ)` approximates `f` within `ε`. -/
theorem scottish_book_153 :
    ¬ ∀ f : I → I → ℝ, Continuous (Function.uncurry f) → ∀ ε > 0,
      ∃ (n : ℕ) (a b : Fin n → I) (c : Fin n → ℝ),
        ∀ x y, |f x y - ∑ k, c k * f (a k) y * f x (b k)| ≤ ε :=
  Funktor.Goose.davie_not_mazur

/-- The proved theorem has literally the type of the statement recorded in
`FormalConjectures/ScottishBook/153.lean` (checked by the kernel, not only by the audit script). -/
example : type_of% _root_.ScottishBook153.scottish_book_153 = type_of% scottish_book_153 := rfl

/-- Hence it proves that statement. -/
example : type_of% _root_.ScottishBook153.scottish_book_153 := scottish_book_153

end Funktor.ScottishBook153
