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
# Scottish Book Problem 176 (M. Eidelheit)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 176
  (September 12, 1938), p. 269, with Eidelheit's addendum of November 11, 1938.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 176,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook176

/--
Let $A$ be a real Banach algebra with a unit, and let $a \in A$ be invertible.
Is $a^{-1}$ always a limit of polynomials $c_0 + c_1 a + \dots + c_m a^m$ in $a$?

Eidelheit answered this negatively in the Scottish Book (November 1938) [Ul77]: take the algebra
of bounded linear operators on $C[0,1]$ and the operator $x(t) \mapsto x(t^2)$. The proof in
`Funktor/` uses a simpler counterexample ($a = e^{2\pi i t}$ in $C(\mathbb{T}, \mathbb{C})$).
Polynomials in $a$ do approximate $a^{-1}$ when $\|1 - a\| < 1$ (`variants.near_one`).
-/
@[category research solved, question, AMS 46]
theorem scottish_book_176 :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A] (a : Aˣ),
      (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℝ ↦ Polynomial.aeval (a : A) p) := by
  sorry

/-- The same question for complex Banach algebras and complex polynomials: also negative. -/
@[category research solved, question, AMS 46]
theorem scottish_book_176.variants.complex :
    ¬ ∀ (A : Type) [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] (a : Aˣ),
      (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℂ ↦ Polynomial.aeval (a : A) p) := by
  sorry

/-- The positive case: if $\|1 - a\| < 1$, then $a^{-1}$ is a limit of polynomials in $a$
(partial sums of the Neumann series $\sum_n (1 - a)^n$). -/
@[category textbook, AMS 46]
theorem scottish_book_176.variants.near_one (A : Type) [NormedRing A] [NormedAlgebra ℝ A]
    [CompleteSpace A] (a : Aˣ) (ha : ‖1 - (a : A)‖ < 1) :
    (↑a⁻¹ : A) ∈ closure (Set.range fun p : Polynomial ℝ ↦ Polynomial.aeval (a : A) p) := by
  sorry

end ScottishBook176
