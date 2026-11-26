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
# Scottish Book Problem 91 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 91.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 91,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook91

/--
A convex body $W$ with a center is given in the $n$-dimensional Euclidean space. It is affine to
its conjugate body. Is $W$ then an ellipsoid? "The answer is negative in the case when $n$ is an
even number; for odd $n$ the problem is not solved. It is equivalent to this: if a space of type
$(B)$ of $n$ dimensions is isometric to its conjugate space, is it then isometric to the Euclidean
space?" [Ul77]

We state the equivalent form. The answer is negative in every dimension $n \ge 2$, see
`scottish_book_91.variants.every_dimension`.
-/
@[category research solved, question, AMS 46 52]
theorem scottish_book_91 :
    ¬ ∀ (n : ℕ) (X : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X],
      Module.finrank ℝ X = n → Nonempty (X ≃ₗᵢ[ℝ] (X →L[ℝ] ℝ)) →
        Nonempty (X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  sorry

/-- In every dimension $n \ge 2$, in particular in every odd dimension $n \ge 3$ (the case
described as not solved in [Ul77]), there is a normed space which is isometric to its conjugate
space but not to the Euclidean space: the $\ell^2$-sum of the plane with the maximum norm and the
Euclidean space of dimension $n - 2$. The plane with the maximum norm is isometric to its
conjugate, the plane with the norm $|x| + |y|$, by a rotation through $45°$ and a dilation.

Proved in `Funktor/Open/P91/Main.lean`. The example is elementary and probably known (convex
bodies linearly equivalent to their polars); we know of no published reference connecting it to
the problem. -/
@[category research solved, AMS 46 52]
theorem scottish_book_91.variants.every_dimension :
    ∀ n : ℕ, 2 ≤ n → ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℝ X)
      (_ : FiniteDimensional ℝ X), Module.finrank ℝ X = n ∧
        Nonempty (X ≃ₗᵢ[ℝ] (X →L[ℝ] ℝ)) ∧ ¬ Nonempty (X ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  sorry

end ScottishBook91
