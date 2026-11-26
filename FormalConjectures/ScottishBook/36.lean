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
# Scottish Book Problem 36 (Ulam)

*References:*
- [Mau15] R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 36,
  commentary by V. Klee, p. 103.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 36,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
- [Ka43] S. Kakutani, *Topological properties of the unit sphere of a Hilbert space*, Proc. Imp.
  Acad. Tokyo 19 (1943) 269–271.
- [Kl53] V. Klee, *Convex bodies and periodic homeomorphisms in Hilbert space*, Trans. Amer. Math.
  Soc. 75 (1953) 10–43.
- [Be66] C. Bessaga, *Every infinite-dimensional Hilbert space is diffeomorphic with its unit
  sphere*, Bull. Acad. Polon. Sci., Sér. Sci. Math. Astr. Phys. 14 (1966) 27–31.
-/

@[expose] public section

open Metric Set
open scoped lp

namespace ScottishBook36

/--
Is there a continuous map of the closed unit ball of a Hilbert space onto its boundary sphere
which is the identity on the sphere?

The answer is positive. The addendum says that a transformation with the required property was
given by Tychonoff [Ul77] (no reference). The commentary [Mau15, p. 103] credits a construction of
Kakutani [Ka43]; Klee [Kl53] gives a homeomorphism of the closed ball onto the punctured ball that
is the identity on the sphere, and by Bessaga [Be66] it can be a diffeomorphism. See also [DSZ26,
§2, under Problem 35]. We state the real separable space `ℓ²(ℕ, ℝ)`; the complex one is
`variants.complex`.
-/
@[category research solved, question, AMS 46 54]
theorem scottish_book_36 :
    ∃ r : ℓ²(ℕ, ℝ) → ℓ²(ℕ, ℝ), ContinuousOn r (closedBall 0 1) ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧ ∀ x ∈ sphere (0 : ℓ²(ℕ, ℝ)) 1, r x = x := by
  sorry

/-- The same question for the complex Hilbert space `ℓ²(ℕ, ℂ)`: the answer is again positive. -/
@[category research solved, AMS 46 54]
theorem scottish_book_36.variants.complex :
    ∃ r : ℓ²(ℕ, ℂ) → ℓ²(ℕ, ℂ), ContinuousOn r (closedBall 0 1) ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧ ∀ x ∈ sphere (0 : ℓ²(ℕ, ℂ)) 1, r x = x := by
  sorry

/-- In finite dimension there is no such retraction (equivalent to the Brouwer fixed point
theorem). -/
@[category textbook, AMS 54 55]
theorem scottish_book_36.variants.finite_dimensional (n : ℕ) :
    ¬ ∃ r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn r (closedBall 0 1) ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x := by
  sorry

end ScottishBook36
