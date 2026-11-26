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
# Scottish Book Problem 7 (Mazur, Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 7, p. 59,
  with the commentary of V. Klee, pp. 59–60.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 7,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [DT79] T. Dobrowolski, H. Toruńczyk, *On metric linear spaces homeomorphic to $\ell_2$ and
  compact convex sets homeomorphic to $Q$*, Bull. Acad. Polon. Sci. Sér. Sci. Math. 27 (1979),
  883–887.
- [DT81] T. Dobrowolski, H. Toruńczyk, *Separable complete ANR's admitting a group structure are
  Hilbert manifolds*, Topology Appl. 12 (1981), 229–235.
- [Kl55] V. Klee, *Some topological properties of convex sets*, Trans. Amer. Math. Soc. 78 (1955),
  30–45.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open scoped lp

namespace ScottishBook7

/--
Are any two closed convex infinite-dimensional subsets of a real Banach space homeomorphic?

Ulam's translation [Ul77] has "closed"; the 2015 edition (p. 59) and [DSZ26] print the question
without it. We keep "closed", which makes the negative answer stronger; the variant
`not_closed` is the printed 2015 wording.

As stated, the answer is trivially negative. [DSZ26] note that the solution of the printed
formulation is trivial (T. Banakh, quoted there, remarked that the problem should have asked for the
classification of closed convex sets); with "closed" it stays trivial. An example (ours): an
infinite-dimensional compact convex set is not homeomorphic to the whole space. Klee's
classification of locally compact closed convex sets [Kl55], quoted in the commentary (p. 60), also
gives non-homeomorphic examples.
"Infinite-dimensional" is read as: the affine span has infinite dimension.
-/
@[category research solved, question, AMS 46 57]
theorem scottish_book_7 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C D : Set E),
      Convex ℝ C → IsClosed C → ¬ FiniteDimensional ℝ (vectorSpan ℝ C) →
      Convex ℝ D → IsClosed D → ¬ FiniteDimensional ℝ (vectorSpan ℝ D) →
      Nonempty (C ≃ₜ D) := by
  sorry

/--
As noted by T. Banakh (see [DSZ26]), the meaningful question is the topological classification of
closed convex sets. A separable closed convex subset of a real Banach space is homeomorphic to
$\ell_2$ if and only if it is not locally compact (Dobrowolski–Toruńczyk [DT79, DT81], extending
Klee's classification of the locally compact case [Kl55]; the statement holds in Fréchet spaces,
see [DSZ26]).
-/
@[category research solved, AMS 46 57]
theorem scottish_book_7.variants.separable_classification
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C : Set E)
    (hconv : Convex ℝ C) (hclosed : IsClosed C) (hsep : TopologicalSpace.IsSeparable C) :
    Nonempty (C ≃ₜ ℓ²(ℕ, ℝ)) ↔ ¬ LocallyCompactSpace C := by
  sorry

/--
The question as printed in the 2015 edition (p. 59) and in [DSZ26], without "closed".
The answer is again negative; [DSZ26] call the solution of this formulation trivial.
-/
@[category research solved, question, AMS 46 57]
theorem scottish_book_7.variants.not_closed :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (C D : Set E),
      Convex ℝ C → ¬ FiniteDimensional ℝ (vectorSpan ℝ C) →
      Convex ℝ D → ¬ FiniteDimensional ℝ (vectorSpan ℝ D) →
      Nonempty (C ≃ₜ D) := by
  sorry

end ScottishBook7
