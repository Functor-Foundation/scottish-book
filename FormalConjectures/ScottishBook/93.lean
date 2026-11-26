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
# Scottish Book Problem 93 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 93, p. 177, and
  J. Mycielski's commentary there (the early work of Gołąb and Ważewski proves Ward's answer).
- [FMP84] V. Faber, J. Mycielski, P. Pedersen, *On the shortest curve which meets all the lines
  which meet a circle*, Ann. Polon. Math. 44 (1984), 249–266 (cited in the commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 93 and its
  addendum (A. J. Ward, March 23, 1937).
-/

@[expose] public section

open Set

namespace ScottishBook93

/--
Let `R` be a plane set which is the image of `[0, 1]` under a continuous map, and also under a map
whose coordinates are of bounded variation. Is `R` the image of `[0, 1]` under a map that is both
continuous and of bounded variation?

Answered affirmatively by Ward (addendum): `R` even has such a description of length at most twice
the Carathéodory (linear) measure of `R`. Bounded variation is taken for the map into `ℝ × ℝ`
(sup metric), which is equivalent to bounded variation of both coordinates. The second question of
the problem (whether the infimum of the lengths is attained) is
`scottish_book_93.variants.attained`; the `n`-dimensional version of the first question is
`scottish_book_93.variants.euclidean`.
-/
@[category research solved, question, AMS 26 28]
theorem scottish_book_93 (R : Set (ℝ × ℝ))
    (h₁ : ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R)
    (h₂ : ∃ γ : ℝ → ℝ × ℝ, BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R) :
    ∃ γ : ℝ → ℝ × ℝ, ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R := by
  sorry

/--
The first question of the problem in `n`-dimensional Euclidean space, which the problem also asks
about: a subset of `ℝⁿ` which is the image of `[0, 1]` both under a continuous map and under a map
of bounded variation is the image of `[0, 1]` under a map which is both. Bounded variation is taken
for the map into `EuclideanSpace ℝ (Fin n)`, which is equivalent to bounded variation of all `n`
coordinates.
-/
@[category research solved, question, AMS 26 28]
theorem scottish_book_93.variants.euclidean (n : ℕ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (h₁ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R)
    (h₂ : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R) :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧
      BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R := by
  sorry

/--
The second question of the problem, in the plane and in `ℝⁿ`: if `R` has a description by a map
which is continuous and of bounded variation on `[0, 1]`, is the infimum `d` of the lengths of all
such descriptions attained by one of them? The length of a description `γ` is its Jordan length,
the variation `eVariationOn γ (Icc 0 1)` for the Euclidean distance (the length depends on the norm,
so this variant uses `EuclideanSpace ℝ (Fin n)`, not `ℝ × ℝ` with the sup norm). The comparison
runs over all continuous descriptions; those not of bounded variation have length `∞`.

Neither the addendum nor the commentary of the 2015 edition answers this question. The answer is
yes, by a compactness argument (proved in this repository): reparametrize a minimizing sequence with
constant speed, extract a uniformly convergent subsequence (Arzelà–Ascoli; the image of the limit is
still `R`), and use lower semicontinuity of the variation.
-/
@[category research solved, question, AMS 26 28]
theorem scottish_book_93.variants.attained (n : ℕ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (h : ∃ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) ∧
      BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R) :
    ∃ γ₀ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ₀ (Icc 0 1) ∧
      BoundedVariationOn γ₀ (Icc 0 1) ∧ γ₀ '' Icc 0 1 = R ∧
      ∀ γ : ℝ → EuclideanSpace ℝ (Fin n), ContinuousOn γ (Icc 0 1) → γ '' Icc 0 1 = R →
        eVariationOn γ₀ (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) := by
  sorry

end ScottishBook93
