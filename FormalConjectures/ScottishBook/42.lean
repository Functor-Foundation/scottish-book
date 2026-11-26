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
# Scottish Book Problem 42 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 42 with
  Mazur's Theorem stated under it and M. Zarichnyi's Second Edition Commentary (p. 115).
- [NQS79] S. B. Nadler Jr., J. E. Quinn, N. M. Stavrakas, *Hyperspaces of compact convex sets*,
  Pacific J. Math. 83 (1979), no. 2, 441–462.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

namespace ScottishBook42

open scoped Pointwise

/-- The nonempty closed convex subsets of the closed ball of radius `r` in `ℝⁿ`, with the
Hausdorff metric. -/
def ConvexSubsets (n : ℕ) (r : ℝ) :
    Set (TopologicalSpace.NonemptyCompacts (EuclideanSpace ℝ (Fin n))) :=
  {C | Convex ℝ (C : Set (EuclideanSpace ℝ (Fin n))) ∧
    (C : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.closedBall 0 r}

/--
To every convex closed set `X` contained in a ball `K` of Euclidean space a convex closed set
`f(X) ⊆ K` is assigned, continuously in the Hausdorff metric. Is there a fixed point?

Answered affirmatively already in the Book: Mazur's Theorem, printed under the problem, covers
the class of all nonempty closed convex subsets of `K` (`scottish_book_42.variants.mazur`).
Zarichnyi's commentary (2nd ed., p. 115) gives the modern route: an embedding of the nonempty convex
compacta into a normed space that preserves convex combinations, then Schauder's theorem. For
`n ≥ 2` and `r > 0` the hyperspace is even homeomorphic to the Hilbert cube [NQS79] (for `n = 1` it
is a triangle, for `n = 0` or `r = 0` a point); see also the survey [DSZ26].

Reading: the "sphere" `K` is the closed ball (Polish *kula*), centred at the origin without loss
of generality. For an open ball the answer would be negative: `X ↦ (X + p) / 2` for a boundary
point `p` has no fixed point. The empty set is excluded: in the Hausdorff extended metric it is an
isolated point, so sending `∅` to `K` and every nonempty set to `∅` would be a continuous map
without fixed points. Closed bounded sets in `ℝⁿ` are compact, and `r ≥ 0` is needed for the
family to be nonempty.
-/
@[category research solved, question, AMS 52 54]
theorem scottish_book_42 (n : ℕ) (r : ℝ) (hr : 0 ≤ r) (f : ConvexSubsets n r → ConvexSubsets n r)
    (hf : Continuous f) : ∃ X, f X = X := by
  sorry

/--
Mazur's Theorem, stated in the Book under Problem 42: let `E` be a class of closed convex sets
contained in `K` such that (1) with `A` and `B` it contains `t A + (1 - t) B` for `0 ≤ t ≤ 1`
(Minkowski combination) and (2) it contains the Hausdorff limit of every convergent sequence of
its members. Then every continuous map of `E` into itself has a fixed point. We add that `E` is
nonempty, which the Book leaves implicit (for `E = ∅` there is no fixed point). The class of all
nonempty closed convex subsets of `K` satisfies (1) and (2), which answers the problem; another
example given in the Book is the class of sets of diameter at most a given `δ > 0`.
-/
@[category research solved, AMS 52 54]
theorem scottish_book_42.variants.mazur (n : ℕ) (r : ℝ) (E : Set (ConvexSubsets n r))
    (hne : E.Nonempty)
    (hcomb : ∀ A ∈ E, ∀ B ∈ E, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ C ∈ E,
      (C.1 : Set (EuclideanSpace ℝ (Fin n))) =
        t • (A.1 : Set (EuclideanSpace ℝ (Fin n))) +
          (1 - t) • (B.1 : Set (EuclideanSpace ℝ (Fin n))))
    (hlim : ∀ (A : ℕ → ConvexSubsets n r) (X : ConvexSubsets n r), (∀ k, A k ∈ E) →
      Filter.Tendsto A Filter.atTop (nhds X) → X ∈ E)
    (f : E → E) (hf : Continuous f) : ∃ X, f X = X := by
  sorry

end ScottishBook42
