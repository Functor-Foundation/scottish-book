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
# Scottish Book Problem 110 (Ulam)

*Prize:* one bottle of wine (S. Ulam), October 1, 1935.

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 110, pp. 202–204,
  and the updated commentary.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 110.
- K. Kuperberg, C. Reed, *A rest point free dynamical system on `ℝ³` with uniformly bounded
  orbits*, Fund. Math. 114 (1981), 229–234.
- F. W. Wilson, *On the minimal sets of nonsingular vector fields*, Ann. of Math. 84 (1966),
  529–536 (cited in the commentary: such flows exist on every smooth connected manifold of
  dimension `≥ 3` that is non-compact or has Euler characteristic zero).

Let `M` be a manifold. Is there a constant `K` such that every continuous self-map `f` of `M` with
`‖fⁿ(x) - x‖ < K` for all `n ≥ 1` and all `x` has a fixed point? (The second question, for general
continua, was answered negatively by W. Kuperberg and is not stated here.)

According to the commentary, the question for manifolds has a negative answer: K. Kuperberg and
C. Reed constructed, for every `K > 0`, a flow `φ` on `ℝ³` with all trajectories bounded by `K`
and `φ(n, x) ≠ x` for all `x` and all integers `n ≠ 0`; then `f = φ(1, ·)` is a fixed-point
free homeomorphism with `‖fⁿ(x) - x‖ < K`. A flow with the same properties exists on the closed
manifold `S¹ × S¹ × S¹`.

*Reading.* The entry writes `‖fⁿ(x) - x‖` but does not fix a metric on `M`. For a non-compact
manifold the condition depends a priori on the choice of a compatible metric (it is not invariant
under homeomorphisms), so a negative answer could in principle be won by an odd metric rather than
by dynamics. On a compact manifold all compatible metrics are uniformly equivalent, so the property
"for every `K > 0` there is a fixed-point free `f` with orbits moving points by less than `K`" does
not depend on the metric. The main statement therefore asks the question for compact connected
manifolds; its negation is stronger than the negation over all metric manifolds, and the
non-compact Euclidean case of Kuperberg and Reed is the variant `euclidean`. The constant `K` is
required to be positive; for `K ≤ 0` the condition on `f` is never satisfied. A negative answer
needs dimension at least `3`: a fixed-point free self-map of the circle moves some point by about
half the circle along its orbit, and the addendum to the entry (March 1936) gives a positive answer
for locally contractible `2`-dimensional continua.
-/

@[expose] public section

namespace ScottishBook110

/--
For compact (connected, `n`-dimensional, topological) manifolds the answer is negative: it is not
true that every such manifold admits a constant `K > 0` such that every continuous self-map moving
all points along all iterates by less than `K` has a fixed point (counterexample on
`S¹ × S¹ × S¹`, Mauldin 2015, pp. 202–203).
-/
@[category research solved, question, AMS 37 54 55]
theorem scottish_book_110 :
    ¬ ∀ (n : ℕ) (M : Type) [MetricSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
        [CompactSpace M] [ConnectedSpace M],
      ∃ K > (0 : ℝ), ∀ f : M → M, Continuous f →
        (∀ k ≥ 1, ∀ x, dist (f^[k] x) x < K) → ∃ x₀, f x₀ = x₀ := by
  sorry

/--
The setting of Kuperberg and Reed: for every `K > 0` there is a fixed-point free homeomorphism `f`
of `ℝ³` with `‖fᵏ(x) - x‖ < K` for all `k ≥ 1` and all `x`.
-/
@[category research solved, AMS 37 54]
theorem scottish_book_110.variants.euclidean (K : ℝ) (hK : 0 < K) :
    ∃ f : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      (∀ x, f x ≠ x) ∧ ∀ k ≥ 1, ∀ x, ‖(⇑f)^[k] x - x‖ < K := by
  sorry

/-- Sanity check: without `K > 0` the question would be trivial (for `K = 0` the condition on `f`
is never satisfied, even on a one-point space). -/
@[category test, AMS 54]
theorem scottish_book_110.test_K_pos (M : Type) [MetricSpace M] [Nonempty M] (f : M → M) :
    ¬ ∀ k ≥ 1, ∀ x, dist (f^[k] x) x < 0 := by
  intro h
  obtain ⟨x⟩ := ‹Nonempty M›
  exact absurd (h 1 le_rfl x) (not_lt.2 dist_nonneg)

/-- Sanity check: the condition on `f` in the main statement is satisfiable for every `K > 0`
(by the identity, which of course has fixed points). -/
@[category test, AMS 54]
theorem scottish_book_110.test_id (M : Type) [MetricSpace M] (K : ℝ) (hK : 0 < K) :
    ∀ k ≥ 1, ∀ x : M, dist ((id : M → M)^[k] x) x < K := by
  intro k _ x
  simpa using hK

end ScottishBook110
