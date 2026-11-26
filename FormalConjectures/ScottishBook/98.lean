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
# Scottish Book Problem 98 (Schreier, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 98, p. 183, and its
  remark ("The first problem is still open").
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 98.
- J. Schreier, S. Ulam, *Über topologische Abbildungen der euklidischen Sphären*, Fund. Math. 23
  (1934), 102–118; review JFM 60.0529.02 (zbMATH): the paper works with the full `n`-dimensional
  ball (*Vollkugel*) `Kⁿ` and the space of continuous self-maps of `Kⁿ`.

*Reading.* The entry speaks of the "`n`-dimensional sphere" (and uses `n` both for the dimension
and for the number of maps; below the number of maps is `k`). We read this as the closed unit ball
of `ℝⁿ`. Main reason: under the boundary-sphere reading the first question has an elementary
negative answer, even for continuous generators, which contradicts the remark that it is open. The
degree of a composition is the product of the degrees, maps at uniform distance `< 2` (in
particular, sufficiently close maps) are homotopic and so have the same degree, and every prime is
the degree of some self-map of `Sⁿ`; finitely many generators reach only finitely many primes.
Supporting evidence: according to the JFM review, the cited paper of Schreier and Ulam works with
the full ball (*Vollkugel*) `Kⁿ`. The boundary-sphere reading is recorded below as a variant.
-/

@[expose] public section

namespace ScottishBook98

open scoped ContDiff

/-- The closed unit ball `Kⁿ ⊆ ℝⁿ`. -/
abbrev Ball (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := Metric.closedBall 0 1

/-- The unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`. -/
abbrev Sph (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) := Metric.sphere 0 1

/--
Are there finitely many analytic (here: infinitely differentiable) transformations `f₁, …, fₖ` of the
`n`-dimensional ball into itself such that finite compositions of them approximate arbitrarily well
any continuous transformation of the ball into itself? (The second question, about one-to-one
transformations, is not stated.)

Open according to the remark in Mauldin 2015, p. 183. The entry itself says that "analytic" means
differentiable any number of times, hence `ContDiff ℝ ∞`. Smooth self-maps of the ball are taken as
smooth maps of the ambient space that send the ball into itself (by Whitney–Seeley extension this
is the same as smoothness on the closed ball); approximation is uniform on the ball. For `n = 0` the ball is a point and the answer is trivially yes, hence `1 ≤ n`.
-/
@[category research open, question, AMS 37 54]
theorem scottish_book_98 (n : ℕ) (hn : 1 ≤ n) :
    ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ Set.MapsTo (f i) (Ball n) (Ball n)) ∧
      ∀ g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
        ContinuousOn g (Ball n) → Set.MapsTo g (Ball n) (Ball n) → ∀ ε > 0,
          ∃ w : List (Fin k), ∀ x ∈ Ball n, dist ((w.map f).foldr (· ∘ ·) id x) (g x) < ε := by
  sorry

/--
The reading with the boundary sphere `Sⁿ ⊆ ℝⁿ⁺¹` (`n ≥ 1`) has a negative answer, stated here as
the negation of the same question. Reason (degree theory, not in Mathlib): the degree of a
composition is the product of the degrees, self-maps of `Sⁿ` at uniform distance `< 2` have the
same degree, and for every prime `p` there is a self-map of degree `p`; finitely many generators reach only
finitely many primes. This is an elementary observation, not a result from the literature on the
problem, and it shows why the sphere reading cannot be the intended one.
-/
@[category textbook, AMS 55]
theorem scottish_book_98.variants.sphere (n : ℕ) (hn : 1 ≤ n) :
    ¬ ∃ (k : ℕ) (f : Fin k → EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1))),
      (∀ i, ContDiff ℝ ∞ (f i) ∧ Set.MapsTo (f i) (Sph n) (Sph n)) ∧
      ∀ g : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        ContinuousOn g (Sph n) → Set.MapsTo g (Sph n) (Sph n) → ∀ ε > 0,
          ∃ w : List (Fin k), ∀ x ∈ Sph n, dist ((w.map f).foldr (· ∘ ·) id x) (g x) < ε := by
  sorry

/-- Sanity check: the generator condition of `scottish_book_98` is satisfiable (by a contraction). -/
@[category test, AMS 54]
theorem scottish_book_98.test_generator (n : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • x) ∧
      Set.MapsTo (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) • x) (Ball n) (Ball n) := by
  refine ⟨contDiff_const_smul _, fun x hx ↦ ?_⟩
  simp only [Metric.mem_closedBall, dist_zero_right] at hx ⊢
  rw [norm_smul]
  norm_num
  linarith [norm_nonneg x]

end ScottishBook98
