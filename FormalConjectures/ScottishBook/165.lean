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
# Scottish Book Problem 165 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 165.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 165,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook165

/-- The Lipschitz constant of the map $p_i \mapsto q_i$, $i < n$. -/
noncomputable def lip {E : Type} [MetricSpace E] (p q : ℕ → E) (n : ℕ) : ℝ :=
  sSup {r | ∃ i < n, ∃ j < n, i ≠ j ∧ r = dist (q i) (q j) / dist (p i) (p j)}

/-- The sum $L_n + L'_n$ of the Lipschitz constants of the map $p_i \mapsto q_i$, $i < n$, and of
its inverse. -/
noncomputable def cost {E : Type} [MetricSpace E] (p q : ℕ → E) (n : ℕ) : ℝ :=
  lip p q n + lip q p n

/-- From the index `N` on, the image `q n` is chosen in the unit ball, different from the earlier
images, so that the cost of the first `n + 1` points is minimal. -/
def IsGreedy {E : Type} [NormedAddCommGroup E] (p q : ℕ → E) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → ∀ y : E, ‖y‖ ≤ 1 → (∀ i < n, y ≠ q i) →
    cost p q (n + 1) ≤ cost p (Function.update q n y) (n + 1)

/--
Let $p_n$ be a sequence of rational points in the $n$-dimensional unit sphere. The first $N$
points $p_1, \dots, p_N$ are transformed on $N$ points $q_1, \dots, q_N$ (also located in the same
sphere), all different. We define a transformation on the points $p_n$, $n > N$, by induction:
assume that the images of the earlier points are defined and all different; this mapping has a
Lipschitz constant $L_{n-1}$ and its inverse a Lipschitz constant $L'_{n-1}$. We define the image
of $p_n$ so that the sum $L_n + L'_n$ is minimum. Is the sequence $L_n + L'_n$ bounded?

We read "sphere" as the closed unit ball and take for $(p_n)$ an enumeration of all its rational
points. In dimension one the answer depends on the initial data, see
`scottish_book_165.variants.dimension_one`.
-/
@[category research open, question, AMS 51 54]
theorem scottish_book_165 :
    ∀ (d N : ℕ) (p q : ℕ → EuclideanSpace ℝ (Fin d)), Function.Injective p →
      Set.range p = {x | ‖x‖ ≤ 1 ∧ ∀ i, ∃ r : ℚ, x i = (r : ℝ)} → Function.Injective q →
      (∀ n, ‖q n‖ ≤ 1) → IsGreedy p q N → ∃ C, ∀ n, cost p q n ≤ C := by
  sorry

/-- On the line the sequence $L_n + L'_n$ is unbounded for every injective extension (greedy or
not) of initial data which are not monotone: a map with bounded constants on a dense subset of
$[-1, 1]$ extends to a continuous injective, hence monotone, map of the interval. -/
@[category research solved, AMS 51 54]
theorem scottish_book_165.variants.dimension_one :
    ∀ p q : ℕ → ℝ, Function.Injective p → (∀ n, p n ∈ Set.Icc (-1 : ℝ) 1) →
      Set.Icc (-1 : ℝ) 1 ⊆ closure (Set.range p) → Function.Injective q →
      p 0 < p 1 → p 1 < p 2 → ¬ (q 0 < q 1 ∧ q 1 < q 2) → ¬ (q 2 < q 1 ∧ q 1 < q 0) →
      ¬ ∃ C, ∀ n, cost p q n ≤ C := by
  sorry

end ScottishBook165
