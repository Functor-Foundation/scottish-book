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
# Scottish Book Problem 164 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 164.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 164,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook164

/-- `b` is a neighbour of `a` in the finite set `P`: both are points of `P`, they are different
and no point of `P` lies strictly between them. -/
def IsNeighbor (P : Finset ℝ) (a b : ℝ) : Prop :=
  a ∈ P ∧ b ∈ P ∧ a ≠ b ∧ ∀ c ∈ P, ¬ (a < c ∧ c < b) ∧ ¬ (b < c ∧ c < a)

/-- A permissible step: from `p` one passes to `T p` or to one of the two neighbours of `T p`. -/
def Step (P : Finset ℝ) (T : ℝ → ℝ) (p q : ℝ) : Prop :=
  q = T p ∨ IsNeighbor P (T p) q

/-- `ReachIn P T n p q`: the point `q` can be reached from `p` in exactly `n` permissible steps. -/
inductive ReachIn (P : Finset ℝ) (T : ℝ → ℝ) : ℕ → ℝ → ℝ → Prop
  | refl (p : ℝ) : ReachIn P T 0 p p
  | step {n : ℕ} {p q r : ℝ} : ReachIn P T n p q → Step P T q r → ReachIn P T (n + 1) p r

/--
Let a finite number of points, including $0$ and $1$, be given on the interval $[0, 1]$, a number
$\varepsilon > 0$, and a transformation $T$ of this finite set into itself such that
$|p - T(p)| > \varepsilon$ for every point $p$. A permissible step is passing from a point $p$ to
$T(p)$ or to one of the two neighbours of $T(p)$. Does there exist a universal constant $k$ such
that there is a point $p_0$ from which, in at most $\lfloor k / \varepsilon \rfloor$ permissible
steps, one can reach a point $q$ with $|q - p_0| \ge 1/3$?

As literally stated in [Ul77] the answer is negative: for the six points
$0, 0.1, 0.2, 0.8, 0.9, 1$ with $T(0) = 0.1$, $T(0.1) = 0$, $T(0.2) = 0.1$ (and the mirror image
on the right) no permissible step leaves $\{0, 0.1, 0.2\}$ or $\{0.8, 0.9, 1\}$. The intended
statement presumably had an additional assumption. Proved in `Funktor/Open/P164/Main.lean`.
-/
@[category research solved, question, AMS 5 54]
theorem scottish_book_164 :
    ¬ ∃ k : ℝ, ∀ (P : Finset ℝ) (T : ℝ → ℝ) (ε : ℝ), 0 < ε → 0 ∈ P → 1 ∈ P →
      (∀ p ∈ P, 0 ≤ p ∧ p ≤ 1) → (∀ p ∈ P, T p ∈ P ∧ ε < |p - T p|) →
      ∃ p₀ ∈ P, ∃ q ∈ P, 1 / 3 ≤ |q - p₀| ∧ ∃ m ≤ ⌊k / ε⌋₊, ReachIn P T m p₀ q := by
  sorry

end ScottishBook164
