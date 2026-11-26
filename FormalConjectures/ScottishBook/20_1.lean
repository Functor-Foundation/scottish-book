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
# Scottish Book Problem 20.1 (Mazur, Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 20.1.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 20.1,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

open MvPolynomial

namespace ScottishBook20_1

/-- Given points $P_0, \dots, P_{k-1} \in K^n$ and a polynomial $f$ in $n$ variables, the
polynomial $f(\lambda_0 P_0 + \dots + \lambda_{k-1} P_{k-1})$ in the variables
$\lambda_0, \dots, \lambda_{k-1}$. -/
noncomputable def restrict {K : Type} [CommRing K] {n k : ℕ} (P : Fin k → Fin n → K)
    (f : MvPolynomial (Fin n) K) : MvPolynomial (Fin k) K :=
  bind₁ (fun j ↦ ∑ i, C (P i j) * X i) f

/-- The property defining $k_n$ in [Ul77]: for every irreducible polynomial $f$ in $n$ variables
over $K$ there are $k$ points $P_0, \dots, P_{k-1} \in K^n$ such that
$f(\lambda_0 P_0 + \dots + \lambda_{k-1} P_{k-1})$ is irreducible as a polynomial in the
$\lambda_i$. -/
def HasIrreducibleRestriction (K : Type) [Field K] (n k : ℕ) : Prop :=
  ∀ f : MvPolynomial (Fin n) K, Irreducible f →
    ∃ P : Fin k → Fin n → K, Irreducible (restrict P f)

/--
For every integer $n$ determine the smallest natural number $k_n$ with the following property:
if $f(x_1, \dots, x_n)$ is an irreducible polynomial, then there exist points $P_1, \dots,
P_{k_n}$ such that $f(\lambda_1 P_1 + \dots + \lambda_{k_n} P_{k_n})$, considered as a
polynomial in the variables $\lambda_1, \dots, \lambda_{k_n}$, is irreducible.

Over the complex numbers $k_n = 3$ for all $n \ge 3$. The lower bound is
`scottish_book_20_1.variants.lower_bound`. The upper bound is a Bertini-type theorem for
hyperplane sections through the origin: an irreducible polynomial in $n \ge 4$ variables stays
irreducible on a suitable linear hyperplane. The lower bound is proved in
`Funktor/Open/P20_1/LowerBound.lean`, the upper bound and the main statement in
`Funktor/Open/P20_1/Main.lean`.
The commentary in the second edition of the Scottish Book (Mauldin 2015, pp. 93-94) records the
problem as unsolved; since Bertini's theorem is classical, the answer may be known to specialists.
-/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1 :
    ∀ n ≥ 3, IsLeast {k | HasIrreducibleRestriction ℂ n k} 3 := by
  sorry

/-- The second question of the entry: is the sequence $k_n$ bounded? (Complex case.) The answer
is yes, with bound $3$; proved in `Funktor/Open/P20_1/Main.lean`. -/
@[category research solved, question, AMS 12 14]
theorem scottish_book_20_1.variants.bounded :
    ∃ B, ∀ n, ∃ k ≤ B, HasIrreducibleRestriction ℂ n k := by
  sorry

/-- The lower bound $k_n \ge 3$ for $n \ge 3$ over the complex numbers: the restriction of the
quadratic form $x_1 x_2 - x_3^2$ to a subspace spanned by at most two points is a binary
quadratic form, which is never irreducible over $\mathbb{C}$. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.lower_bound :
    ∀ n ≥ 3, ∀ k, HasIrreducibleRestriction ℂ n k → 3 ≤ k := by
  sorry

/-- The value for one variable over the complex numbers: $k_1 = 1$. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.one :
    IsLeast {k | HasIrreducibleRestriction ℂ 1 k} 1 := by
  sorry

/-- The value for two variables over the complex numbers: $k_2 = 2$. The polynomial $xy - 1$ is
irreducible, and its restriction to a line through the origin is $ab\lambda^2 - 1$, which is
reducible or constant. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.two :
    IsLeast {k | HasIrreducibleRestriction ℂ 2 k} 2 := by
  sorry

/-- The same problem for real polynomials (the entry allows real or complex variables). The value
is again $k_n = 3$ for $n \ge 3$. A polynomial irreducible over $\mathbb{R}$ is either irreducible
over $\mathbb{C}$ or of the form $r(a^2 + b^2)$ with $a + ib$ irreducible over $\mathbb{C}$; in
both cases the complex argument is run with real parameters. Proved in
`Funktor/Open/P20_1/RealMain.lean`. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.real :
    ∀ n ≥ 3, IsLeast {k | HasIrreducibleRestriction ℝ n k} 3 := by
  sorry

/-- The lower bound $k_n \ge 3$ for $n \ge 3$ over the real numbers: the cubic form
$x_1 x_2^2 - x_3^3$ is irreducible, and its restriction to a subspace spanned by at most two
points is a binary cubic form, which over $\mathbb{R}$ always has a linear factor. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.real_lower_bound :
    ∀ n ≥ 3, ∀ k, HasIrreducibleRestriction ℝ n k → 3 ≤ k := by
  sorry

/-- The value for one variable over the real numbers: $k_1 = 1$. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.real_one :
    IsLeast {k | HasIrreducibleRestriction ℝ 1 k} 1 := by
  sorry

/-- The value for two variables over the real numbers: $k_2 = 2$. The polynomial $x y^2 - 1$ is
irreducible, and its restriction to a line through the origin is $c\lambda^3 - 1$, which is
constant or has a real root. -/
@[category research solved, AMS 12 14]
theorem scottish_book_20_1.variants.real_two :
    IsLeast {k | HasIrreducibleRestriction ℝ 2 k} 2 := by
  sorry

end ScottishBook20_1
