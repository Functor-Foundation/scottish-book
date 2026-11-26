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
# Scottish Book Problem 56 (Mazur, Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 56.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 56,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [AA15] J. M. Almira, Kh. F. Abu-Helaiel, *A qualitative description of graphs of discontinuous
  polynomial functions*, Ann. Funct. Anal. 6 (2015), [arXiv:1401.3273](https://arxiv.org/abs/1401.3273)
  (related: such functions are unbounded on every nonempty open set).
- [PZ98] A. Plichko, A. Zagorodnyuk, *On automatic continuity and three problems of "The Scottish
  Book" concerning the boundedness of polynomial functionals*, J. Math. Anal. Appl. 220 (1998),
  477-494. Theorem 1 there gives the $\limsup$ form for polynomial operators (homogeneous over the
  scalar field) between normed spaces; Theorem 2 gives a counterexample of degree $2$ to the strong
  form on normed spaces of linear dimension $\omega_1$ (for Banach spaces this requires the
  continuum hypothesis). The finite-dimensional case is not treated there; as we read it,
  Remark 1 of [PZ98] claims, under the continuum hypothesis, a counterexample on $\mathbb{R}$ in
  the sense of the entry, which is incompatible with
  `scottish_book_56.variants.real_degree_two` below.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook56

/-- `F` is a functional of degree `m` in the sense of [Ul77]: for all $x_0, h_0$ there are numbers
$a_0, \dots, a_m$ such that $F(x_0 + t h_0) = a_0 + t a_1 + \dots + t^m a_m$ for rational $t$. -/
def IsOfDegree {E : Type} [AddCommGroup E] [Module ℝ E] (F : E → ℝ) (m : ℕ) : Prop :=
  ∀ x h : E, ∃ a : Fin (m + 1) → ℝ, ∀ t : ℚ,
    F (x + (t : ℝ) • h) = ∑ j, a j * (t : ℝ) ^ (j : ℕ)

/-- There are points $x_n \to 0$ such that $|F(x_n + x)| \to +\infty$ for all $x$. -/
def HasBlowUpSequence {E : Type} [NormedAddCommGroup E] (F : E → ℝ) : Prop :=
  ∃ x : ℕ → E, Tendsto x atTop (𝓝 0) ∧ ∀ y, Tendsto (fun n ↦ |F (x n + y)|) atTop atTop

/-- There are points $x_n \to 0$ such that $\limsup_n |F(x_n + x)| = +\infty$ for all $x$. -/
def HasWeakBlowUpSequence {E : Type} [NormedAddCommGroup E] (F : E → ℝ) : Prop :=
  ∃ x : ℕ → E, Tendsto x atTop (𝓝 0) ∧ ∀ y, ∀ C : ℝ, ∃ᶠ n in atTop, C < |F (x n + y)|

/--
In a Banach space $E$ there is given a discontinuous functional $F$ of degree $m$. Do there exist
points $x_n \in E$ such that $x_n \to 0$ and $|F(x_n + x)| \to +\infty$ for all $x \in E$?
"Not solved even for finite-dimensional spaces $E$" [Ul77].

In this generality the answer is negative: there is a Banach space with a discontinuous
functional of degree $2$ for which no such sequence exists
(`scottish_book_56.variants.infinite_dimensional`); in fact such a functional exists in every
infinite-dimensional Banach space (`scottish_book_56.variants.infinite_dimensional_banach`). In
every finite-dimensional space the answer is positive
(`scottish_book_56.variants.finite_dimensional`), so the answer is positive exactly in finite
dimension (`scottish_book_56.variants.iff_finite_dimensional`). The weaker question with
$\limsup$ has a positive answer in every normed space (`scottish_book_56.variants.weak`).
Proved in `Funktor/Open/P56/`. Earlier work: [PZ98] has the $\limsup$ form for polynomial operators
in the usual sense and, under the continuum hypothesis, a counterexample of degree $2$ in Banach
spaces of the cardinality of the continuum; the statements here hold in ZFC.
-/
@[category research solved, question, AMS 39 46]
theorem scottish_book_56 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℕ) (F : E → ℝ),
      IsOfDegree F m → ¬ Continuous F → HasBlowUpSequence F := by
  sorry

/-- A counterexample to the strong question in infinite dimension: a Banach space $E$ and a
discontinuous functional $F$ of degree $2$ on $E$ such that for every sequence $x_n \to 0$ there
is $x$ for which $|F(x_n + x)|$ does not tend to $+\infty$.

Proved in `Funktor/Open/P56/CounterSpace.lean`: $E = G \times G \times G$ with $G$ the space of
bounded sequences, and $F(x_1, x_2, x_3) = 2[\beta(x_1, x_2) + \beta(x_2, x_3) + \beta(x_3, x_1)]$
for a bilinear form $\beta$ built from a Hamel basis of $G$ (the construction uses the axiom of
choice). Under the continuum hypothesis such an example follows from [PZ98, Theorem 2]. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.infinite_dimensional :
    ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (_ : CompleteSpace E)
      (F : E → ℝ), IsOfDegree F 2 ∧ ¬ Continuous F ∧ ¬ HasBlowUpSequence F := by
  sorry

/-- The counterexample exists in every infinite-dimensional Banach space with at most continuum
many points: there is a discontinuous functional of degree $2$ without a blow-up sequence.

Proved in `Funktor/Open/P56/GeneralMain.lean`: a Hamel basis of $E$ has the cardinality of the
continuum (`FormalConjecturesForMathlib/Analysis/Normed/Module/HamelRank.lean`), its index set is
split into three classes, and the functional is the cyclic form built from the three algebraic
blocks. The construction uses the
axiom of choice. Under the continuum hypothesis this is [PZ98, Theorem 2]; here it is proved in
ZFC. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.infinite_dimensional_continuum :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E → Cardinal.mk E ≤ Cardinal.continuum →
        ∃ F : E → ℝ, IsOfDegree F 2 ∧ ¬ Continuous F ∧ ¬ HasBlowUpSequence F := by
  sorry

/-- For separable Banach spaces the strong question of Problem 56 has a positive answer exactly
in finite dimension. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.separable_iff :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E],
      (∀ (m : ℕ) (F : E → ℝ), IsOfDegree F m → ¬ Continuous F → HasBlowUpSequence F) ↔
        FiniteDimensional ℝ E := by
  sorry

/-- The counterexample exists in every infinite-dimensional Banach space, without any restriction
on its cardinality. Proved in `Funktor/Open/P56/GeneralAll.lean`; in addition to the construction
of `scottish_book_56.variants.infinite_dimensional_continuum` one needs that a Banach space has
as many sequences as points (`Funktor/Open/P56/CardBanach.lean`). -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.infinite_dimensional_banach :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      ¬ FiniteDimensional ℝ E →
        ∃ F : E → ℝ, IsOfDegree F 2 ∧ ¬ Continuous F ∧ ¬ HasBlowUpSequence F := by
  sorry

/-- The complete answer to the strong question of Problem 56: in a Banach space $E$ every
discontinuous functional of finite degree has a blow-up sequence if and only if $E$ is
finite-dimensional. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.iff_finite_dimensional :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      (∀ (m : ℕ) (F : E → ℝ), IsOfDegree F m → ¬ Continuous F → HasBlowUpSequence F) ↔
        FiniteDimensional ℝ E := by
  sorry

/-- The weaker question of the entry: "or even only $\limsup |F(x_n + x)| = +\infty$ for all
$x$".

The answer is positive for every degree $m$ and every real Banach space: proved in
`Funktor/Open/P56/WeakAll.lean` (mixed differences vanish beyond order $m$ by the
Fréchet–Djoković identity; the sequence consists of the vertices of small parallelepipeds on
which a mixed difference is large). For polynomial operators in the usual sense (homogeneous over
the scalar field) this is [PZ98, Theorem 1]; here the degree is taken in the rational sense of
the entry. -/
@[category research solved, question, AMS 39 46]
theorem scottish_book_56.variants.weak :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (m : ℕ) (F : E → ℝ),
      IsOfDegree F m → ¬ Continuous F → HasWeakBlowUpSequence F := by
  sorry

/-- The case $m = 1$: a discontinuous functional of degree one is, up to a constant, a
discontinuous additive functional, which is unbounded on every neighbourhood of zero. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.degree_one :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ),
      IsOfDegree F 1 → ¬ Continuous F → HasBlowUpSequence F := by
  sorry

/-- The first case left open by the entry: $E = \mathbb{R}$ and $m = 2$. Proved in
`Funktor/Open/P56/DegreeTwo.lean`. As we read it, [PZ98, Remark 1] asserts (without proof, under
the continuum hypothesis) a discontinuous functional of degree $2$ on $\mathbb{R}$, in the sense
of the entry, without a blow-up sequence; this theorem excludes that. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.real_degree_two :
    ∀ F : ℝ → ℝ, IsOfDegree F 2 → ¬ Continuous F → HasBlowUpSequence F := by
  sorry

/-- The weak property for $m = 2$ in an arbitrary normed space: for a discontinuous functional of
degree two there are points $x_n \to 0$ with $\limsup_n |F(x_n + x)| = +\infty$ for all $x$. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.weak_degree_two :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → ℝ),
      IsOfDegree F 2 → ¬ Continuous F → HasWeakBlowUpSequence F := by
  sorry

/-- The strong property for $m = 2$ in every finite-dimensional real normed space. This is the
case which [Ul77] describes as "not solved even for finite-dimensional spaces", for the first
nontrivial degree. -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.finite_dimensional_degree_two :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (F : E → ℝ),
      IsOfDegree F 2 → ¬ Continuous F → HasBlowUpSequence F := by
  sorry

/-- The strong property in every finite-dimensional real normed space and for every degree $m$:
the case which [Ul77] describes as "not solved even for finite-dimensional spaces". -/
@[category research solved, AMS 39 46]
theorem scottish_book_56.variants.finite_dimensional :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ)
      (F : E → ℝ), IsOfDegree F m → ¬ Continuous F → HasBlowUpSequence F := by
  sorry

/-- The hypotheses of the problem can be satisfied: there is a discontinuous functional of
degree one on $\mathbb{R}$ (a discontinuous $\mathbb{Q}$-linear function, from a Hamel basis). -/
@[category test, AMS 39 46]
theorem scottish_book_56.variants.exists_discontinuous :
    ∃ F : ℝ → ℝ, IsOfDegree F 1 ∧ ¬ Continuous F := by
  sorry

end ScottishBook56
