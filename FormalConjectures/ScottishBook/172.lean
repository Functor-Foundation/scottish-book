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
# Scottish Book Problem 172 (M. Eidelheit)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 172 (June 4, 1938).
  No commentary in Mauldin's 1981 edition.
- [Os02] M. I. Ostrovskii, *Weak\* sequential closures in Banach space theory and their applications*,
  arXiv:math/0203139: nonreflexive Grothendieck spaces are non-separable; Remark 2.5: every
  subspace of the dual of a separable quasi-reflexive Banach space that is not weak\* closed has
  order 1; the first nonreflexive quasi-reflexive space is due to R. C. James.
-/

@[expose] public section

namespace ScottishBook172

open Filter Topology

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weak* sequential closure of a set of functionals: limits of weak* convergent sequences. -/
def weakStarSeqClosure (W : Set (StrongDual ℝ E)) : Set (StrongDual ℝ E) :=
  {f | ∃ g : ℕ → StrongDual ℝ E, (∀ n, g n ∈ W) ∧ ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))}

/-- Property (a), for linear sets: the weak* sequential closure of every linear subspace of `E*` is
weak* sequentially closed. -/
def PropA : Prop :=
  ∀ W : Submodule ℝ (StrongDual ℝ E),
    weakStarSeqClosure E (weakStarSeqClosure E W) ⊆ weakStarSeqClosure E W

/-- Property (b): every weak* convergent sequence of functionals converges weakly in `E*`. -/
def PropB : Prop :=
  ∀ (g : ℕ → StrongDual ℝ E) (f : StrongDual ℝ E),
    (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) →
      ∀ φ : StrongDual ℝ (StrongDual ℝ E), Tendsto (fun n ↦ φ (g n)) atTop (𝓝 (φ f))

/--
A Banach space `E` has property (a) if the weak closure of an arbitrary set of linear functionals is
weakly closed, and property (b) if every weakly convergent sequence of functionals converges weakly
as a sequence of elements of the conjugate space. Does every separable Banach space with (a) have
(b)?

"Weak" for functionals means weak* (sequential). For arbitrary sets, (a) fails already for
`E = ℓ²` (the set `{eₘ + m eₙ : n > m}`), which suggests that linear sets are meant, as in Banach's
theory of weak* closures; we state that reading.
Negative (our inference from [Os02]): James's quasi-reflexive space is separable, has (a) for
subspaces, and is not reflexive, hence not Grothendieck, so (b) fails.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_172 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E], PropA E → PropB E := by
  sorry

/-- Property (a), read literally: the weak* sequential closure of an *arbitrary* set of functionals
is weak* sequentially closed. -/
def PropASet : Prop :=
  ∀ W : Set (StrongDual ℝ E),
    weakStarSeqClosure E (weakStarSeqClosure E W) ⊆ weakStarSeqClosure E W

/--
The literal reading of the problem, with property (a) required for arbitrary sets of functionals.
Under this reading the answer is positive for a trivial reason: a separable Banach space with
property (a) for arbitrary sets is finite-dimensional
(`scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional`), and in a finite-dimensional
space property (b) always holds. Proved in `Funktor/Open/P172/Main.lean`; not reviewed by a human.
This is a remark on the reading of the problem, not a solution of it: it supports the choice of
linear sets in the main statement.
-/
@[category research solved, AMS 46]
theorem scottish_book_172.variants.arbitrary_sets :
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [TopologicalSpace.SeparableSpace E], PropASet E → PropB E := by
  sorry

/--
A separable Banach space has property (a) for arbitrary sets of functionals if and only if it is
finite-dimensional. In a finite-dimensional space weak* convergence of functionals is convergence in
norm, so the weak* sequential closure is the closure in norm. In an infinite-dimensional separable
Banach space there is a sequence of functionals `fₙ` of norm one which converges weak* to zero (take
`fₙ` vanishing at the first `n` points of a dense sequence); for the set `A = {fₘ + m fₙ : m ≥ 2}`
every `fₘ` is a weak* limit of a sequence from `A`, zero is a weak* limit of the `fₘ`, but zero is
not a weak* limit of a sequence from `A` (such a sequence is bounded in norm by the Banach-Steinhaus
theorem, so `m` is bounded along it). Proved in `Funktor/Open/P172/Main.lean`; not reviewed by a
human.
-/
@[category research solved, AMS 46]
theorem scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] : PropASet E ↔ FiniteDimensional ℝ E := by
  sorry

end ScottishBook172
