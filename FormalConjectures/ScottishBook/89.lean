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
# Scottish Book Problem 89 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 89.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 89.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Second Edition Commentary to
  Problem 89 by S. Kwapień, pp. 174–175.
- [Pl97] A. Plichko, Mat. Stud. 7 (1997), 59–60.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook89

/-- The Hilbert space `ℓ²` of square-summable real sequences. -/
abbrev L2 := lp (fun _ : ℕ ↦ ℝ) 2

/-- A convex body whose boundary contains no segment, in a real normed space `E` (in the main
statement `E = L2`). Convex body in Mazur's sense (Problem 64, 2nd ed. p. 145): convex, closed,
bounded, with interior points. -/
def IsStrictlyConvexBody {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (W : Set E) : Prop :=
  Convex ℝ W ∧ IsClosed W ∧ Bornology.IsBounded W ∧ (interior W).Nonempty ∧
    ∀ a ∈ frontier W, ∀ b ∈ frontier W, a ≠ b → ¬ segment ℝ a b ⊆ frontier W

/--
Let `W` be a convex body in `L²` whose boundary contains no segment, `xₙ ∈ W`, `x₀` a boundary
point, and `xₙ → x₀` weakly. Does `xₙ → x₀` strongly? (True when `W` is a ball.)

No: S. Kwapień (2nd ed., pp. 174–175) gives an explicit example in `ℓ²` and, for the second
question, states that a similar example exists whenever weak and norm sequential convergence
differ; for separable spaces this is also Plichko [Pl97] (every separable space without the
Schur property has an equivalent strictly convex norm without the Kadec property; its unit ball is
the required `W`).
Banach's `(L²)` is `L²[0, 1]`, which is linearly isometric to `ℓ²`; convex bodies, boundaries,
segments and weak and strong convergence are preserved by linear isometries. Weak convergence is
convergence of every continuous linear functional. The second question (other spaces) is
`variants.other_spaces`, for separable spaces.
-/
@[category research solved, question, AMS 46 52]
theorem scottish_book_89 :
    ¬ ∀ (W : Set L2) (x : ℕ → L2) (x₀ : L2), IsStrictlyConvexBody W → (∀ n, x n ∈ W) →
      x₀ ∈ frontier W → (∀ f : StrongDual ℝ L2, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) →
      Tendsto x atTop (𝓝 x₀) := by
  sorry

/--
The second question, "examine this problem for the case of other spaces", for separable real
normed spaces: a counterexample as in the first question exists in `E` exactly when some weakly
convergent sequence in `E` does not converge in norm, i.e. when `E` lacks the Schur property.
The "only if" direction is trivial (the counterexample is such a sequence). The "if" direction is
the separable case of S. Kwapień's answer (2nd ed., p. 175), which he states for every Banach space
without the Schur property; for separable spaces it also follows from Plichko [Pl97]. Separability
is used to obtain an injective bounded operator into `ℓ²`, which makes the body strictly convex;
we do not formalize the claim beyond separable spaces (such a body yields an equivalent strictly
convex norm, so the claim can only hold in spaces that admit one). Completeness is not needed.
-/
@[category research solved, AMS 46 52]
theorem scottish_book_89.variants.other_spaces (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E] :
    (∃ (W : Set E) (x : ℕ → E) (x₀ : E), IsStrictlyConvexBody W ∧ (∀ n, x n ∈ W) ∧
      x₀ ∈ frontier W ∧ (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) ∧
      ¬ Tendsto x atTop (𝓝 x₀)) ↔
    ∃ (x : ℕ → E) (x₀ : E), (∀ f : StrongDual ℝ E, Tendsto (fun n ↦ f (x n)) atTop (𝓝 (f x₀))) ∧
      ¬ Tendsto x atTop (𝓝 x₀) := by
  sorry

end ScottishBook89
