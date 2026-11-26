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
# Scottish Book Problem 159 (Ruziewicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 159.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 159 and its
  addenda (Sternbach, Mazur).
-/

@[expose] public section

open Set

namespace ScottishBook159

/-- The class `T`: continuous functions on `[0,1]` with `f 0 = 0` and values in `[0,1]`. -/
def T : Set (ℝ → ℝ) :=
  {f | ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, f x ∈ Icc (0 : ℝ) 1}

/--
Is there a power series `P(x) = ∑ aₙ xⁿ` such that for every `ε > 0` there is `N(ε)` with: every
`f ∈ T` is approximated within `ε` on `[0,1]` by some partial sum `Pₙ` with `n ≤ N`?

Answered negatively in Sternbach's addendum (2nd ed., p. 255): the functions `sin² (2ᵏ π x)` are
pairwise at uniform distance `1`, so no `ε ≤ 1/2` can be served by a bounded number of partial sums
(Sternbach uses precision `1/3`). Every `ε > 1/2` is served by the constant `1/2`. Here
`∑ k ∈ Finset.range n` is the partial sum of degree `n - 1`; the bound `n ≤ N` makes the shift
harmless.
-/
@[category research solved, question, AMS 30 41]
theorem scottish_book_159 :
    ¬ ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ T, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε := by
  sorry

/--
The sharp threshold behind `scottish_book_159`, for one precision `ε` at a time: a single power
series serves the whole class `T` with a bounded number of partial sums within `ε` if and only if
`ε > 1/2`. For `ε > 1/2` the constant `1/2` works; for `ε ≤ 1/2` two of `N + 2` functions of `T`
with peak `1` and disjoint interiors of their supports would share a partial sum (pigeonhole). The
addendum (2nd ed., p. 255) does not state the threshold; its distance-`1` argument covers every
`ε ≤ 1/2`, and `ε > 1/2` is trivial.
-/
@[category research solved, AMS 30 41]
theorem scottish_book_159.variants.threshold (ε : ℝ) :
    (∃ a : ℕ → ℝ, ∃ N : ℕ, ∀ f ∈ T, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) ↔ 1 / 2 < ε := by
  sorry

/--
Mazur's addendum (2nd ed., p. 255): for a set `Φ` of continuous functions on `[0,1]` with
`f 0 = 0` and `|f| ≤ M`, a power series with the property of `scottish_book_159` exists for `Φ` if
and only if `Φ` is equicontinuous on `[0,1]`. The addendum states this without proof. Only
`f 0 = 0` is essential (the constants `0, 1/2, 1` are equicontinuous but cannot be served, since all
partial sums take the value `a 0` or `0` at `0`); continuity and the bound `M` follow from either
side.
-/
@[category research solved, AMS 30 41]
theorem scottish_book_159.variants.mazur (Φ : Set (ℝ → ℝ)) (M : ℝ)
    (hΦ : ∀ f ∈ Φ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    (∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) ↔
      EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) := by
  sorry

/--
The necessity half of Mazur's addendum, for an arbitrary set `Φ` of functions: if one power series
serves `Φ` with a bounded number of partial sums for every `ε`, then `Φ` is equicontinuous on
`[0,1]`.
-/
@[category research solved, AMS 30 41]
theorem scottish_book_159.variants.mazur_necessary (Φ : Set (ℝ → ℝ))
    (h : ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) :
    EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) := by
  sorry

end ScottishBook159
