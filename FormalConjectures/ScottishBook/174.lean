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
# Scottish Book Problem 174 (Eidelheit)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 174.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 174,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook174

/-- The space of all sequences of points of the plane, with the topology of coordinatewise
convergence. It is a space of type $(B_0)$ (a Fréchet space). -/
abbrev SeqSpace : Type := ℕ → ℝ × ℝ

/--
Let $U$ be a linear operation defined in a space of type $(B_0)$, mapping this space into itself
and such that the operation $x - \lambda U(x)$ has an inverse for sufficiently small $\lambda$.
Do we then have $(x - \lambda U)^{-1} = x + \lambda U(x) + \lambda^2 U(U(x)) + \dots$?

Not necessarily. In the space of all sequences of points of the plane let $U$ act on the $n$-th
coordinate as $n$ times the rotation by a right angle. Then $x - \lambda U(x)$ is invertible
(with a continuous inverse) for every real $\lambda$, but for every $\lambda \ne 0$ the series
$\sum_k \lambda^k U^k(x)$ diverges (its partial sums do not converge) for a suitable $x$. Proved in `Funktor/Open/P174/Main.lean`;
we know of no published reference.
-/
@[category research solved, question, AMS 46 47]
theorem scottish_book_174 :
    ∃ U : SeqSpace →L[ℝ] SeqSpace,
      (∀ c : ℝ, ∃ e : SeqSpace ≃L[ℝ] SeqSpace, ∀ x, e x = x - c • U x) ∧
        ∀ c : ℝ, c ≠ 0 → ∃ x : SeqSpace, ¬ ∃ y : SeqSpace,
          Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c ^ k • (U ^ k) x) Filter.atTop
            (nhds y) := by
  sorry

open scoped BoundedContinuousFunction in
/--
The same question over the complex numbers. The example of `scottish_book_174` does not survive
complexification: there $x - \lambda U(x)$ is not invertible for $\lambda = \pm i/n$. Here is an
example over $\mathbb{C}$ in which, moreover, the Neumann series diverges at every point other
than $0$.

There are a closed linear subspace $X$ of the countable product of copies of the Banach space of
bounded complex sequences (a closed subspace of a countable product of Banach spaces is a space of
type $(B_0)$), $X \ne 0$, and a continuous linear operator $U$ on $X$ such that
$x - \lambda U(x)$ is invertible with a continuous inverse for every complex $\lambda$, but for
every $\lambda \ne 0$ and every $x \ne 0$ the partial sums of $\sum_k \lambda^k U^k(x)$ do not
converge.

Construction: let $V$ be a quasinilpotent operator on a Banach space $B$ (here the weighted
backward shift $(Va)_n = a_{n+1}/(n+1)$ on bounded sequences), $X$ the space of all sequences
$(f_k)$ in $B$ with $f_k = V f_{k+1}$, and $U$ the shift $(f_k) \mapsto (f_{k+1})$. With
$B = C[0,1]$ and $V$ the Volterra operator this is differentiation on the space of smooth functions
on $[0,1]$ that are flat at $0$. Proved in `Funktor/Open/P174/Complex.lean`.
-/
@[category research solved, AMS 46 47]
theorem scottish_book_174.variants.complex :
    ∃ (X : Submodule ℂ (ℕ → (ℕ →ᵇ ℂ))) (U : X →L[ℂ] X),
      IsClosed (X : Set (ℕ → (ℕ →ᵇ ℂ))) ∧ (∃ x : X, x ≠ 0) ∧
        (∀ c : ℂ, ∃ e : X ≃L[ℂ] X, ∀ x, e x = x - c • U x) ∧
          ∀ c : ℂ, c ≠ 0 → ∀ x : X, x ≠ 0 → ¬ ∃ y : X,
            Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c ^ k • (U ^ k) x) Filter.atTop
              (nhds y) := by
  sorry

open scoped BoundedContinuousFunction in
/--
The same question in a space of type $(B_0)$ with a continuous norm (a continuous seminorm that
vanishes only at $0$), over the real and over the complex numbers at once. The examples of
`scottish_book_174` and of `scottish_book_174.variants.complex` live in spaces without a
continuous norm.

Let $\mathbb{K}$ be $\mathbb{R}$ or $\mathbb{C}$. There are a closed linear subspace $X$ of the
countable product of copies of the Banach space of bounded two-sided sequences in $\mathbb{K}$,
$X \ne 0$, with a continuous norm, and a continuous linear operator $U$ on $X$ such that
$x - \lambda U(x)$ is invertible with a continuous inverse for every $\lambda \in \mathbb{K}$, but
for every $\lambda \ne 0$ and every $x \ne 0$ the partial sums of $\sum_k \lambda^k U^k(x)$ do not
converge.

Construction: as in `scottish_book_174.variants.complex`, with the injective quasinilpotent
two-sided weighted shift $(Va)_n = a_{n+1}/(|n|+1)$, $n \in \mathbb{Z}$; the norm is
$\|f_0\|$. Proved in `Funktor/Open/P174/Norm.lean`.
-/
@[category research solved, AMS 46 47]
theorem scottish_book_174.variants.continuous_norm (𝕜 : Type) [RCLike 𝕜] :
    ∃ (X : Submodule 𝕜 (ℕ → (ℤ →ᵇ 𝕜))) (U : X →L[𝕜] X),
      IsClosed (X : Set (ℕ → (ℤ →ᵇ 𝕜))) ∧ (∃ x : X, x ≠ 0) ∧
        (∃ p : Seminorm 𝕜 X, Continuous p ∧ ∀ x, p x = 0 → x = 0) ∧
          (∀ c : 𝕜, ∃ e : X ≃L[𝕜] X, ∀ x, e x = x - c • U x) ∧
            ∀ c : 𝕜, c ≠ 0 → ∀ x : X, x ≠ 0 → ¬ ∃ y : X,
              Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, c ^ k • (U ^ k) x) Filter.atTop
                (nhds y) := by
  sorry

end ScottishBook174
