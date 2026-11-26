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
# Scottish Book Problem 154 (S. Mazur)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 154 (September 15,
  1936). No commentary in Mauldin's 1981 edition.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 253 (commentary by
  A. Olevskii: both sub-questions have counterexamples, see [Ol90]).
- [Ol90] A. M. Olevskii, *On spectrum-preserving approximation*, Sov. Math. Dokl. 41 (1990), 215–218
  (zbMATH 0725.41028: motivated by this problem, no two of the properties closure (i),
  spectrum-preserving approximation (ii) and a linear summation method (iii) are equivalent).
-/

@[expose] public section

namespace ScottishBook154

open MeasureTheory unitInterval

/-- An orthogonal system of nonzero continuous functions on `[0, 1]`, closed (complete) in `C`:
its linear span is dense in `C([0, 1])`. -/
def IsClosedOrthogonalSystem (φ : ℕ → C(I, ℝ)) : Prop :=
  (∀ n, φ n ≠ 0) ∧ (∀ m n, m ≠ n → ∫ x, φ m x * φ n x = 0) ∧
    Dense (Submodule.span ℝ (Set.range φ) : Set C(I, ℝ))

/-- The `n`-th Fourier coefficient of `f` with respect to `φ`. -/
noncomputable def coeff (φ : ℕ → C(I, ℝ)) (f : C(I, ℝ)) (n : ℕ) : ℝ :=
  (∫ x, f x * φ n x) / ∫ x, φ n x ^ 2

/--
(a) Let `{φₙ}` be an orthogonal system of continuous functions, closed in `C`. If
`f ~ a₁φ₁ + a₂φ₂ + ⋯` is the expansion of a continuous `f` and `n₁, n₂, …` are the indices with
`aₙₖ ≠ 0`, can `f` be approximated uniformly by linear combinations of `φₙ₁, φₙ₂, …`?

Negative [Ol90]: the closure property (i) does not imply spectrum-preserving approximation (ii)
(Olevskii's commentary in the 2015 edition).
-/
@[category research solved, question, AMS 42 46]
theorem scottish_book_154.parts.a :
    ¬ ∀ φ : ℕ → C(I, ℝ), IsClosedOrthogonalSystem φ → ∀ f : C(I, ℝ),
      f ∈ closure (Submodule.span ℝ (φ '' {n | coeff φ f n ≠ 0}) : Set C(I, ℝ)) := by
  sorry

/--
(b) Does there exist a linear summation method `M` such that the expansion of every continuous `f`
in the system `{φₙ}` is uniformly summable by `M` to `f`?

A linear summation method is read as a matrix `(cₖₙ)` with finitely many nonzero entries in each
row: `Σₙ cₖₙ aₙ(f) φₙ → f` uniformly as `k → ∞`. Negative: (iii) implies (ii), so a closed system
without (ii) (part (a)) has no such method; Olevskii's commentary in the 2015 edition gives a
counterexample to this part as well [Ol90].
-/
@[category research solved, question, AMS 42 46]
theorem scottish_book_154.parts.b :
    ¬ ∀ φ : ℕ → C(I, ℝ), IsClosedOrthogonalSystem φ →
      ∃ c : ℕ → ℕ →₀ ℝ, ∀ f : C(I, ℝ),
        Filter.Tendsto (fun k ↦ (c k).sum fun n ckn ↦ (ckn * coeff φ f n) • φ n)
          Filter.atTop (nhds f) := by
  sorry

end ScottishBook154
