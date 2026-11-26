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
# Scottish Book Problem 85 (S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 85.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 164–165 (commentary by
  A. Olevskii: Krantsberg's result answers Problems 85 and 186).
- [Kr74] A. S. Krantsberg, Mat. Sb. 93(135) (1974), 540–553 (abstract: "there is constructed a
  complete orthonormal system with respect to which the Fourier series of piecewise continuous
  non-identically-zero functions diverge a.e.").
-/

@[expose] public section

namespace ScottishBook85

open MeasureTheory Filter Topology

/-- Lebesgue measure on `[0, 1]`. -/
noncomputable def μ : Measure ℝ := volume.restrict (Set.Icc 0 1)

/-- A complete orthonormal system in `L²[0, 1]`. -/
def IsCompleteONS (φ : ℕ → Lp ℝ 2 μ) : Prop :=
  Orthonormal ℝ φ ∧ (Submodule.span ℝ (Set.range φ)).topologicalClosure = ⊤

/-- The expansion of `f` in `φ` diverges at almost every point. -/
def DivergesAE (φ : ℕ → Lp ℝ 2 μ) (f : Lp ℝ 2 μ) : Prop :=
  ∀ᵐ x ∂μ, ¬ ∃ L : ℝ,
    Tendsto (fun N ↦ (∑ n ∈ Finset.range N, inner ℝ (φ n) f • φ n : Lp ℝ 2 μ) x) atTop (𝓝 L)

/--
(a) Does there exist a complete orthonormal system `{φₙ}` in `L²(0, 1)` such that the expansion of
every polynomial diverges almost everywhere? (Known for polynomials of degree less than a given `n`.)

Positive [Kr74]: Krantsberg's system works for every continuous function that is not identically
zero (Mauldin 2015, commentary). Polynomials are nonzero (the expansion of `0` converges).
-/
@[category research solved, question, AMS 42]
theorem scottish_book_85.parts.a :
    ∃ φ : ℕ → Lp ℝ 2 μ, IsCompleteONS φ ∧
      ∀ (p : Polynomial ℝ) (hp : MemLp (fun x ↦ p.eval x) 2 μ), p ≠ 0 → DivergesAE φ (hp.toLp _) := by
  sorry

/--
(b) The same for analytic functions. We take functions analytic on an open set containing `[0, 1]`
and not identically zero there (these are continuous on `[0, 1]`, so [Kr74] applies);
functions analytic only on `(0, 1)` and unbounded near the ends are not covered.
-/
@[category research solved, question, AMS 42]
theorem scottish_book_85.parts.b :
    ∃ φ : ℕ → Lp ℝ 2 μ, IsCompleteONS φ ∧
      ∀ (f : ℝ → ℝ) (U : Set ℝ), IsOpen U → Set.Icc 0 1 ⊆ U → AnalyticOnNhd ℝ f U →
        (∃ x ∈ Set.Icc (0 : ℝ) 1, f x ≠ 0) → ∀ hf : MemLp f 2 μ, DivergesAE φ (hf.toLp _) := by
  sorry

end ScottishBook85
