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
# Scottish Book Problem 181 (Steinhaus)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 181, pp. 271–272,
  with the addenda of Steinhaus and of Mazur (p. 272); the only date printed with the entry,
  December 1, 1939, follows Mazur's addendum. No commentary.
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 181 and its
  addenda, [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
-/

@[expose] public section

namespace ScottishBook181

/--
Find a continuous (or perhaps analytic) positive function `f` with `Σ_{n ∈ ℤ} f(x + n) = 1`
identically in `x`; examine whether `(1/√π) e^{-x²}` is such a function; or prove the impossibility;
or prove uniqueness.

Such functions exist and are not unique (`variants.not_unique`). The Gaussian is not one of them
(`variants.gaussian`). The normalisation `1/√π` is the only possible one: any solution has
`∫_ℝ f = ∫₀¹ Σₙ f(x + n) dx = 1` and `∫ e^{-x²} = √π`, so `variants.gaussian` rules out every
multiple of `e^{-x²}` (this reduction is not formalized).
Mazur's addendum takes `g / Σₙ g(· + n)` for a positive continuous `g` with `Σₙ g(x + n) < ∞`;
this needs the periodic sum to be continuous, which pointwise finiteness does not guarantee, so
`variants.mazur` assumes a summable majorant on `[0, 1]` (true for `e^{-x²}`, with majorant
`e^{-(|n| - 1)²}`). The example printed in the addendum, `g(x) = e^{-x}` in both editions, is a
slip: its series diverges (`e^{-x²}` or `e^{-|x|}` would work). We state
existence of a positive analytic example; the proof in `Funktor/` uses the telescoping example
`φ(x) - φ(x + 1)`, `φ(x) = 1/(1 + eˣ)`, not Mazur's construction.
-/
@[category research solved, AMS 26 42]
theorem scottish_book_181 :
    ∃ f : ℝ → ℝ, AnalyticOnNhd ℝ f Set.univ ∧ (∀ x, 0 < f x) ∧
      ∀ x, HasSum (fun n : ℤ ↦ f (x + n)) 1 := by
  sorry

/-- The Gaussian `(1/√π) e^{-x²}` does not have the property. Steinhaus's addendum (p. 272) argues
by the sign of the second derivative at `0` of `Σₙ e^{-(x + n)²}`; the proof in `Funktor/` compares
the value at `0` with `1`. -/
@[category research solved, AMS 26 42]
theorem scottish_book_181.variants.gaussian :
    ¬ ∀ x : ℝ, HasSum (fun n : ℤ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x + n) ^ 2)) 1 := by
  sorry

/-- Solutions are not unique: there are two different positive analytic solutions (already a
translate of a solution is again one). -/
@[category research solved, AMS 26 42]
theorem scottish_book_181.variants.not_unique :
    ∃ f₁ f₂ : ℝ → ℝ, f₁ ≠ f₂ ∧ (AnalyticOnNhd ℝ f₁ Set.univ ∧ (∀ x, 0 < f₁ x) ∧
      ∀ x, HasSum (fun n : ℤ ↦ f₁ (x + n)) 1) ∧ (AnalyticOnNhd ℝ f₂ Set.univ ∧
      (∀ x, 0 < f₂ x) ∧ ∀ x, HasSum (fun n : ℤ ↦ f₂ (x + n)) 1) := by
  sorry

/-- Mazur's construction, with the hypothesis that makes it work: if `g` is positive and
continuous and the series `Σₙ g(x + n)` has a summable majorant uniformly for `x ∈ [0, 1]`, then
`g / Σₙ g(· + n)` is a positive continuous solution. -/
@[category research solved, AMS 26 42]
theorem scottish_book_181.variants.mazur (g : ℝ → ℝ) (hg : Continuous g) (hpos : ∀ x, 0 < g x)
    (hdom : ∃ u : ℤ → ℝ, Summable u ∧ ∀ n : ℤ, ∀ x ∈ Set.Icc (0 : ℝ) 1, g (x + n) ≤ u n) :
    Continuous (fun x ↦ g x / ∑' m : ℤ, g (x + m)) ∧ (∀ x, 0 < g x / ∑' m : ℤ, g (x + m)) ∧
      ∀ x, HasSum (fun n : ℤ ↦ g (x + n) / ∑' m : ℤ, g (x + n + m)) 1 := by
  sorry

end ScottishBook181
