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
# Scottish Book Problem 126 (M. Kac)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 126 and the addendum
  (solved affirmatively by A. Khintchin, to appear in the fourth communication on independent
  functions in Studia Math., vol. 6 or 7). The formula is garbled in the scan.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 221 (readable statement;
  the addendum names vol. 7).
- The fourth note of the series on independent functions in Studia Math. 7 is, as far as we can
  tell, M. Kac, H. Steinhaus, *Sur les fonctions indépendantes IV (Intervalle infini)*, Studia Math.
  7 (1938) (zbMATH); we have not seen whether Khintchin's argument appears there.
-/

@[expose] public section

namespace ScottishBook126

open MeasureTheory Filter Topology intervalIntegral

/--
If `∫₀¹ f = 0` and `∫₀¹ f² = ∞`, show that `(∫₀¹ exp(i f(x) / √n) dx)ⁿ → 0` as `n → ∞`. (If
`∫₀¹ f² = A < ∞`, the limit is `e^{-A/2}`: both editions print `e^{-1/2}`, right only for `A = 1`;
see `variants.finite_variance`.)

Solved affirmatively by Khintchin (addendum). We take `f` integrable on `[0, 1]` (without
integrability the Bochner integral in `∫₀¹ f = 0` would be a junk value) and not square integrable
there.
-/
@[category research solved, AMS 42 60]
theorem scottish_book_126 (f : ℝ → ℝ) (hf : IntegrableOn f (Set.Icc 0 1))
    (h0 : ∫ x in (0 : ℝ)..1, f x = 0) (h2 : ¬ MemLp f 2 (volume.restrict (Set.Icc 0 1))) :
    Tendsto (fun n : ℕ ↦ (∫ x in (0 : ℝ)..1,
      Complex.exp (Complex.I * ((f x / Real.sqrt n : ℝ) : ℂ))) ^ n) atTop (𝓝 0) := by
  sorry

/--
Our strengthening (not in the book): the hypotheses `∫₀¹ f = 0` and `f ∈ L¹` are not needed: for
every `f` that is a.e. strongly measurable on `[0, 1]` and not square integrable there,
`(∫₀¹ exp(i f(x) / √n) dx)ⁿ → 0`.
-/
@[category research solved, AMS 42 60]
theorem scottish_book_126.variants.measurable (f : ℝ → ℝ)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc 0 1)))
    (h2 : ¬ MemLp f 2 (volume.restrict (Set.Icc 0 1))) :
    Tendsto (fun n : ℕ ↦ (∫ x in (0 : ℝ)..1,
      Complex.exp (Complex.I * ((f x / Real.sqrt n : ℝ) : ℂ))) ^ n) atTop (𝓝 0) := by
  sorry

/--
Our generalisation of `variants.measurable` (not in the book): the interval `[0, 1]` plays no
role. For every probability space `(Ω, μ)` and every a.e. strongly measurable `f : Ω → ℝ` that is
not square integrable, `(∫ exp(i f / √n) dμ)ⁿ → 0`. In probabilistic language: if a real random
variable `X` has infinite second moment, its characteristic function satisfies `φ_X(1/√n)ⁿ → 0`.
-/
@[category research solved, AMS 42 60]
theorem scottish_book_126.variants.probability {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : AEStronglyMeasurable f μ) (h2 : ¬ MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, Complex.exp (Complex.I * ((f x / Real.sqrt n : ℝ) : ℂ)) ∂μ) ^ n)
      atTop (𝓝 0) := by
  sorry

/--
The parenthetical remark of the problem: if `∫₀¹ f = 0` and `∫₀¹ f² = A < ∞`, then
`(∫₀¹ exp(i f(x) / √n) dx)ⁿ → e^{-A/2}` (the characteristic-function step of the central limit
theorem for `f` as a random variable on `[0, 1]`). The book (LA-6832 and the 2nd ed., p. 221)
prints the limit as `e^{-1/2}`, which is the case `A = 1`; we state the general value.
-/
@[category textbook, AMS 42 60]
theorem scottish_book_126.variants.finite_variance (f : ℝ → ℝ)
    (hf : MemLp f 2 (volume.restrict (Set.Icc 0 1))) (h0 : ∫ x in (0 : ℝ)..1, f x = 0) :
    Tendsto (fun n : ℕ ↦ (∫ x in (0 : ℝ)..1,
      Complex.exp (Complex.I * ((f x / Real.sqrt n : ℝ) : ℂ))) ^ n) atTop
      (𝓝 (Complex.exp (-((∫ x in (0 : ℝ)..1, f x ^ 2 : ℝ) : ℂ) / 2))) := by
  sorry

end ScottishBook126
