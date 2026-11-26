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
# Scottish Book Problem 16 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 16.
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 16 (p. 82),
  Banach's addendum (May 15, 1941: such a measure exists) and the Solution by R. D. Mauldin and
  J. Mycielski (1981 edition; 2nd ed. pp. 83–85): no such measure for measurable functions from `ℝ`
  to `ℝ`; the answer is yes for functions with values in the unit interval.
-/

@[expose] public section

namespace ScottishBook16

open MeasureTheory unitInterval

/-- Measurable functions from `ℝ` to `[0, 1]`. "Measurable" is Borel measurability here; the
problem may mean Lebesgue measurable functions, and the proof works for that class as well (it only
uses that every function on a countable set extends to a function of the class). The sets `Hₙ`
below are Borel sets of `[0, 1]`; Lebesgue measurable `Hₙ` are covered by the completion of the
measure, since such a set lies between two Borel sets with null difference. -/
abbrev MeasFun : Type := {f : ℝ → I // Measurable f}

/--
To find a Lebesgue measure in the space of all measurable functions satisfying: if `Hₙ` are
measurable sets on the lines `x = xₙ`, then the set of all measurable functions with `f(xₙ) ∈ Hₙ`
has measure `|H₁| · |H₂| ⋯`.

Banach's addendum asserts existence; Mauldin and Mycielski read it as the `[0, 1]`-valued case and
prove it there, while showing that the real-valued case fails (`variants.real_valued`). We state the
`[0, 1]`-valued reading with finitely many distinct points `xₙ` (for a sequence of distinct points
and the infinite product, see `variants.countable`): there is a σ-algebra and a measure on the
measurable functions `ℝ → [0, 1]` for which these cylinder sets are measurable with the product
measure.
We do not require the σ-algebra to contain the Borel sets of the product topology, nor regularity;
the Solution proves this stronger form as well, via a theorem on Haar measures (its part (b)).
-/
@[category research solved, AMS 28 60]
theorem scottish_book_16 :
    ∃ (m : MeasurableSpace MeasFun) (μ : @Measure MeasFun m),
      ∀ (s : Finset ℝ) (H : ℝ → Set I), (∀ x ∈ s, MeasurableSet (H x)) →
        MeasurableSet[m] {f : MeasFun | ∀ x ∈ s, f.1 x ∈ H x} ∧
          μ {f : MeasFun | ∀ x ∈ s, f.1 x ∈ H x} = ∏ x ∈ s, volume (H x) := by
  sorry

/--
The `[0, 1]`-valued reading of Banach's addendum with a sequence of points `xₙ`, as in the problem
(distinct, which is implicit there and needed, see below), and the product `|H₁| · |H₂| ⋯` read as
the infinite product `∏' n, |Hₙ|` (the limit of the partial products, which decrease since
`|Hₙ| ≤ 1`). The Solution by Mauldin and Mycielski (1981; 2nd ed. pp. 83–85) states the product
formula for the product measure on `I^ℝ`, its property (a), for finitely many distinct points, and
transfers the measure to the measurable functions by its part (c); the countable case follows by
continuity from above, since the measure is finite (our step).
Distinctness is needed: for `x₁ = x₂`, `H₁ = H₂` of measure `1/2` and `Hₙ = I` otherwise the set has
measure `1/2`, not `1/4`.
-/
@[category research solved, AMS 28 60]
theorem scottish_book_16.variants.countable :
    ∃ (m : MeasurableSpace MeasFun) (μ : @Measure MeasFun m),
      ∀ (x : ℕ → ℝ), Function.Injective x → ∀ (H : ℕ → Set I), (∀ n, MeasurableSet (H n)) →
        MeasurableSet[m] {f : MeasFun | ∀ n, f.1 (x n) ∈ H n} ∧
          μ {f : MeasFun | ∀ n, f.1 (x n) ∈ H n} = ∏' n, volume (H n) := by
  sorry

/-- Measurable functions from `ℝ` to `ℝ`. -/
abbrev RealMeasFun : Type := {f : ℝ → ℝ // Measurable f}

/--
The real-valued reading has a negative answer (the Solution by Mauldin and Mycielski, 1981; 2nd ed.
p. 83): for the cylinders `{f(1) ∈ [0, 1]}` and `{f(1) ∈ [0, 1], f(2) ∈ [0, 2]}` the required values
would be `1` and `2`, although the second set is contained in the first.
-/
@[category research solved, AMS 28 60]
theorem scottish_book_16.variants.real_valued :
    ¬ ∃ (m : MeasurableSpace RealMeasFun) (μ : @Measure RealMeasFun m),
      ∀ (s : Finset ℝ) (H : ℝ → Set ℝ), (∀ x ∈ s, MeasurableSet (H x)) →
        MeasurableSet[m] {f : RealMeasFun | ∀ x ∈ s, f.1 x ∈ H x} ∧
          μ {f : RealMeasFun | ∀ x ∈ s, f.1 x ∈ H x} = ∏ x ∈ s, volume (H x) := by
  sorry

end ScottishBook16
