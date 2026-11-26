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
# Scottish Book Problem 121 (Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 121.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 121.
- [AGK86] M. Akita, K. Goto, T. Kano, *A problem of Orlicz in the Scottish Book*, Proc. Japan
  Acad. Ser. A 62 (1986), 267–269.
- [Ko15] S. Konyagin, second edition commentary to Problem 121, in Mauldin (ed.), op. cit., p. 216.
- [Ga83] S. Sh. Galstyan, *Everywhere divergent trigonometric Fourier series with rapidly
  decreasing coefficients*, Mat. Sb. 122(164) (1983), 157–167; Math. USSR Sb. 50 (1985), 151–161.
- [Ga85] S. Sh. Galstyan, *Everywhere divergent trigonometric series*, Mat. Zametki 37 (1985),
  186–191; Math. Notes 37 (1985), 105–108.
- [Ca66] L. Carleson, *On convergence and growth of partial sums of Fourier series*, Acta Math. 116
  (1966), 135–157.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook121

/--
Give an example of a trigonometric series `Σ (aₙ cos nx + bₙ sin nx)` that diverges everywhere and
satisfies `Σ (|aₙ|^{2+ε} + |bₙ|^{2+ε}) < ∞` for every `ε > 0`.

Such series exist. The second edition commentary [Ko15] obtains the example from theorems of
Galstyan [Ga83, Ga85] and recalls Carleson's theorem [Ca66], which shows that `ε = 0` is impossible:
a series with `∑ (aₙ² + bₙ²) < ∞` converges almost everywhere. An explicit example is given in
[AGK86] (according to its zbMATH review, `aₙ = cos(2παn log n)/√n`, `bₙ = -sin(2παn log n)/√n` for certain
`α`, e.g. `α = 1/log 2`). We state existence. The exponent `2 + ε` is as printed in the second
edition (p. 216; the book prints `aₙ^(2+ε)`, we take absolute values). Coefficients are indexed from
`n = 1` (`a k` is the coefficient of `cos ((k + 1) x)`).
-/
@[category research solved, AMS 42]
theorem scottish_book_121 :
    ∃ a b : ℕ → ℝ, (∀ x : ℝ, ¬ ∃ L, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (a k * Real.cos ((k + 1 : ℝ) * x) + b k * Real.sin ((k + 1 : ℝ) * x))) atTop (𝓝 L)) ∧
      ∀ ε > (0 : ℝ), Summable fun k ↦ |a k| ^ (2 + ε) + |b k| ^ (2 + ε) := by
  sorry

/--
A coefficient condition closer to Carleson's threshold `∑ (aₙ² + bₙ²) < ∞`: an everywhere
divergent series with `∑ (aₙ² + bₙ²) / log (n + 1) < ∞`. This follows from Galstyan's theorem
[Ga83] (coefficients `O(εₙ)` for any nonincreasing `εₙ → 0` with `∑ εₙ² = ∞`), quoted in the
commentary [Ko15]. The two coefficient conditions are incomparable; one series satisfies both.
-/
@[category research solved, AMS 42]
theorem scottish_book_121.variants.log :
    ∃ a b : ℕ → ℝ, (∀ x : ℝ, ¬ ∃ L, Tendsto (fun N ↦ ∑ k ∈ Finset.range N,
        (a k * Real.cos ((k + 1 : ℝ) * x) + b k * Real.sin ((k + 1 : ℝ) * x))) atTop (𝓝 L)) ∧
      Summable fun k ↦ (a k ^ 2 + b k ^ 2) / Real.log (k + 2) := by
  sorry

end ScottishBook121
