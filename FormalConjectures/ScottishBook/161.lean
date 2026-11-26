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
# Scottish Book Problem 161 (M. Kac)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 161 (June 10, 1937).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, Problem 161, p. 258; its
  remark points to Kac's lecture in that volume and to [Ka49]. Kac discusses the problem in
  Chapter 2 (*A personal history of the Scottish Book*), pp. 17–18; the remark's "pages 17–26"
  does not match the pagination of the 2015 edition, where that chapter is pp. 13–20.
- [Ka46] M. Kac, *On the distribution of values of sums of the type Σ f(2^k t)*, Ann. of Math. (2)
  47 (1946), 33–49.
- [Ka49] M. Kac, *Probability methods in some problems of analysis and number theory*, Bull. Amer.
  Math. Soc. 55 (1949), 390–408.
- [SZ47] R. Salem, A. Zygmund, *On lacunary trigonometric series*, Proc. Nat. Acad. Sci. USA 33
  (1947), 333–338 (central limit theorem for all Hadamard gap sequences `rₙ₊₁ / rₙ > q > 1`).
- [LP19] G. Leobacher, J. Prochno, arXiv:1911.07733 (survey; attributes the case of very large gaps
  to Kac, 1939).
-/

@[expose] public section

namespace ScottishBook161

open MeasureTheory Filter Topology Real

/-- The Lebesgue measure of `{x ∈ [0, 1] : (Σ_{k < n} sin(2π rₖ x)) / √n < ω}`. -/
noncomputable def distr (r : ℕ → ℕ) (ω : ℝ) (n : ℕ) : ℝ :=
  (volume {x ∈ Set.Icc (0 : ℝ) 1 |
    (∑ k ∈ Finset.range n, Real.sin (2 * π * r k * x)) / Real.sqrt n < ω}).toReal

/-- The limit law: `(1/√π) ∫_{-∞}^{ω} e^{-y²} dy`. -/
noncomputable def gauss (ω : ℝ) : ℝ :=
  (Real.sqrt π)⁻¹ * ∫ y in Set.Iic ω, Real.exp (-y ^ 2)

/--
Kac's theorem (as printed in the 2015 edition, p. 258): if the integers `rₙ` satisfy
`rₙ - (r₁ + ⋯ + rₙ₋₁) → ∞`, then
`|{0 < x < 1 : a < (sin 2πr₁x + ⋯ + sin 2πrₙx)/√n < b}| → (1/√π) ∫_a^b e^{-y²} dy`
(for example `rₙ = 2^{n²}`). Problem: is the theorem true for `rₙ = 2ⁿ`? (There
`rₙ - (r₁ + ⋯ + rₙ₋₁) = 2` for all `n`.)

Positive (Kac [Ka46]; Salem–Zygmund [SZ47] for all Hadamard gap sequences). The hypothesis of the
theorem is garbled in the OCR of LA-6832; the fragments agree with the 2015 edition. We state the
equivalent form with distribution functions, `{x ∈ [0, 1] : … < ω}` (the limit law is continuous and
the laws are tight, so the two forms are equivalent); indices start at `0`, so `rₖ = 2^{k+1}`.
-/
@[category research solved, question, AMS 42 60]
theorem scottish_book_161 (ω : ℝ) :
    Tendsto (distr (fun k ↦ 2 ^ (k + 1)) ω) atTop (𝓝 (gauss ω)) := by
  sorry

/-- Kac's theorem for very large gaps `rₙ₊₁ / rₙ → ∞` (Kac 1939, as cited in [LP19]); this
hypothesis implies the one of `variants.kac`. -/
@[category research solved, AMS 42 60]
theorem scottish_book_161.variants.largeGaps (r : ℕ → ℕ)
    (hgap : Tendsto (fun n ↦ (r (n + 1) : ℝ) / r n) atTop atTop) (ω : ℝ) :
    Tendsto (distr r ω) atTop (𝓝 (gauss ω)) := by
  sorry

/-- Kac's theorem as printed in the entry of the 2015 edition (p. 258): if
`rₙ - (r₁ + ⋯ + rₙ₋₁) → ∞`, the distribution of the normalised sums tends to the Gaussian law.
The entry says "integers"; here `rₙ ∈ ℕ` (for natural numbers the hypothesis forces `rₙ → ∞`). -/
@[category research solved, AMS 42 60]
theorem scottish_book_161.variants.kac (r : ℕ → ℕ)
    (hgap : Tendsto (fun n ↦ (r n : ℝ) - ∑ k ∈ Finset.range n, (r k : ℝ)) atTop atTop) (ω : ℝ) :
    Tendsto (distr r ω) atTop (𝓝 (gauss ω)) := by
  sorry

/-- The example printed in the entry (2015 edition, p. 258): `rₙ = 2^{n²}`. -/
@[category research solved, AMS 42 60]
theorem scottish_book_161.variants.example (ω : ℝ) :
    Tendsto (distr (fun k ↦ 2 ^ ((k + 1) ^ 2)) ω) atTop (𝓝 (gauss ω)) := by
  sorry

end ScottishBook161
