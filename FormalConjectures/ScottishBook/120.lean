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
# Scottish Book Problem 120 (W. Orlicz)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 120.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 215 (commentary by
  K. S. Ryutin).
- [Ne74] D. J. Newman, *A general Müntz–Jackson theorem*, Amer. J. Math. 96 (1974), 340–345.
- [LGM96] G. G. Lorentz, M. v. Golitschek, Y. Makovoz, *Constructive approximation: advanced
  problems*, Grundlehren 304, Springer 1996, Chapter 11.

Orlicz asks for the order of approximation of a function satisfying a Hölder condition by
polynomials `∑ aᵢ x^{nᵢ}` whose integer exponents satisfy the Müntz condition `∑ 1 / nᵢ = ∞`. Since
the question asks for an order, the formal statement records the answer described in the 2015
commentary: a Jackson-type estimate in terms of the quantity `ε(Λ)` below (Newman and others).

Modelling choices. The original asks about an interval `(a, b)` and a system without the constant
`x⁰`; we follow the convention of the commentary: `[0, 1]` with `λ₀ = 0`. For `0 < a < b` the
`[0, 1]` estimate still gives a (not sharp) bound, by extending `f` as a constant on `[0, a]` and
rescaling. Uniform approximation (the case `p = ∞` of the commentary); only the upper estimate is
stated (the commentary adds that it is sharp up to the constant). Exponents
`0 = λ₀ < λ₁ < ⋯ < λ_N` are real (integer exponents are a special case); `x ^ λ` is `Real.rpow`.
For exponents `λ₁, …, λ_N` let `B(z) = ∏ⱼ (z - λⱼ) / (z + λⱼ)` and `ε(Λ) = sup_{y ≥ 0} |B(1 + iy) / (1 + iy)|`.
The Müntz condition is what makes `ε(Λ) → 0` as `N → ∞`; the estimate itself holds for every finite
set of exponents, with an absolute constant.
-/

@[expose] public section

namespace ScottishBook120

open Complex Set

/-- Error of best uniform approximation on `[0, 1]` of `f` by `∑ⱼ aⱼ x ^ eⱼ`. -/
noncomputable def bestApprox {N : ℕ} (e : Fin (N + 1) → ℝ) (f : ℝ → ℝ) : ℝ :=
  ⨅ a : Fin (N + 1) → ℝ, ⨆ x : Icc (0 : ℝ) 1, |f x - ∑ j, a j * (x : ℝ) ^ e j|

/-- Modulus of continuity of `f` on `[0, 1]`. -/
noncomputable def modulus (f : ℝ → ℝ) (δ : ℝ) : ℝ :=
  sSup {d | ∃ x ∈ Icc (0 : ℝ) 1, ∃ y ∈ Icc (0 : ℝ) 1, |x - y| ≤ δ ∧ d = |f x - f y|}

/-- The Blaschke-type product `B(z) = ∏_{j=1}^N (z - eⱼ) / (z + eⱼ)`. -/
noncomputable def blaschke {N : ℕ} (e : Fin (N + 1) → ℝ) (z : ℂ) : ℂ :=
  ∏ j : Fin N, (z - e j.succ) / (z + e j.succ)

/-- `ε(Λ) = sup_{y ≥ 0} |B(1 + iy) / (1 + iy)|`. -/
noncomputable def eps {N : ℕ} (e : Fin (N + 1) → ℝ) : ℝ :=
  sSup ((fun y : ℝ ↦ ‖blaschke e (1 + y * I) / (1 + y * I)‖) '' Ici 0)

/-- Admissible exponents: `0 = e₀ < e₁ < ⋯ < e_N`. -/
def Admissible {N : ℕ} (e : Fin (N + 1) → ℝ) : Prop :=
  e 0 = 0 ∧ StrictMono e

/--
For a function satisfying a Hölder condition with exponent `α` and constant `L` on `[0, 1]`, the
error of best approximation by `∑ aⱼ x^{λⱼ}` is at most `A L ε(Λ)^α`, with an absolute constant `A`.
This follows from `variants.modulus` (Mauldin 2015, p. 215).
-/
@[category research solved, AMS 41]
theorem scottish_book_120 :
    ∃ A > 0, ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Admissible e →
      ∀ α L : ℝ, 0 < α → α ≤ 1 → ∀ f : ℝ → ℝ,
        (∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1, |f x - f y| ≤ L * |x - y| ^ α) →
        bestApprox e f ≤ A * L * eps e ^ α := by
  sorry

/--
The Jackson-type estimate of the 2015 commentary (case `p = ∞`): for every continuous `f` on
`[0, 1]`, the error of best approximation is at most `A ω(f, ε(Λ))` with an absolute constant `A`
([Ne74]; [LGM96, Ch. 11]).
-/
@[category research solved, AMS 41]
theorem scottish_book_120.variants.modulus :
    ∃ A > 0, ∀ (N : ℕ) (e : Fin (N + 1) → ℝ), Admissible e →
      ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) →
        bestApprox e f ≤ A * modulus f (eps e) := by
  sorry

/-- Sanity check: with only the exponent `0` (constants), the product `B` is empty. -/
@[category test, AMS 41]
theorem blaschke_zero (e : Fin 1 → ℝ) (z : ℂ) : blaschke e z = 1 := by
  simp [blaschke]

end ScottishBook120
