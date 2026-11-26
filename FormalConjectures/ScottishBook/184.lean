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
# Scottish Book Problem 184 (Saks)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 184.
- [Er19] A. Eremenko, *A problem of Stanislaw Saks*, Mat. Stud. 52 (2019), 173–175.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Complex Set

namespace ScottishBook184

/-- Subharmonic on an open set `U ⊆ ℂ`: upper semicontinuous with the local sub-mean-value
property on small circles. -/
def IsSubharmonicOn (φ : ℂ → ℝ) (U : Set ℂ) : Prop :=
  UpperSemicontinuousOn φ U ∧
    ∀ z ∈ U, ∃ r > 0, ∀ R ∈ Ioo (0 : ℝ) r, φ z ≤ Real.circleAverage φ z R

/--
A subharmonic function `φ` has everywhere second partial derivatives `φ_xx`, `φ_yy`. Is
`Δφ = φ_xx + φ_yy ≥ 0` everywhere? (Prize: one kilo of bacon.)

Answered affirmatively by Eremenko [Er19], as reported in [DSZ26]. The partial derivatives are
derivatives along horizontal and vertical lines: `φx`, `φy` are the first partials and `φxx`,
`φyy` the partials of `φx` in `x` and of `φy` in `y`.
-/
@[category research solved, question, AMS 31]
theorem scottish_book_184 (U : Set ℂ) (hU : IsOpen U) (φ φx φy φxx φyy : ℂ → ℝ)
    (hφ : IsSubharmonicOn φ U)
    (hx : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ φ (t + z.im * I)) (φx z) z.re)
    (hy : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ φ (z.re + t * I)) (φy z) z.im)
    (hxx : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ φx (t + z.im * I)) (φxx z) z.re)
    (hyy : ∀ z ∈ U, HasDerivAt (fun t : ℝ ↦ φy (z.re + t * I)) (φyy z) z.im) :
    ∀ z ∈ U, 0 ≤ φxx z + φyy z := by
  sorry

end ScottishBook184
