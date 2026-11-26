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
# Scottish Book Problem 157 (Ward)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 157.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 157 (written in
  English, March 23, 1937).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867, §157 (positive answer by R. J. O'Malley, 1975, according to an anonymous
  comment in Mauldin's edition).
- R. J. O'Malley, *A density property and applications*, Trans. Amer. Math. Soc. 199 (1974),
  75–87 (the paper named in the remark of Mauldin's 2nd edition).
- [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692 (a full proof, through Theorem 1* of R. J. O'Malley,
  *Approximate maxima*, Fund. Math. 94 (1977), 75–81; by their account the first solution is
  D. Ornstein, Illinois J. Math. 15 (1971), 73–76).
-/

@[expose] public section

open MeasureTheory Filter Topology Set

namespace ScottishBook157

/-- A set `E ⊆ ℝ` has density zero at `0`. -/
def DensityZeroAtZero (E : Set ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ (volume (E ∩ Ioo (-r) r)).toReal / (2 * r)) (𝓝[>] 0) (𝓝 0)

/-- A set `E ⊆ (0, ∞)` has right density zero at `0`. -/
def RightDensityZeroAtZero (E : Set ℝ) : Prop :=
  Tendsto (fun r : ℝ ↦ (volume (E ∩ Ioo 0 r)).toReal / r) (𝓝[>] 0) (𝓝 0)

/-- `f` is approximately continuous at `x`: for every `ε > 0`, the set of `h` with
`|f (x + h) - f x| ≥ ε` has density zero at `0`. -/
def ApproxContinuousAt (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∀ ε > 0, DensityZeroAtZero {h | ε ≤ |f (x + h) - f x|}

/-- The upper right approximate derivative of `f` at `x` is positive: for some `c > 0` the set of
`h > 0` with `(f (x + h) - f x) / h > c` does not have right density zero at `0`. -/
def UpperRightApproxDerivPos (f : ℝ → ℝ) (x : ℝ) : Prop :=
  ∃ c > 0, ¬ RightDensityZeroAtZero {h | 0 < h ∧ c < (f (x + h) - f x) / h}

/--
Let `f` be approximately continuous, and at each point let the upper right approximate derivative
of `f` (the upper limit of `(f (x + h) - f x) / h` as `h → 0⁺`, neglecting sets of density zero) be
positive. Is `f` increasing? (Read as nondecreasing, `Monotone`; under the hypotheses this is
equivalent to strictly increasing.)

Yes: Ornstein (1971) and O'Malley, see [DSZ26] and [BHR16]. The upper approximate limit is
positive exactly when, for some `c > 0`, the set where the difference quotient exceeds `c` is not
of density zero.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_157 (f : ℝ → ℝ) (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) : Monotone f := by
  sorry

end ScottishBook157
