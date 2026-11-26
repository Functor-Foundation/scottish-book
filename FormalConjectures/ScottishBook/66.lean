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
# Scottish Book Problem 66 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 66.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 66.
- [MP15] V. Mykhaylyuk, A. Plichko, Colloq. Math. 141 (2015), 175–181, arXiv:1508.06909.
-/

@[expose] public section

open MeasureTheory

namespace ScottishBook66

/-- `f` has partial derivatives `∂f/∂x`, `∂f/∂y`, `∂²f/∂x²`, `∂²f/∂y²` everywhere. -/
def SeparatelyTwiceDifferentiable (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x y, DifferentiableAt ℝ (fun s ↦ f s y) x ∧ DifferentiableAt ℝ (fun t ↦ f x t) y ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun s' ↦ f s' y) s) x ∧
    DifferentiableAt ℝ (fun t ↦ deriv (fun t' ↦ f x t') t) y

/-- The mixed partial derivative `∂²f/∂y∂x = ∂/∂y (∂f/∂x)` exists at `(x, y)`. -/
def MixedPartialExists (f : ℝ → ℝ → ℝ) (x y : ℝ) : Prop :=
  DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ f s t) x) y

/--
If `z = f(x, y)` has the first partial derivatives and the second partial derivatives `∂²f/∂x²`,
`∂²f/∂y²`, do the mixed partial derivatives exist almost everywhere? (True under additional
assumptions, by a remark of Schauder.) The same question for `n` variables.

No [MP15]: a separately twice differentiable function whose partial derivative `∂f/∂x` is
discontinuous in the second variable on a set of positive measure. We state that the mixed
derivative `∂/∂y (∂f/∂x)` fails to exist on a set that is not null (not necessarily measurable).
The question for `n` variables is not stated separately: the counterexample, extended constantly in
the other variables, answers it as well.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_66 :
    ∃ f : ℝ → ℝ → ℝ, SeparatelyTwiceDifferentiable f ∧
      ¬ ∀ᵐ p : ℝ × ℝ ∂volume, MixedPartialExists f p.1 p.2 := by
  sorry

end ScottishBook66
