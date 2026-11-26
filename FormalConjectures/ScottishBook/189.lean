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
# Scottish Book Problem 189 (A. F. Fermant)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 189 (written in
  Russian in the original manuscript).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), commentary by
  L. V. Ahlfors (the answer appears to be unknown; Landau showed that the largest disc centred at `0`
  on the Riemann surface can be arbitrarily small, and nothing else seems known about the star).
-/

@[expose] public section

namespace ScottishBook189

/-- The principal star of `f`: the points `w` such that the branch of `f⁻¹` with `f⁻¹(0) = 0`
continues along the segment `[0, w]`, i.e. the segment lifts through `f` to a path from `0` in the
unit disc avoiding the critical points of `f`. -/
def principalStar (f : ℂ → ℂ) : Set ℂ :=
  {w | ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 = 0 ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖γ t‖ < 1 ∧ deriv f (γ t) ≠ 0 ∧ f (γ t) = t * w}

/--
Let `w = f(z)` be regular in `|z| < 1`, `f(0) = 0`, `f'(0) = 1`. The "principal star" of `f` is the
largest one-sheeted star-like domain about `w = 0` on the sheet of the Riemann surface of `f⁻¹`
containing `0`. Prove: the principal star contains a disc of radius at least an absolute constant
`B*` (a generalization of Bloch's theorem).

Open as of 1981 (Ahlfors' commentary); we found no later solution. The disc need not be centred at
`0` (centred discs can be arbitrarily small, Landau).
-/
@[category research open, AMS 30]
theorem scottish_book_189 :
    ∃ B > (0 : ℝ), ∀ f : ℂ → ℂ, DifferentiableOn ℂ f (Metric.ball 0 1) → f 0 = 0 → deriv f 0 = 1 →
      ∃ a, Metric.ball a B ⊆ principalStar f := by
  sorry

end ScottishBook189
