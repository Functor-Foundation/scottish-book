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
# Scottish Book Problem 117 (Fréchet)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 117.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 117 (written in
  French) and its addendum (A. J. Ward, March 23, 1937; Fund. Math. 28).
-/

@[expose] public section

open Filter Topology Set

namespace ScottishBook117

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-- The curve parametrized by `γ` has an oriented tangent at the parameter `t₀`: the unit secant
directions from `γ t₀` converge to `u` from the right and to `-u` from the left. -/
def HasOrientedTangentAt (γ : ℝ → E3) (t₀ : ℝ) : Prop :=
  ∃ u : E3, ‖u‖ = 1 ∧
    Tendsto (fun t ↦ ‖γ t - γ t₀‖⁻¹ • (γ t - γ t₀)) (𝓝[>] t₀) (𝓝 u) ∧
    Tendsto (fun t ↦ ‖γ t - γ t₀‖⁻¹ • (γ t - γ t₀)) (𝓝[<] t₀) (𝓝 (-u))

/--
A Jordan curve has an (oriented) tangent at every point. Does it have a parametric representation
in which the coordinates are differentiable functions of the parameter whose derivatives do not
vanish simultaneously?

In general no (Ward, addendum and Fund. Math. 28); but one can achieve this outside a null set of
parameters whose image has linear measure zero. We take a Jordan arc `γ₀([0, 1])` in space with an
oriented tangent at every interior point, and ask for a homeomorphic parametrization of the same
set, differentiable with nonzero derivative at interior parameters.
-/
@[category research solved, question, AMS 26 53]
theorem scottish_book_117 :
    ¬ ∀ γ₀ : ℝ → E3, ContinuousOn γ₀ (Icc 0 1) → InjOn γ₀ (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasOrientedTangentAt γ₀ t) →
      ∃ γ : ℝ → E3, ContinuousOn γ (Icc 0 1) ∧ InjOn γ (Icc 0 1) ∧
        γ '' Icc 0 1 = γ₀ '' Icc 0 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ≠ 0, HasDerivAt γ v t := by
  sorry

/--
The same question for parametrizations that need not be injective: a continuous map of `[0, 1]`
onto the arc, differentiable with nonzero derivative at every interior parameter. The answer stays
negative: the counterexample arc for `scottish_book_117` also works, since its argument does not use
injectivity of the new parametrization (a parameter of the bad point is found by the intermediate
value theorem, between parameters of the two ends of the arc). This strengthens the negative answer
(an observation of ours; Ward's argument adapted).
-/
@[category research solved, AMS 26 53]
theorem scottish_book_117.variants.noninjective :
    ¬ ∀ γ₀ : ℝ → E3, ContinuousOn γ₀ (Icc 0 1) → InjOn γ₀ (Icc 0 1) →
      (∀ t ∈ Ioo (0 : ℝ) 1, HasOrientedTangentAt γ₀ t) →
      ∃ γ : ℝ → E3, ContinuousOn γ (Icc 0 1) ∧
        γ '' Icc 0 1 = γ₀ '' Icc 0 1 ∧ ∀ t ∈ Ioo (0 : ℝ) 1, ∃ v ≠ 0, HasDerivAt γ v t := by
  sorry

end ScottishBook117
