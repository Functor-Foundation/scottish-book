/-
Copyright 2026 Functor Foundation.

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
import FormalConjecturesForMathlib.Analysis.Normed.Module.ApproximationProperty
import Funktor.Goose.Assembly

/-!
# Bonus X1: a closed subspace of `c₀` without the approximation property

Davie's data from `Funktor/Goose/Assembly` (the columns `vcol p` and the weights `Wt`, the same
data that answer Problem 153 in Mazur's formulation) satisfy the hypotheses of the trace
obstruction `ApproximationProperty.exists_c0_subspace_not_of_trace` in the library: the columns
decay along the rows and tend to `0`, the weights are absolutely summable, (Z) is `hZ_davie` and
the trace (T) equals `1` (`hT_davie`).

Hence `c₀ = C₀(ℕ, ℂ)` has a closed separable subspace without the approximation property
(Enflo 1973; the construction is Davie's 1973 simplification), and there is a separable complex
Banach space without the approximation property.
-/

namespace Funktor.Goose

open ZeroAtInfty

/-- **X1.** `c₀ = C₀(ℕ, ℂ)` has a closed separable subspace without the approximation property
(Enflo 1973, via Davie's construction). -/
theorem exists_c0_subspace_not_approximationProperty :
    ∃ X : Submodule ℂ C₀(ℕ, ℂ), IsClosed (X : Set C₀(ℕ, ℂ)) ∧
      TopologicalSpace.IsSeparable (X : Set C₀(ℕ, ℂ)) ∧ ¬ ApproximationProperty ℂ X := by
  obtain ⟨B, hB⟩ := vcol_bounded
  exact ApproximationProperty.exists_c0_subspace_not_of_trace (Γ := Γ) (P := Pcol)
    (fun γ p ↦ vcol p γ) Wt ⟨B, fun γ p ↦ hB γ p⟩ rows_decay cols_decay summable_W
    (fun a b ↦ hZ_davie a b) (by rw [hT_davie]; exact one_ne_zero)

/-- **Enflo's theorem.** There is a separable complex Banach space without the approximation
property. -/
theorem exists_separable_banach_not_approximationProperty :
    ∃ (X : Type) (_ : NormedAddCommGroup X) (_ : NormedSpace ℂ X),
      CompleteSpace X ∧ TopologicalSpace.SeparableSpace X ∧ ¬ ApproximationProperty ℂ X := by
  obtain ⟨X, hc, hs, hn⟩ := exists_c0_subspace_not_approximationProperty
  exact ⟨X, inferInstance, inferInstance, hc.completeSpace_coe, hs.separableSpace, hn⟩

end Funktor.Goose
