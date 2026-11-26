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
# Scottish Book Problem 150 (W. Nikliborc)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 150. No commentary in
  Mauldin's 1981 edition, and we found no later source.
-/

@[expose] public section

namespace ScottishBook150

open MeasureTheory

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The reflection in the plane `{x | ⟪x, v⟫ = c}` (for a unit vector `v`). -/
noncomputable def refl (v : E3) (c : ℝ) (x : E3) : E3 := x - (2 * (inner ℝ x v - c)) • v

/-- The potential `V(P) = ∫_S f(M) / |PM| dσ_M`, with `σ` the two-dimensional Hausdorff measure. -/
noncomputable def potential (S : Set E3) (f : E3 → ℝ) (P : E3) : ℝ :=
  ∫ M in S, f M / dist P M ∂μH[2]

/--
Let `S` be a closed surface, `f` continuous on `S`, `V(P) = ∫_S f(M)/|PM| dσ_M`, and suppose that
`V(P₁) = V(P₂)` for any two points `P₁`, `P₂` outside a sufficiently large sphere and symmetric with
respect to a plane `π`. Prove that (1) `π` is a plane of symmetry of `S`, and (2) `f(M₁) = f(M₂)` at
symmetric points `M₁`, `M₂` of `S`.

Negative, by our argument: for a smooth closed surface `S` that is not symmetric and a point `O`
inside it, let `f` be the density of the harmonic measure of `O` on `S`; then `V(P) = 1/|PO|` for
every `P` outside `S`, which is symmetric with respect to every plane through `O`. A closed surface is
read as a compact set homeomorphic to the 2-sphere of finite area, and `σ` as `μH[2]` (its
normalization does not matter). The density is assumed positive (the counterexample's density is): with
`f ≡ 0`, or with a surface of infinite area, the potential would vanish identically and the negation
would be trivial.
-/
@[category research solved, question, AMS 31]
theorem scottish_book_150 :
    ¬ ∀ (S : Set E3) (f : E3 → ℝ) (v : E3) (c : ℝ),
      IsCompact S → Nonempty (S ≃ₜ Metric.sphere (0 : E3) 1) → μH[2] S < ⊤ → ContinuousOn f S →
      (∀ M ∈ S, 0 < f M) → ‖v‖ = 1 →
      (∃ ρ : ℝ, ∀ P : E3, ρ < ‖P‖ → potential S f (refl v c P) = potential S f P) →
      refl v c '' S = S ∧ ∀ M ∈ S, f (refl v c M) = f M := by
  sorry

end ScottishBook150
