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

public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# The nearest-point map onto a convex set is non-expansive

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 2). Intended location:
`Mathlib/Analysis/InnerProductSpace/Projection/Minimal.lean`, after
`norm_eq_iInf_iff_real_inner_le_zero`.

In a real inner product space, if `p` is a nearest point of a convex set `K` to `x` and `q` is a
nearest point of `K` to `y`, then `‖p - q‖ ≤ ‖x - y‖`. In particular nearest points are unique
(`eq_of_norm_eq_iInf`), and the nearest-point map onto a nonempty complete convex set is
`1`-Lipschitz.
-/

@[expose] public section

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

open RealInnerProductSpace

/-- Nearest points on a convex set depend `1`-Lipschitz on the base point. -/
theorem norm_sub_le_norm_sub_of_norm_eq_iInf {K : Set F} (hK : Convex ℝ K) {x y p q : F}
    (hp : p ∈ K) (hq : q ∈ K) (hxp : ‖x - p‖ = ⨅ w : K, ‖x - w‖)
    (hyq : ‖y - q‖ = ⨅ w : K, ‖y - w‖) : ‖p - q‖ ≤ ‖x - y‖ := by
  have h1 : ⟪x - p, q - p⟫ ≤ 0 := (norm_eq_iInf_iff_real_inner_le_zero hK hp).1 hxp q hq
  have h2 : ⟪y - q, p - q⟫ ≤ 0 := (norm_eq_iInf_iff_real_inner_le_zero hK hq).1 hyq p hp
  have e : ⟪x - y, p - q⟫ - ‖p - q‖ ^ 2 = -(⟪x - p, q - p⟫ + ⟪y - q, p - q⟫) := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, real_inner_comm]
    ring
  have h3 : ‖p - q‖ ^ 2 ≤ ‖x - y‖ * ‖p - q‖ :=
    (by linarith : ‖p - q‖ ^ 2 ≤ ⟪x - y, p - q⟫).trans (real_inner_le_norm _ _)
  nlinarith [norm_nonneg (p - q), norm_nonneg (x - y)]

/-- Nearest points on a convex set are unique. -/
theorem eq_of_norm_eq_iInf {K : Set F} (hK : Convex ℝ K) {x p q : F} (hp : p ∈ K) (hq : q ∈ K)
    (hxp : ‖x - p‖ = ⨅ w : K, ‖x - w‖) (hxq : ‖x - q‖ = ⨅ w : K, ‖x - w‖) : p = q := by
  have := norm_sub_le_norm_sub_of_norm_eq_iInf hK hp hq hxp hxq
  rw [sub_self, norm_zero] at this
  exact sub_eq_zero.1 (norm_le_zero_iff.1 this)

/-- The nearest-point map onto a nonempty complete convex set is `1`-Lipschitz. -/
theorem exists_lipschitzWith_nearestPoint {K : Set F} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) :
    ∃ P : F → F, LipschitzWith 1 P ∧ (∀ x, P x ∈ K ∧ ‖x - P x‖ = ⨅ w : K, ‖x - w‖) := by
  choose P hP hPmin using exists_norm_eq_iInf_of_complete_convex hne hc hK
  refine ⟨P, LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun x ↦ ⟨hP x, hPmin x⟩⟩
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
  exact norm_sub_le_norm_sub_of_norm_eq_iInf hK (hP x) (hP y) (hPmin x) (hPmin y)
