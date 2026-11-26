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

public import FormalConjecturesForMathlib.Topology.FixedPoint.Brouwer
public import Mathlib.Analysis.InnerProductSpace.EuclideanDist

/-!
# Brouwer's fixed point theorem for compact convex sets

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PRs 6 and 8): steps B10, B11, T3 of
the Brouwer chain, unconditional (on top of `exists_fixedPoint_closedBall`).

* `exists_fixedPoint_of_isCompact_of_convex`: a continuous self-map of a nonempty compact convex set
  in a finite-dimensional real inner product space has a fixed point (retract a large ball onto the
  set with the nearest-point map and rescale).
* `exists_fixedPoint_of_isCompact_of_convex'`: the same in a finite-dimensional real normed space
  (transport by `toEuclidean`).
* `not_exists_retraction_closedBall_sphere`: no continuous retraction of the closed unit ball onto
  the unit sphere.
-/

@[expose] public section

namespace Brouwer

open Metric Set

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ F] in
/-- A nonempty complete convex set is a continuous retract of the whole space. -/
theorem exists_continuous_retraction_of_convex {K : Set F} (hne : K.Nonempty) (hc : IsComplete K)
    (hK : Convex ℝ K) : ∃ P : F → F, Continuous P ∧ (∀ x, P x ∈ K) ∧ ∀ x ∈ K, P x = x := by
  obtain ⟨P, hPL, hP⟩ := exists_lipschitzWith_nearestPoint hne hc hK
  refine ⟨P, hPL.continuous, fun x ↦ (hP x).1, fun x hx ↦ ?_⟩
  have hle : (⨅ w : K, ‖x - w‖) ≤ 0 := by
    have := ciInf_le (f := fun w : K ↦ ‖x - (w : F)‖) ⟨0, fun _ ⟨w, hw⟩ ↦ hw ▸ norm_nonneg _⟩ ⟨x, hx⟩
    simpa using this
  have h0 : ‖x - P x‖ = 0 := le_antisymm ((hP x).2 ▸ hle) (norm_nonneg _)
  exact (sub_eq_zero.1 (norm_eq_zero.1 h0)).symm

/-- **Brouwer's fixed point theorem** for a nonempty compact convex subset of a finite-dimensional
real inner product space. -/
theorem exists_fixedPoint_of_isCompact_of_convex {K : Set F} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) {f : F → F} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, Function.IsFixedPt f x := by
  obtain ⟨R, hR, hKR⟩ : ∃ R > 0, K ⊆ closedBall 0 R := by
    obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
    exact ⟨max R 1, by positivity, hR.trans (closedBall_subset_closedBall (le_max_left _ _))⟩
  obtain ⟨P, hPc, hPK, hPfix⟩ := exists_continuous_retraction_of_convex hne hK.isComplete hconv
  set g : F → F := fun y ↦ R⁻¹ • f (P (R • y))
  have hgmaps : MapsTo g (closedBall 0 1) (closedBall 0 1) := by
    intro y _
    have h1 : f (P (R • y)) ∈ closedBall (0 : F) R := hKR (hmaps (hPK _))
    rw [mem_closedBall_zero_iff] at h1 ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    exact (inv_mul_le_one₀ hR).2 h1
  have hgcont : ContinuousOn g (closedBall 0 1) := by
    have h1 : Continuous fun y : F ↦ P (R • y) := hPc.comp (continuous_const_smul R)
    have h2 : ContinuousOn (fun y ↦ f (P (R • y))) univ :=
      hf.comp h1.continuousOn fun y _ ↦ hPK _
    exact (h2.mono (subset_univ _)).const_smul R⁻¹
  obtain ⟨y, -, hy⟩ := exists_fixedPoint_closedBall hgcont hgmaps
  have hfy : f (P (R • y)) = R • y := by
    have := congrArg (R • ·) hy
    simp only [g, smul_smul, mul_inv_cancel₀ hR.ne', one_smul] at this
    exact this
  have hRy : R • y ∈ K := hfy ▸ hmaps (hPK _)
  exact ⟨R • y, hRy, by rwa [hPfix _ hRy] at hfy⟩

/-- **Brouwer's fixed point theorem** for a nonempty compact convex subset of a finite-dimensional
real normed space. -/
theorem exists_fixedPoint_of_isCompact_of_convex' {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] {K : Set V} (hne : K.Nonempty) (hK : IsCompact K)
    (hconv : Convex ℝ K) {f : V → V} (hf : ContinuousOn f K) (hmaps : MapsTo f K K) :
    ∃ x ∈ K, Function.IsFixedPt f x := by
  let e := toEuclidean (E := V)
  have he : Continuous e := e.continuous
  have hes : Continuous e.symm := e.symm.continuous
  have h1 : MapsTo e.symm (e '' K) K := by
    rintro _ ⟨x, hx, rfl⟩; simpa using hx
  have h2 : MapsTo (fun y ↦ e (f (e.symm y))) (e '' K) (e '' K) := by
    rintro _ ⟨x, hx, rfl⟩; exact ⟨f x, hmaps hx, by simp⟩
  have h3 : Convex ℝ (e '' K) :=
    hconv.linear_image (e.toLinearEquiv : V →ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)))
  obtain ⟨y, ⟨x, hx, rfl⟩, hfy⟩ := exists_fixedPoint_of_isCompact_of_convex (hne.image e)
    (hK.image he) h3 (he.comp_continuousOn (hf.comp hes.continuousOn h1)) h2
  exact ⟨x, hx, e.injective (by simpa [Function.IsFixedPt] using hfy)⟩

/-- There is no continuous retraction of the closed unit ball onto the unit sphere. -/
theorem not_exists_retraction_closedBall_sphere :
    ¬ ∃ r : F → F, ContinuousOn r (closedBall 0 1) ∧ MapsTo r (closedBall 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : F) 1, r x = x := by
  rintro ⟨r, hrc, hrm, hrs⟩
  obtain ⟨x, hx, hfx⟩ := exists_fixedPoint_closedBall (f := fun x ↦ -r x) hrc.neg
    (fun x hx ↦ sphere_subset_closedBall (by simpa using hrm hx))
  replace hfx : -r x = x := hfx
  have hxs : x ∈ sphere (0 : F) 1 := by
    have := hrm hx
    rw [mem_sphere_zero_iff_norm] at this ⊢
    rw [← hfx, norm_neg, this]
  have h0 : x = -x := by
    conv_lhs => rw [← hfx]
    rw [hrs x hxs]
  have : x = 0 := by
    have : (2 : ℝ) • x = 0 := by rw [two_smul]; nth_rewrite 1 [h0]; simp
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  rw [mem_sphere_zero_iff_norm, this, norm_zero] at hxs
  exact zero_ne_one hxs

end Brouwer
