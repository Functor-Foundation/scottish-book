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
import FormalConjectures.ScottishBook.«155»

/-!
# Scottish Book Problem 155: the case of a continuous inverse

Proof of `ScottishBook155.scottish_book_155.variants.continuous_inverse`, the remark in the
original entry: a bijective local isometry between normed spaces whose inverse is continuous is
an isometry.

A local isometry `f` on a normed space is `1`-Lipschitz: along the segment from `x` to `y`, the
set of parameters `t` with `dist (f x) (f (x + t (y - x))) ≤ t ‖y - x‖` is closed and, by the local
isometry property, extends to the right of each of its points, so it is all of `[0, 1]`
(continuous induction). If the inverse is continuous it is again a local isometry, hence also
`1`-Lipschitz.
-/

open ScottishBook155

namespace Funktor.ScottishBook155

open Metric Set Filter Topology

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma continuous_of_isLocallyIsometric {Z W : Type*} [MetricSpace Z] [MetricSpace W] {f : Z → W}
    (hf : IsLocallyIsometric f) : Continuous f := by
  rw [Metric.continuous_iff]
  intro x₀ ε hε
  obtain ⟨r, hr, hiso⟩ := hf x₀
  refine ⟨min r ε, lt_min hr hε, fun x hx ↦ ?_⟩
  have hx' : x ∈ ball x₀ r := lt_of_lt_of_le hx (min_le_left _ _)
  rw [hiso x hx' x₀ (mem_ball_self hr)]
  exact lt_of_lt_of_le hx (min_le_right _ _)

/-- A local isometry on a normed space is `1`-Lipschitz. -/
lemma dist_le_of_isLocallyIsometric {W : Type*} [MetricSpace W] {f : X → W}
    (hf : IsLocallyIsometric f) (x y : X) : dist (f x) (f y) ≤ dist x y := by
  set v := y - x
  set φ : ℝ → W := fun t ↦ f (x + t • v)
  have hφ : Continuous φ :=
    (continuous_of_isLocallyIsometric hf).comp (continuous_const.add (continuous_id.smul
      continuous_const))
  set S := {t : ℝ | dist (f x) (φ t) ≤ t * ‖v‖}
  have hS : Icc (0 : ℝ) 1 ⊆ S := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ ?_ ?_
    · exact (isClosed_le (continuous_const.dist hφ) (continuous_id.mul continuous_const)).inter
        isClosed_Icc
    · simp [S, φ]
    · rintro t ⟨ht, -⟩
      obtain ⟨r, hr, hiso⟩ := hf (x + t • v)
      have hδ : 0 < r / (‖v‖ + 1) := by positivity
      filter_upwards [Ioo_mem_nhdsGT (show t < t + r / (‖v‖ + 1) by linarith)] with s hs
      have hdist : dist (x + s • v) (x + t • v) = (s - t) * ‖v‖ := by
        rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs,
          abs_of_pos (by linarith [hs.1])]
      have hmem : x + s • v ∈ ball (x + t • v) r := by
        rw [mem_ball, hdist]
        have h1 : (s - t) * ‖v‖ ≤ (s - t) * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith [hs.1])
        have h2 : (s - t) * (‖v‖ + 1) < r / (‖v‖ + 1) * (‖v‖ + 1) :=
          mul_lt_mul_of_pos_right (by linarith [hs.2]) (by positivity)
        rw [div_mul_cancel₀ _ (by positivity)] at h2
        linarith
      have hstep : dist (φ t) (φ s) = (s - t) * ‖v‖ := by
        simp only [φ]
        rw [hiso _ (mem_ball_self hr) _ hmem, dist_comm, hdist]
      show dist (f x) (φ s) ≤ s * ‖v‖
      calc dist (f x) (φ s) ≤ dist (f x) (φ t) + dist (φ t) (φ s) := dist_triangle _ _ _
        _ ≤ t * ‖v‖ + (s - t) * ‖v‖ := by rw [hstep]; gcongr; exact ht
        _ = s * ‖v‖ := by ring
  have h1 := hS ⟨zero_le_one, le_rfl⟩
  simp only [S, φ, one_smul, one_mul, mem_ofPred_eq] at h1
  rwa [show x + v = y by simp [v], show ‖v‖ = dist x y by rw [dist_comm, dist_eq_norm]] at h1

/-- The inverse of a local isometry is a local isometry when it is continuous. -/
lemma isLocallyIsometric_symm {Z W : Type*} [MetricSpace Z] [MetricSpace W] (U : Z ≃ W)
    (hcont : Continuous U.symm) (hloc : IsLocallyIsometric U) : IsLocallyIsometric U.symm := by
  intro y₀
  obtain ⟨r, hr, hiso⟩ := hloc (U.symm y₀)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.1 hcont y₀ r hr
  refine ⟨δ, hδ, fun y hy y' hy' ↦ ?_⟩
  have h := hiso (U.symm y) (hball y hy) (U.symm y') (hball y' hy')
  simpa using h.symm

/-- Scottish Book Problem 155, the remark in the entry: with a continuous inverse, a bijective
local isometry is an isometry. -/
@[nolint unusedArguments] -- the type is fixed by the statement of the problem
theorem scottish_book_155_continuous_inverse
    (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (U : X ≃ Y) (hcont : Continuous U.symm) (hloc : IsLocallyIsometric U) : Isometry U := by
  refine Isometry.of_dist_eq fun x y ↦ le_antisymm (dist_le_of_isLocallyIsometric hloc x y) ?_
  have h := dist_le_of_isLocallyIsometric (isLocallyIsometric_symm U hcont hloc) (U x) (U y)
  simpa using h

end Funktor.ScottishBook155
