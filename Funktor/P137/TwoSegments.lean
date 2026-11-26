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
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Basic

/-!
# Two disjoint segments in a planar convex set (Scottish Book 137, square case)

Our own form of Lemma 7.1 of J. L. Kelley, *Hyperspaces of a continuum*, Trans. Amer. Math. Soc.
52 (1942), 22–36: in a convex set `S ⊆ ℝ × ℝ` with nonempty interior, two distinct points `a` and
`d` lie on two disjoint segments inside `S`, each meeting the boundary of `S` at most in its
endpoint `a`, resp. `d`, and the images of the two segments under any `f` overlap in the sense
`f x₂ ≤ f x₁` for some `x₁` on the first and `x₂` on the second segment. Kelley chooses two
disjoint arcs through prescribed level sets; we use explicit segments instead.

Construction: an interior point `z` with `a - z`, `d - z` linearly independent
(`exists_mem_interior_detSub_ne_zero`), `w = z - δ ((a - z) + (d - z))` for small `δ > 0`; the pairs
`[a, z]`, `[w, d]` and `[a, w]`, `[z, d]` are both disjoint (coordinates in the basis
`(a - z, d - z)`), and we take the first pair if `f w ≤ f z`, the second otherwise.

* `Funktor.P137.exists_disjoint_segments`.
-/

open Set

namespace Funktor.P137

/-- `detSub a d z = det (a - z, d - z)`. -/
def detSub (a d z : ℝ × ℝ) : ℝ := (a.1 - z.1) * (d.2 - z.2) - (a.2 - z.2) * (d.1 - z.1)

/-- Coordinates in a basis: if `det (u, v) ≠ 0` and `α u + β v = 0`, then `α = β = 0`. -/
lemma eq_zero_of_det_ne_zero {u v : ℝ × ℝ} (hD : u.1 * v.2 - u.2 * v.1 ≠ 0) {α β : ℝ}
    (h1 : α * u.1 + β * v.1 = 0) (h2 : α * u.2 + β * v.2 = 0) : α = 0 ∧ β = 0 := by
  constructor
  · have : α * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination v.2 * h1 - v.1 * h2
    exact (mul_eq_zero.1 this).resolve_right hD
  · have : β * (u.1 * v.2 - u.2 * v.1) = 0 := by linear_combination u.1 * h2 - u.2 * h1
    exact (mul_eq_zero.1 this).resolve_right hD

/-- In a convex set, the segment from a point `a` to an interior point lies in the interior
except possibly for `a`. -/
lemma segment_diff_left_subset_interior {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {a z : ℝ × ℝ}
    (ha : a ∈ S) (hz : z ∈ interior S) : segment ℝ a z \ {a} ⊆ interior S := by
  rintro x ⟨hx, hxa⟩
  rw [← insert_endpoints_openSegment] at hx
  rcases hx with rfl | rfl | hx
  · exact absurd rfl hxa
  · exact hz
  · exact hS.openSegment_self_interior_subset_interior ha hz hx

/-- In a convex set, the segment from an interior point to a point `d` lies in the interior
except possibly for `d`. -/
lemma segment_diff_right_subset_interior {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {z d : ℝ × ℝ}
    (hz : z ∈ interior S) (hd : d ∈ S) : segment ℝ z d \ {d} ⊆ interior S := by
  rw [segment_symm]
  exact segment_diff_left_subset_interior hS hd hz

/-- An interior point `z` with `a - z`, `d - z` linearly independent. -/
lemma exists_mem_interior_detSub_ne_zero {S : Set (ℝ × ℝ)} {c : ℝ × ℝ} (hc : c ∈ interior S)
    {a d : ℝ × ℝ} (had : a ≠ d) : ∃ z ∈ interior S, detSub a d z ≠ 0 := by
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  have h1 : c + (η / 2, 0) ∈ interior S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hη]; linarith)
  have h2 : c + (0, η / 2) ∈ interior S := hball (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Prod.norm_def]
    simp [abs_of_pos hη]; linarith)
  by_contra! H
  have e0 := H c hc
  have e1 := H _ h1
  have e2 := H _ h2
  simp only [detSub, Prod.fst_add, Prod.snd_add, add_zero] at e0 e1 e2
  have hη2 : η / 2 ≠ 0 := by positivity
  have k2 : (η / 2) * (a.2 - d.2) = 0 := by linear_combination e1 - e0
  have k1 : (η / 2) * (d.1 - a.1) = 0 := by linear_combination e2 - e0
  have := (mul_eq_zero.1 k2).resolve_left hη2
  have := (mul_eq_zero.1 k1).resolve_left hη2
  exact had (Prod.ext (by linarith) (by linarith))

/-- An interior point stays interior after a small shift in a given direction. -/
lemma exists_small_shift {S : Set (ℝ × ℝ)} {z : ℝ × ℝ} (hz : z ∈ interior S) (v : ℝ × ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ z - δ • v ∈ interior S := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_interior z hz
  refine ⟨r / (2 * (‖v‖ + 1)), by positivity, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  have h1 : ‖v‖ < ‖v‖ + 1 := by linarith
  calc r / (2 * (‖v‖ + 1)) * ‖v‖ ≤ r / (2 * (‖v‖ + 1)) * (‖v‖ + 1) := by gcongr
    _ = r / 2 := by field_simp
    _ < r := by linarith

/-- The segments `[a, z]` and `[z - δ (a - z) - δ (d - z), d]` are disjoint. -/
lemma disjoint_segment_segment_shift {a d z : ℝ × ℝ} (hD : detSub a d z ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (segment ℝ a z) (segment ℝ (z - δ • ((a - z) + (d - z))) d) := by
  rw [Set.disjoint_left]
  rintro x ⟨θ₁, θ₂, h₁, h₂, h12, rfl⟩ ⟨μ₁, μ₂, k₁, k₂, k12, hx⟩
  have e1 := congrArg Prod.fst hx
  have e2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, smul_eq_mul] at e1 e2
  obtain ⟨hα, hβ⟩ := eq_zero_of_det_ne_zero (u := a - z) (v := d - z) (α := θ₁ + μ₁ * δ)
    (β := μ₁ * δ - μ₂) (by simpa [detSub] using hD)
    (by simp only [Prod.fst_sub]; linear_combination (-1 : ℝ) * e1 - z.1 * h12 + z.1 * k12)
    (by simp only [Prod.snd_sub]; linear_combination (-1 : ℝ) * e2 - z.2 * h12 + z.2 * k12)
  have hμδ : μ₁ * δ = 0 := by nlinarith [mul_nonneg k₁ hδ.le]
  have hμ : μ₁ = 0 := (mul_eq_zero.1 hμδ).resolve_right hδ.ne'
  linarith

/-- The segments `[a, z - δ (a - z) - δ (d - z)]` and `[z, d]` are disjoint. -/
lemma disjoint_segment_shift_segment {a d z : ℝ × ℝ} (hD : detSub a d z ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (segment ℝ a (z - δ • ((a - z) + (d - z)))) (segment ℝ z d) := by
  rw [Set.disjoint_left]
  rintro x ⟨θ₁, θ₂, h₁, h₂, h12, rfl⟩ ⟨μ₁, μ₂, k₁, k₂, k12, hx⟩
  have e1 := congrArg Prod.fst hx
  have e2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub, Prod.snd_sub,
    Prod.fst_add, smul_eq_mul] at e1 e2
  obtain ⟨hα, hβ⟩ := eq_zero_of_det_ne_zero (u := a - z) (v := d - z) (α := θ₁ - θ₂ * δ)
    (β := -(θ₂ * δ) - μ₂) (by simpa [detSub] using hD)
    (by simp only [Prod.fst_sub]; linear_combination (-1 : ℝ) * e1 - z.1 * h12 + z.1 * k12)
    (by simp only [Prod.snd_sub]; linear_combination (-1 : ℝ) * e2 - z.2 * h12 + z.2 * k12)
  have hθδ : θ₂ * δ = 0 := by nlinarith [mul_nonneg h₂ hδ.le]
  have hθ : θ₂ = 0 := (mul_eq_zero.1 hθδ).resolve_right hδ.ne'
  linarith

/-- **Two disjoint segments (own form of Kelley's Lemma 7.1).** In a convex set `S ⊆ ℝ × ℝ` with
nonempty interior, two distinct points `a`, `d` of `S` lie on two disjoint segments `P₁ ∋ a`,
`P₂ ∋ d` inside `S`, which meet the boundary of `S` at most in `a` and `d`, and which contain
points `x₁ ∈ P₁`, `x₂ ∈ P₂` with `f x₂ ≤ f x₁`. For continuous `f` with `f a = min` and `f d = max`
the images of `P₁` and `P₂` then cover `f '' S`. -/
theorem exists_disjoint_segments {S : Set (ℝ × ℝ)} (hS : Convex ℝ S) {c : ℝ × ℝ}
    (hc : c ∈ interior S) (f : ℝ × ℝ → ℝ) {a d : ℝ × ℝ} (ha : a ∈ S) (hd : d ∈ S) (had : a ≠ d) :
    ∃ P₁ P₂ : Set (ℝ × ℝ), IsCompact P₁ ∧ IsCompact P₂ ∧ IsConnected P₁ ∧ IsConnected P₂ ∧
      Disjoint P₁ P₂ ∧ P₁ ⊆ S ∧ P₂ ⊆ S ∧ a ∈ P₁ ∧ d ∈ P₂ ∧ P₁ \ {a} ⊆ interior S ∧
      P₂ \ {d} ⊆ interior S ∧ ∃ x₁ ∈ P₁, ∃ x₂ ∈ P₂, f x₂ ≤ f x₁ := by
  obtain ⟨z, hz, hD⟩ := exists_mem_interior_detSub_ne_zero hc had
  obtain ⟨δ, hδ, hw⟩ := exists_small_shift hz ((a - z) + (d - z))
  set w := z - δ • ((a - z) + (d - z)) with hw_def
  have hzS : z ∈ S := interior_subset hz
  have hwS : w ∈ S := interior_subset hw
  have seg (x y : ℝ × ℝ) : IsCompact (segment ℝ x y) ∧ IsConnected (segment ℝ x y) :=
    ⟨Path.range_segment x y ▸ isCompact_range (Path.segment x y).continuous,
      (convex_segment x y).isConnected ⟨x, left_mem_segment ℝ x y⟩⟩
  rcases le_or_gt (f w) (f z) with h | h
  · refine ⟨segment ℝ a z, segment ℝ w d, (seg _ _).1, (seg _ _).1, (seg _ _).2, (seg _ _).2,
      disjoint_segment_segment_shift hD hδ, hS.segment_subset ha hzS, hS.segment_subset hwS hd,
      left_mem_segment ℝ a z, right_mem_segment ℝ w d,
      segment_diff_left_subset_interior hS ha hz, segment_diff_right_subset_interior hS hw hd,
      z, right_mem_segment ℝ a z, w, left_mem_segment ℝ w d, h⟩
  · refine ⟨segment ℝ a w, segment ℝ z d, (seg _ _).1, (seg _ _).1, (seg _ _).2, (seg _ _).2,
      disjoint_segment_shift_segment hD hδ, hS.segment_subset ha hwS, hS.segment_subset hzS hd,
      left_mem_segment ℝ a w, right_mem_segment ℝ z d,
      segment_diff_left_subset_interior hS ha hw, segment_diff_right_subset_interior hS hz hd,
      w, right_mem_segment ℝ a w, z, left_mem_segment ℝ z d, h.le⟩

end Funktor.P137
