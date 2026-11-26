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

public import FormalConjecturesForMathlib.Analysis.Normed.Lp.RightShift
public import FormalConjecturesForMathlib.Topology.FixedPoint.Brouwer
public import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Kakutani's fixed-point-free map of the unit ball of `ℓᵖ`

Brouwer's theorem fails in infinite dimension:

* `Brouwer.exists_retraction_of_fixedPointFree`: in any real inner product space, a continuous
  self-map of the closed unit ball without fixed points gives a continuous retraction of the
  ball onto the unit sphere (follow the ray from `q x` through `x`);
* `lp.kakutaniMap`: Kakutani's map `x ↦ (1 - ‖x‖) e + S x` (`S` the right shift, `‖e‖ = 1`);
* `lp.exists_fixedPointFree_closedBall`: for `1 ≤ p < ∞` and `E ≠ 0` the closed unit ball of
  `ℓᵖ(ℕ, E)` has a continuous self-map without fixed points (Kakutani, 1943);
* `lp.exists_retraction_closedBall_sphere`: the closed unit ball of `ℓ²(ℕ, E)` retracts
  continuously onto its unit sphere.
-/

@[expose] public section

open Metric Set
open scoped ENNReal lp

namespace Brouwer

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The discriminant of the ray equation is nonnegative at points of the closed unit ball. -/
theorem rayDisc_nonneg {x : F} (hx : ‖x‖ ≤ 1) (v : F) : 0 ≤ rayDisc x v := by
  have : 0 ≤ 1 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
  rw [rayDisc]
  positivity

/-- The exit point of the ray from `y` in direction `v y` depends continuously on `y` on a set
where `v` is continuous and nonzero and the discriminant is nonnegative. -/
theorem continuousOn_rayExit {v : F → F} {s : Set F} (hv : ContinuousOn v s)
    (hv0 : ∀ x ∈ s, v x ≠ 0) : ContinuousOn (fun y ↦ rayExit y (v y)) s := by
  have hD : ContinuousOn (fun y ↦ rayDisc y (v y)) s :=
    ((continuousOn_id.inner hv).pow 2).add (((continuous_norm.comp_continuousOn hv).pow 2).mul
      (continuousOn_const.sub (continuous_norm.continuousOn.pow 2)))
  exact continuousOn_id.add ((((continuousOn_id.inner hv).neg.add hD.sqrt).div
    ((continuous_norm.comp_continuousOn hv).pow 2)
      fun x hx ↦ pow_ne_zero 2 (norm_ne_zero_iff.2 (hv0 x hx))).smul hv)

/-- A continuous self-map of the closed unit ball of a real inner product space without fixed
points gives a continuous retraction of the ball onto the unit sphere: send `x` to the point
where the ray from `q x` through `x` leaves the ball (`rayExit x (x - q x)`). -/
theorem exists_retraction_of_fixedPointFree {q : F → F} (hq : ContinuousOn q (closedBall 0 1))
    (hmaps : MapsTo q (closedBall 0 1) (closedBall 0 1))
    (hfree : ∀ x ∈ closedBall (0 : F) 1, q x ≠ x) :
    ∃ r : F → F, ContinuousOn r (closedBall 0 1) ∧ MapsTo r (closedBall 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : F) 1, r x = x := by
  have hv0 : ∀ x ∈ closedBall (0 : F) 1, x - q x ≠ 0 := fun x hx h ↦
    hfree x hx (sub_eq_zero.1 h).symm
  refine ⟨fun x ↦ rayExit x (x - q x), continuousOn_rayExit (continuousOn_id.sub hq) hv0,
    fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact mem_sphere_zero_iff_norm.2
      (norm_rayExit (hv0 x hx) (rayDisc_nonneg (mem_closedBall_zero_iff.1 hx) _))
  · have hx1 : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
    have hxB := sphere_subset_closedBall hx
    exact rayExit_eq_self hx1 (real_inner_sub_pos_of_norm_eq_one hx1
      (mem_closedBall_zero_iff.1 (hmaps hxB)) (hfree x hxB).symm).le

end Brouwer

namespace lp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- Kakutani's map `x ↦ (1 - ‖x‖) • e + S x` on `ℓᵖ(ℕ, E)`, where `S` is the right shift and
`e` sits in the first coordinate. -/
noncomputable def kakutaniMap (e : E) (x : lp (fun _ : ℕ ↦ E) p) : lp (fun _ : ℕ ↦ E) p :=
  (1 - ‖x‖) • lp.single p 0 e + rightShift ℝ E p x

theorem continuous_kakutaniMap (e : E) : Continuous (kakutaniMap (p := p) e) :=
  ((continuous_const.sub continuous_norm).smul continuous_const).add
    (rightShift ℝ E p).continuous

theorem kakutaniMap_apply_zero (e : E) (x : lp (fun _ : ℕ ↦ E) p) :
    kakutaniMap e x 0 = (1 - ‖x‖) • e := by
  show (1 - ‖x‖) • (lp.single p 0 e : lp (fun _ : ℕ ↦ E) p) 0 + rightShift ℝ E p x 0 = _
  simp

theorem kakutaniMap_apply_succ (e : E) (x : lp (fun _ : ℕ ↦ E) p) (n : ℕ) :
    kakutaniMap e x (n + 1) = x n := by
  show (1 - ‖x‖) • (lp.single p 0 e : lp (fun _ : ℕ ↦ E) p) (n + 1) + rightShift ℝ E p x (n + 1) = _
  simp [lp.single_apply]

theorem norm_kakutaniMap_le {e : E} (he : ‖e‖ = 1) {x : lp (fun _ : ℕ ↦ E) p} (hx : ‖x‖ ≤ 1) :
    ‖kakutaniMap e x‖ ≤ 1 := by
  have hp : 0 < p := zero_lt_one.trans_le (Fact.out : 1 ≤ p)
  have h1 : ‖(1 - ‖x‖) • (lp.single p 0 e : lp (fun _ : ℕ ↦ E) p)‖ = 1 - ‖x‖ := by
    rw [lp.norm_const_smul hp.ne', lp.norm_single hp, he, Real.norm_eq_abs,
      abs_of_nonneg (by linarith), mul_one]
  have h2 : ‖rightShift ℝ E p x‖ = ‖x‖ := LinearIsometry.norm_map _ _
  have h3 :=
    norm_add_le ((1 - ‖x‖) • (lp.single p 0 e : lp (fun _ : ℕ ↦ E) p)) (rightShift ℝ E p x)
  rw [h1, h2] at h3
  unfold kakutaniMap
  linarith

/-- For `p < ∞`, Kakutani's map has no fixed points. -/
theorem kakutaniMap_ne (hp : p ≠ ∞) {e : E} (he : e ≠ 0) (x : lp (fun _ : ℕ ↦ E) p) :
    kakutaniMap e x ≠ x := by
  intro hx
  have hc : ∀ n, x n = x 0 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [← ih, ← kakutaniMap_apply_succ e x n, hx]
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  have hx0 : x = 0 := eq_zero_of_forall_apply_eq hp0 hp hc
  have h := kakutaniMap_apply_zero e x
  rw [hx, hx0] at h
  simp [eq_comm, he] at h

/-- **Kakutani**: for `1 ≤ p < ∞` and `E ≠ 0`, the closed unit ball of `ℓᵖ(ℕ, E)` has a
continuous self-map without fixed points, so Brouwer's theorem fails in infinite dimension. -/
theorem exists_fixedPointFree_closedBall [Nontrivial E] (hp : p ≠ ∞) :
    ∃ q : lp (fun _ : ℕ ↦ E) p → lp (fun _ : ℕ ↦ E) p, Continuous q ∧
      MapsTo q (closedBall 0 1) (closedBall 0 1) ∧ ∀ x, q x ≠ x := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  have he : ‖‖u‖⁻¹ • u‖ = 1 := norm_smul_inv_norm hu
  refine ⟨kakutaniMap (‖u‖⁻¹ • u), continuous_kakutaniMap _, fun x hx ↦ ?_,
    kakutaniMap_ne hp (norm_ne_zero_iff.1 (he.symm ▸ one_ne_zero))⟩
  rw [mem_closedBall_zero_iff] at hx ⊢
  exact norm_kakutaniMap_le he hx

/-- The closed unit ball of `ℓ²(ℕ, E)` retracts continuously onto its unit sphere. -/
theorem exists_retraction_closedBall_sphere {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    ∃ r : ℓ²(ℕ, E) → ℓ²(ℕ, E), ContinuousOn r (closedBall 0 1) ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧ ∀ x ∈ sphere (0 : ℓ²(ℕ, E)) 1, r x = x := by
  obtain ⟨q, hq, hmaps, hfree⟩ := exists_fixedPointFree_closedBall (E := E) (p := 2) (by simp)
  exact Brouwer.exists_retraction_of_fixedPointFree hq.continuousOn hmaps fun x _ ↦ hfree x

end lp
