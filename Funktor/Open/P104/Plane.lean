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
import Funktor.Open.P104.Integrable

/-!
# Scottish Book Problem 104 (Schauder), literal reading: from `EuclideanSpace ℝ (Fin 2)` to `ℝ × ℝ`

The formal statement integrates over the unit ball of `EuclideanSpace ℝ (Fin 2)`; the analysis of
the counterexample is done in the plane `ℝ × ℝ` (product measure, Fubini). This file provides the
dictionary:

* `Φ`: the measurable equivalence `w ↦ (w 0, w 1)`, which preserves volume;
* `preimage_D`: the unit disc `D = {x² + y² < 1}` of the plane corresponds to `Disc`;
* `lintegral_disc`, `integral_disc`, `integrableOn_disc_iff`: transfer of integrals;
* `continuous_Φ`, `continuous_Φ_symm`: both directions are continuous;
* `hasDerivAt_line_x`, `hasDerivAt_line_y`: for `u` differentiable at `w`, the sections
  `t ↦ u (t, y)` and `t ↦ u (x, t)` have derivatives `fderiv u w e₀` and `fderiv u w e₁`.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set ScottishBook104

/-- The plane as a Euclidean space. -/
local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-- The measurable equivalence `w ↦ (w 0, w 1)`. -/
noncomputable def Φ : E2 ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

@[simp] lemma Φ_apply (w : E2) : Φ w = (w 0, w 1) := rfl

lemma Φ_symm_apply_zero (z : ℝ × ℝ) : (Φ.symm z) 0 = z.1 := by
  have h : Φ (Φ.symm z) = z := Φ.apply_symm_apply z
  rw [Φ_apply] at h
  exact congrArg Prod.fst h

lemma Φ_symm_apply_one (z : ℝ × ℝ) : (Φ.symm z) 1 = z.2 := by
  have h : Φ (Φ.symm z) = z := Φ.apply_symm_apply z
  rw [Φ_apply] at h
  exact congrArg Prod.snd h

lemma measurePreserving_Φ : MeasurePreserving Φ volume volume :=
  (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (volume_preserving_finTwoArrow ℝ)

/-- The open unit disc of the plane `ℝ × ℝ`. -/
def D : Set (ℝ × ℝ) := {z | s z.1 z.2 < 1}

lemma norm_sq_eq (w : E2) : ‖w‖ ^ 2 = s (w 0) (w 1) := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [s]

lemma preimage_D : Φ ⁻¹' D = Disc := by
  ext w
  simp only [mem_preimage, Φ_apply, D, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right]
  rw [← norm_sq_eq]
  constructor
  · intro h
    nlinarith [norm_nonneg w]
  · intro h
    nlinarith [norm_nonneg w]

lemma mem_circle_iff (w : E2) : w ∈ ScottishBook104.Circle ↔ s (w 0) (w 1) = 1 := by
  simp only [Metric.mem_sphere, dist_zero_right]
  rw [← norm_sq_eq]
  constructor
  · intro h; rw [h]; norm_num
  · intro h
    nlinarith [norm_nonneg w]

lemma measurableSet_D : MeasurableSet D := by
  unfold D s
  exact measurableSet_lt (by fun_prop) (by fun_prop)

lemma D_subset_square : D ⊆ Icc (-1) 1 ×ˢ Icc (-1) 1 := by
  intro z hz
  simp only [D, s, Set.mem_ofPred_eq] at hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> nlinarith [sq_nonneg z.1, sq_nonneg z.2]

/-- Transfer of extended integrals over the disc. -/
lemma lintegral_disc (G : ℝ × ℝ → ENNReal) : ∫⁻ w in Disc, G (Φ w) = ∫⁻ z in D, G z := by
  rw [← preimage_D]
  exact measurePreserving_Φ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding G D

/-- Transfer of integrals over the disc. -/
lemma integral_disc (G : ℝ × ℝ → ℝ) : ∫ w in Disc, G (Φ w) = ∫ z in D, G z := by
  rw [← preimage_D]
  exact measurePreserving_Φ.setIntegral_preimage_emb Φ.measurableEmbedding G D

/-- Transfer of integrability over the disc. -/
lemma integrableOn_disc_iff (G : ℝ × ℝ → ℝ) :
    IntegrableOn (fun w ↦ G (Φ w)) Disc ↔ IntegrableOn G D := by
  rw [← preimage_D]
  exact measurePreserving_Φ.integrableOn_comp_preimage Φ.measurableEmbedding

/-- `A⁷` is integrable on the unit disc of the plane. -/
lemma integrableOn_A_pow_seven_D : IntegrableOn (fun z : ℝ × ℝ ↦ A z.1 z.2 ^ 7) D :=
  integrableOn_A_pow_seven.mono_set D_subset_square

lemma Φ_symm_eq (z : ℝ × ℝ) : Φ.symm z = z.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
    z.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  apply Φ.injective
  rw [Φ.apply_symm_apply]
  ext <;> simp

lemma continuous_Φ_symm : Continuous (fun z : ℝ × ℝ ↦ Φ.symm z) := by
  have e : (fun z : ℝ × ℝ ↦ Φ.symm z) = fun z ↦ z.1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z.2 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := funext Φ_symm_eq
  rw [e]; fun_prop

lemma continuous_Φ : Continuous (fun w : E2 ↦ Φ w) := by
  have e : (fun w : E2 ↦ Φ w) = fun w ↦ (w 0, w 1) := rfl
  rw [e]; fun_prop

/-- The horizontal line through `(x, y)` in `E2`. -/
lemma Φ_symm_line_x (x y t : ℝ) :
    Φ.symm (t, y) = Φ.symm (x, y) + (t - x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  apply Φ.injective
  rw [Φ.apply_symm_apply]
  ext
  · simp [Φ_symm_apply_zero]
  · simp [Φ_symm_apply_one]

/-- The vertical line through `(x, y)` in `E2`. -/
lemma Φ_symm_line_y (x y t : ℝ) :
    Φ.symm (x, t) = Φ.symm (x, y) + (t - y) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  apply Φ.injective
  rw [Φ.apply_symm_apply]
  ext
  · simp [Φ_symm_apply_zero]
  · simp [Φ_symm_apply_one]

/-- The section `t ↦ u (t, y)` of a differentiable function has derivative `fderiv u w e₀`. -/
lemma hasDerivAt_line_x {u : E2 → ℝ} {x y : ℝ} (hu : DifferentiableAt ℝ u (Φ.symm (x, y))) :
    HasDerivAt (fun t ↦ u (Φ.symm (t, y)))
      (fderiv ℝ u (Φ.symm (x, y)) (EuclideanSpace.single 0 1)) x := by
  have hγ : HasDerivAt (fun t : ℝ ↦ Φ.symm (t, y)) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
    have e : (fun t : ℝ ↦ Φ.symm (t, y)) = fun t ↦
        Φ.symm (x, y) + (t - x) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
      funext fun t ↦ Φ_symm_line_x x y t
    rw [e]
    have h := (((hasDerivAt_id' x).sub_const x).smul_const
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add (Φ.symm (x, y))
    simpa using h
  exact hu.hasFDerivAt.comp_hasDerivAt x hγ

/-- The section `t ↦ u (x, t)` of a differentiable function has derivative `fderiv u w e₁`. -/
lemma hasDerivAt_line_y {u : E2 → ℝ} {x y : ℝ} (hu : DifferentiableAt ℝ u (Φ.symm (x, y))) :
    HasDerivAt (fun t ↦ u (Φ.symm (x, t)))
      (fderiv ℝ u (Φ.symm (x, y)) (EuclideanSpace.single 1 1)) y := by
  have hγ : HasDerivAt (fun t : ℝ ↦ Φ.symm (x, t)) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
    have e : (fun t : ℝ ↦ Φ.symm (x, t)) = fun t ↦
        Φ.symm (x, y) + (t - y) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
      funext fun t ↦ Φ_symm_line_y x y t
    rw [e]
    have h := (((hasDerivAt_id' y).sub_const y).smul_const
      (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add (Φ.symm (x, y))
    simpa using h
  exact hu.hasFDerivAt.comp_hasDerivAt y hγ

end Funktor.Open.P104
