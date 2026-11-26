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
import Funktor.P149.Planar
import FormalConjecturesForMathlib.MeasureTheory.Measure.HausdorffAffine
import FormalConjectures.ScottishBook.«149»

/-!
# Scottish Book entry 149: the faces of the counterexample

The flat face of the box and the slanted faces of the pyramid as affine images of the parameter
plane `U`, their area factors (`1` and `25/24`) and the distances to `Q = (0, 0, -1/2)`. The four
symmetries fixing `Q` used to move the faces are in `Funktor/P149/Pieces.lean`.
-/

namespace Funktor.P149

open MeasureTheory Set Module ScottishBook149

/-- The point `Q = (0, 0, -1/2)`. -/
noncomputable def Q : E3 := !₂[0, 0, -(1 / 2)]

/-- The integrand of the potential at `Q`. -/
noncomputable def f (M : E3) : ENNReal := ENNReal.ofReal (1 / dist Q M)

/-- Linear part of the parametrization of the flat face. -/
noncomputable def LT : U →ₗ[ℝ] E3 where
  toFun p := !₂[p 0, p 1, 0]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c p := by ext i; fin_cases i <;> simp

/-- Linear part of the parametrization of the slanted face. -/
noncomputable def LS : U →ₗ[ℝ] E3 where
  toFun p := !₂[p 0, p 1, -(7 / 24) * p 0]
  map_add' p q := by ext i; fin_cases i <;> simp; ring
  map_smul' c p := by ext i; fin_cases i <;> simp; ring

/-- Offset of the slanted face. -/
noncomputable def aS : E3 := !₂[0, 0, 7 / 24]

lemma LT_apply (p : U) : LT p = !₂[p 0, p 1, 0] := rfl

lemma LS_apply (p : U) : LS p = !₂[p 0, p 1, -(7 / 24) * p 0] := rfl

lemma injective_LT : Function.Injective LT := by
  intro p q h
  have h0 := congrArg (fun r : E3 ↦ r 0) h
  have h1 := congrArg (fun r : E3 ↦ r 1) h
  simp [LT_apply] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

lemma injective_LS : Function.Injective LS := by
  intro p q h
  have h0 := congrArg (fun r : E3 ↦ r 0) h
  have h1 := congrArg (fun r : E3 ↦ r 1) h
  simp [LS_apply] at h0 h1
  ext i; fin_cases i <;> simp [h0, h1]

lemma normDet_LS : LS.normDet = 25 / 24 := by
  have h := LS.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  simp only [Matrix.det_fin_two, Matrix.gram, Matrix.of_apply] at h
  simp [LS_apply, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
    dotProduct, EuclideanSpace.norm_sq_eq, sq_abs] at h
  have h0 := LS.normDet_nonneg
  nlinarith [h]

lemma normDet_LT : LT.normDet = 1 := by
  have h := LT.normDet_sq_eq_det_gram (EuclideanSpace.basisFun (Fin 2) ℝ)
  simp only [Matrix.det_fin_two, Matrix.gram, Matrix.of_apply] at h
  simp [LT_apply, EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_three,
    dotProduct, EuclideanSpace.norm_sq_eq, sq_abs] at h
  have h0 := LT.normDet_nonneg
  rcases h with h | h
  · exact h
  · linarith

lemma dist_Q_LT (p : U) : dist Q (0 + LT p) = √(rT2 p) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Q, LT_apply, rT2, Real.dist_eq, sq_abs]

lemma dist_Q_LS (p : U) : dist Q (aS + LS p) = √(rS2 p) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_three]
  simp [Q, aS, LS_apply, rS2, Real.dist_eq, sq_abs]
  ring_nf

lemma f_LT (p : U) : f (0 + LT p) = FT p := by rw [f, dist_Q_LT, FT]

lemma f_LS (p : U) : f (aS + LS p) = FS p := by rw [f, dist_Q_LS, FS]

lemma finrank_U : (finrank ℝ U : ℝ) = 2 := by simp

/-- The integral over the slanted face over `tri`. -/
lemma lintegral_slanted :
    ∫⁻ M in (fun p ↦ aS + LS p) '' tri, f M ∂(μH[2] : Measure E3) =
      ENNReal.ofReal (25 / 24) * ∫⁻ p in tri, FS p ∂(μH[2] : Measure U) := by
  have h := LinearMap.setLIntegral_hausdorffMeasure_image_add injective_LS aS tri f
  rw [finrank_U, normDet_LS] at h
  simpa only [f_LS] using h

/-- The integral over the flat face over `triO`. -/
lemma lintegral_flat :
    ∫⁻ M in (fun p ↦ 0 + LT p) '' triO, f M ∂(μH[2] : Measure E3) =
      ∫⁻ p in triO, FT p ∂(μH[2] : Measure U) := by
  have h := LinearMap.setLIntegral_hausdorffMeasure_image_add injective_LT 0 triO f
  rw [finrank_U, normDet_LT, ENNReal.ofReal_one, one_mul] at h
  simpa only [f_LT] using h

end Funktor.P149
