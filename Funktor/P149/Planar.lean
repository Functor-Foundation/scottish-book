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
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Scottish Book entry 149: the planar comparison

The counterexample to entry 149 (`Funktor/ScottishBook149.lean`) compares the integral of `1 / r`
over one triangular face of a low pyramid with the integral over the corresponding quarter of the
flat face below it. After parametrizing both faces over the triangle
`tri = {p | |p₁| ≤ p₀ ≤ 1}` of the plane, the comparison is

`(25 / 24) ∫_tri FS ≤ ∫_tri FT`,

where `FT p = 1 / √(p₀² + p₁² + 1/4)` (distance to `Q = (0, 0, -1/2)` from the flat face) and
`FS q = 1 / √(q₀² + q₁² + (1/2 + 7/24 (1 - q₀))²)` (distance from the slanted face of height
`7/24`), and `25/24 = √(1 + (7/24)²)` is the area factor of the slanted face.

Proof: the central projection from `(0, 0, -2)`, `Φ p = t(p₀) • p` with
`t(x) = (55/24) / (2 + 7x/24)`, maps `tri` onto itself with Jacobian `2 (55/24)² / (2 + 7x/24)³`,
and after this change of variables the inequality holds pointwise: squared and multiplied by
`(2 + 7x/24)⁶` it is linear in `p₁²`, and at `p₁ = 0` and `p₁² = p₀²` it is a polynomial
inequality of degree six on `[0, 1]`. Its Bernstein coefficients are positive (checked outside
Lean); `nlinarith` receives the Bernstein products `xᵏ (1 - x)⁶⁻ᵏ` as hints.
-/

namespace Funktor.P149

open MeasureTheory Set

/-- The parameter plane. -/
abbrev U := EuclideanSpace ℝ (Fin 2)

/-- The closed triangle `|p₁| ≤ p₀ ≤ 1`. -/
def tri : Set U := {p | |p 1| ≤ p 0 ∧ p 0 ≤ 1}

/-- The triangle without the two slanted edges, `|p₁| < p₀ ≤ 1`. -/
def triO : Set U := {p | |p 1| < p 0 ∧ p 0 ≤ 1}

/-- Squared distance from `Q = (0, 0, -1/2)` to the point `(p₀, p₁, 0)` of the flat face. -/
noncomputable def rT2 (p : U) : ℝ := p 0 ^ 2 + p 1 ^ 2 + (1 / 2) ^ 2

/-- Squared distance from `Q` to the point `(q₀, q₁, 7/24 (1 - q₀))` of the slanted face. -/
noncomputable def rS2 (q : U) : ℝ := q 0 ^ 2 + q 1 ^ 2 + (1 / 2 + 7 / 24 * (1 - q 0)) ^ 2

/-- The integrand on the flat face. -/
noncomputable def FT (p : U) : ENNReal := ENNReal.ofReal (1 / √(rT2 p))

/-- The integrand on the slanted face. -/
noncomputable def FS (q : U) : ENNReal := ENNReal.ofReal (1 / √(rS2 q))

/-- The scaling factor of the central projection from `(0, 0, -2)`. -/
noncomputable def tS (x : ℝ) : ℝ := 55 / 24 * (2 + 7 / 24 * x)⁻¹

/-- Its derivative. -/
noncomputable def tS' (x : ℝ) : ℝ := 55 / 24 * (-(7 / 24 * 1) / (2 + 7 / 24 * x) ^ 2)

/-- The central projection from `(0, 0, -2)`, read on the parameter plane. -/
noncomputable def Φ (p : U) : U := tS (p 0) • p

/-- The derivative of `Φ`. -/
noncomputable def Φ' (p : U) : U →L[ℝ] U :=
  tS (p 0) • ContinuousLinearMap.id ℝ U + (tS' (p 0) • EuclideanSpace.proj (0 : Fin 2)).smulRight p

lemma hasDerivAt_tS {x : ℝ} (hx : 0 ≤ x) : HasDerivAt tS (tS' x) x := by
  have h : (2 : ℝ) + 7 / 24 * x ≠ 0 := by positivity
  exact HasDerivAt.const_mul (55 / 24)
    (HasDerivAt.inv (HasDerivAt.const_add 2 (HasDerivAt.const_mul (7 / 24) (hasDerivAt_id x))) h)

lemma hasFDerivAt_Φ {p : U} (hp : 0 ≤ p 0) : HasFDerivAt Φ (Φ' p) p := by
  have h0 : HasFDerivAt (fun q : U ↦ q 0) (EuclideanSpace.proj (0 : Fin 2) : U →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj (0 : Fin 2) : U →L[ℝ] ℝ).hasFDerivAt
  have h1 := (hasDerivAt_tS hp).comp_hasFDerivAt p h0
  exact h1.smul (hasFDerivAt_id p)

lemma det_Φ' (p : U) : (Φ' p).det = tS (p 0) * (tS (p 0) + tS' (p 0) * p 0) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Φ']
  ring

lemma tS_pos {x : ℝ} (hx : 0 ≤ x) : 0 < tS x := by unfold tS; positivity

lemma Φ_apply (p : U) (i : Fin 2) : Φ p i = tS (p 0) * p i := by
  simp [Φ]

lemma tri_subset_image : tri ⊆ Φ '' tri := by
  rintro q ⟨h1, h2⟩
  have hq0 : 0 ≤ q 0 := (abs_nonneg _).trans h1
  have hd : 0 < 55 - 7 * q 0 := by linarith
  have hs : 0 < 48 / (55 - 7 * q 0) := by positivity
  refine ⟨(48 / (55 - 7 * q 0)) • q, ⟨?_, ?_⟩, ?_⟩
  · simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    exact mul_le_mul_of_nonneg_left h1 hs.le
  · simp only [PiLp.smul_apply, smul_eq_mul]
    rw [div_mul_eq_mul_div, div_le_one hd]
    linarith
  · have key : tS (48 / (55 - 7 * q 0) * q 0) * (48 / (55 - 7 * q 0)) = 1 := by
      unfold tS
      field_simp
      ring
    simp only [Φ, PiLp.smul_apply, smul_eq_mul, smul_smul, key, one_smul]

lemma injOn_Φ : InjOn Φ tri := by
  rintro p ⟨hp1, -⟩ p' ⟨hp1', -⟩ h
  have hx : 0 ≤ p 0 := (abs_nonneg _).trans hp1
  have hx' : 0 ≤ p' 0 := (abs_nonneg _).trans hp1'
  have h0 := congrArg (fun r : U ↦ r 0) h
  simp only [Φ_apply] at h0
  have e : p 0 = p' 0 := by
    unfold tS at h0
    field_simp at h0
    linarith
  simp only [Φ, e] at h
  exact smul_right_injective U (tS_pos hx').ne' h

lemma measurableSet_tri : MeasurableSet tri := by
  have : IsClosed tri := by
    apply IsClosed.inter
    · exact isClosed_le (continuous_abs.comp (EuclideanSpace.proj (1 : Fin 2)).continuous)
        (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
  exact this.measurableSet

lemma polyY0 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (25 / 24) ^ 2 * 4 * (55 / 24) ^ 4 * (x ^ 2 + 1 / 4) ≤
      (2 + 7 / 24 * x) ^ 4 * ((55 / 24) ^ 2 * x ^ 2 + (19 / 12 - 7 / 16 * x) ^ 2) := by
  have a := sub_nonneg.2 h1
  nlinarith [pow_nonneg a 6, mul_nonneg h0 (pow_nonneg a 5),
    mul_nonneg (pow_nonneg h0 2) (pow_nonneg a 4), mul_nonneg (pow_nonneg h0 3) (pow_nonneg a 3),
    mul_nonneg (pow_nonneg h0 4) (pow_nonneg a 2), mul_nonneg (pow_nonneg h0 5) a, pow_nonneg h0 6]

lemma polyY1 (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    (25 / 24) ^ 2 * 4 * (55 / 24) ^ 4 * (2 * x ^ 2 + 1 / 4) ≤
      (2 + 7 / 24 * x) ^ 4 * ((55 / 24) ^ 2 * (2 * x ^ 2) + (19 / 12 - 7 / 16 * x) ^ 2) := by
  have a := sub_nonneg.2 h1
  nlinarith [pow_nonneg a 6, mul_nonneg h0 (pow_nonneg a 5),
    mul_nonneg (pow_nonneg h0 2) (pow_nonneg a 4), mul_nonneg (pow_nonneg h0 3) (pow_nonneg a 3),
    mul_nonneg (pow_nonneg h0 4) (pow_nonneg a 2), mul_nonneg (pow_nonneg h0 5) a, pow_nonneg h0 6]

/-- The polynomial inequality behind the pointwise comparison; it is linear in `y²`, so the cases
`y = 0` and `y² = x²` suffice. -/
lemma poly (x y : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hy : y ^ 2 ≤ x ^ 2) :
    (25 / 24) ^ 2 * 4 * (55 / 24) ^ 4 * (x ^ 2 + y ^ 2 + 1 / 4) ≤
      (2 + 7 / 24 * x) ^ 4 * ((55 / 24) ^ 2 * (x ^ 2 + y ^ 2) + (19 / 12 - 7 / 16 * x) ^ 2) := by
  have A := polyY0 x h0 h1
  have B := polyY1 x h0 h1
  set c := (2 + 7 / 24 * x) ^ 4 * (55 / 24) ^ 2 - (25 / 24) ^ 2 * 4 * (55 / 24) ^ 4 with hc
  rcases le_or_gt 0 c with hc0 | hc0
  · nlinarith [mul_nonneg hc0 (sq_nonneg y)]
  · nlinarith [mul_le_mul_of_nonpos_left hy hc0.le]

lemma key_real (x y : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (hy : |y| ≤ x) :
    (25 / 24 * (tS x * (tS x + tS' x * x))) ^ 2 * (x ^ 2 + y ^ 2 + (1 / 2) ^ 2) ≤
      (tS x * x) ^ 2 + (tS x * y) ^ 2 + (1 / 2 + 7 / 24 * (1 - tS x * x)) ^ 2 := by
  have hD : 0 < 2 + 7 / 24 * x := by positivity
  have hy2 : y ^ 2 ≤ x ^ 2 := by
    rw [← sq_abs y]; exact pow_le_pow_left₀ (abs_nonneg y) hy 2
  have e1 : tS x * (tS x + tS' x * x) = 2 * (55 / 24) ^ 2 / (2 + 7 / 24 * x) ^ 3 := by
    unfold tS tS'; field_simp; ring
  have e2 : (tS x * x) ^ 2 + (tS x * y) ^ 2 + (1 / 2 + 7 / 24 * (1 - tS x * x)) ^ 2 =
      ((55 / 24) ^ 2 * (x ^ 2 + y ^ 2) + (19 / 12 - 7 / 16 * x) ^ 2) / (2 + 7 / 24 * x) ^ 2 := by
    unfold tS; field_simp; ring
  rw [e1, e2, le_div_iff₀ (by positivity)]
  have P := poly x y h0 h1 hy2
  have e3 : (25 / 24 * (2 * (55 / 24) ^ 2 / (2 + 7 / 24 * x) ^ 3)) ^ 2 *
      (x ^ 2 + y ^ 2 + (1 / 2) ^ 2) * (2 + 7 / 24 * x) ^ 2 =
      (25 / 24) ^ 2 * 4 * (55 / 24) ^ 4 * (x ^ 2 + y ^ 2 + 1 / 4) / (2 + 7 / 24 * x) ^ 4 := by
    field_simp; ring
  rw [e3, div_le_iff₀ (by positivity)]
  linarith

lemma det_Φ'_pos {x : ℝ} (hx : 0 ≤ x) : 0 < tS x * (tS x + tS' x * x) := by
  have e1 : tS x * (tS x + tS' x * x) = 2 * (55 / 24) ^ 2 / (2 + 7 / 24 * x) ^ 3 := by
    unfold tS tS'; field_simp; ring
  rw [e1]; positivity

lemma rT2_pos (p : U) : 0 < rT2 p := by unfold rT2; positivity

lemma rS2_pos (q : U) : 0 < rS2 q := by
  unfold rS2
  nlinarith [sq_nonneg (q 0 - 7 / 24 * (1 / 2 + 7 / 24 * (1 - q 0))), sq_nonneg (q 1)]

/-- The pointwise comparison after the change of variables. -/
lemma pointwise {p : U} (hp : p ∈ tri) :
    ENNReal.ofReal (25 / 24) * (ENNReal.ofReal |(Φ' p).det| * FS (Φ p)) ≤ FT p := by
  obtain ⟨h1, h2⟩ := hp
  have h0 : 0 ≤ p 0 := (abs_nonneg _).trans h1
  have hJ := det_Φ'_pos h0
  rw [det_Φ', abs_of_pos hJ, FS, FT, ← ENNReal.ofReal_mul hJ.le, ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  have ha := rS2_pos (Φ p)
  have hb := rT2_pos p
  have key := key_real (p 0) (p 1) h0 h2 h1
  have hK : 0 ≤ 25 / 24 * (tS (p 0) * (tS (p 0) + tS' (p 0) * p 0)) := by positivity
  have hsq : 25 / 24 * (tS (p 0) * (tS (p 0) + tS' (p 0) * p 0)) * √(rT2 p) ≤ √(rS2 (Φ p)) := by
    rw [← Real.sqrt_sq hK, ← Real.sqrt_mul (sq_nonneg _)]
    apply Real.sqrt_le_sqrt
    simpa only [rS2, rT2, Φ_apply] using key
  rw [← mul_assoc, mul_one_div, div_le_div_iff₀ (Real.sqrt_pos.2 ha) (Real.sqrt_pos.2 hb), one_mul]
  exact hsq

/-- The two slanted edges of the triangle are null for every additive Haar measure. -/
lemma measure_tri_diff (μ : Measure U) [μ.IsAddHaarMeasure] : μ (tri \ triO) = 0 := by
  let f₁ : U →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) - EuclideanSpace.proj (0 : Fin 2)
  let f₂ : U →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2) + EuclideanSpace.proj (0 : Fin 2)
  have hne : ∀ f : U →L[ℝ] ℝ, f (EuclideanSpace.single 0 1) ≠ 0 →
      LinearMap.ker (f : U →ₗ[ℝ] ℝ) ≠ ⊤ := by
    intro f hf htop
    exact hf (LinearMap.mem_ker.1 (htop ▸ Submodule.mem_top))
  have h₁ : μ (LinearMap.ker (f₁ : U →ₗ[ℝ] ℝ) : Set U) = 0 :=
    Measure.addHaar_submodule μ _ (hne f₁ (by simp [f₁]))
  have h₂ : μ (LinearMap.ker (f₂ : U →ₗ[ℝ] ℝ) : Set U) = 0 :=
    Measure.addHaar_submodule μ _ (hne f₂ (by simp [f₂]))
  refine measure_mono_null (fun p hp ↦ ?_) (measure_union_null h₁ h₂)
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  have h4 : |p 1| = p 0 := le_antisymm h1 (not_lt.1 fun h ↦ h3 ⟨h, h2⟩)
  rcases abs_eq_abs.1 (h4.trans (abs_of_nonneg ((abs_nonneg _).trans h1)).symm) with h | h
  · left; simp [f₁, h]
  · right; simp [f₂, h]

/-- The planar comparison, for any additive Haar measure on the plane. -/
theorem planar (μ : Measure U) [μ.IsAddHaarMeasure] :
    ENNReal.ofReal (25 / 24) * ∫⁻ q in tri, FS q ∂μ ≤ ∫⁻ p in triO, FT p ∂μ := by
  have hderiv : ∀ p ∈ tri, HasFDerivWithinAt Φ (Φ' p) tri p := fun p hp ↦
    (hasFDerivAt_Φ ((abs_nonneg _).trans hp.1)).hasFDerivWithinAt
  calc ENNReal.ofReal (25 / 24) * ∫⁻ q in tri, FS q ∂μ
      ≤ ENNReal.ofReal (25 / 24) * ∫⁻ q in Φ '' tri, FS q ∂μ := by
        gcongr; exact tri_subset_image
    _ = ENNReal.ofReal (25 / 24) * ∫⁻ p in tri, ENNReal.ofReal |(Φ' p).det| * FS (Φ p) ∂μ := by
        rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul μ measurableSet_tri hderiv injOn_Φ]
    _ = ∫⁻ p in tri, ENNReal.ofReal (25 / 24) * (ENNReal.ofReal |(Φ' p).det| * FS (Φ p)) ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ p in tri, FT p ∂μ := setLIntegral_mono' measurableSet_tri fun p hp ↦ pointwise hp
    _ ≤ ∫⁻ p in triO ∪ (tri \ triO), FT p ∂μ := lintegral_mono_set fun p hp ↦ by
        by_cases h : p ∈ triO
        · exact Or.inl h
        · exact Or.inr ⟨hp, h⟩
    _ ≤ ∫⁻ p in triO, FT p ∂μ + ∫⁻ p in tri \ triO, FT p ∂μ := lintegral_union_le _ _ _
    _ = ∫⁻ p in triO, FT p ∂μ := by
        rw [setLIntegral_measure_zero _ _ (measure_tri_diff μ), add_zero]

end Funktor.P149
