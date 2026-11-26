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

public import FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation.Calc
public import FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation.Distribution
public import Mathlib.Analysis.SpecialFunctions.Pow.Integral

/-!
# A nonlinear Marcinkiewicz-type interpolation bound

Let `ν` be a finite measure and `U` an operator on real functions that maps `L^β` to `L^β`, is
Lipschitz in the `L^β` norm, and satisfies `‖U x‖_α ≤ M ‖x‖_α` on `L^α`, where `0 < β < α ≤ ∞`.
Then for every `β < γ < α` there is `M_γ` with `‖U x‖_γ ≤ M_γ ‖x‖_γ` on `L^γ`.

The proof splits `x = (x - clamp t x) + clamp t x` at every height `t`, bounds the distribution
function of `U x` by Chebyshev's inequality in `L^β` and `L^α` (`Distribution.lean`), and integrates
with the layer-cake formula and Tonelli (`Calc.lean`). This is the classical proof of the
Marcinkiewicz theorem, carried over to a nonlinear operator by writing
`U x = (U x - U (clamp t x)) + U (clamp t x)`.

## Main steps

* `meas_lt_div_mul_le`: the distribution bound at a fixed height `t > 0`, split into
  `meas_large_mul_le` (Lipschitz in `L^β`) and `meas_small_mul_le` (bounded in `L^α`);
* `lintegral_large_add_small_eq`: the two bounds integrated over `t > 0`;
* `lintegral_ofReal_abs_rpow_eq_lintegral_meas_lt`: the layer-cake formula for `‖U x‖ / c`;
* `lintegral_meas_lt_div_mul_le`: the distribution bound integrated over `t > 0`;
* `lintegral_rpow_le`: `∫ |U x| ^ γ ≤ interpConst β α γ L M_α * ∫ |x| ^ γ`;
* `MeasureTheory.exists_eLpNorm_le_of_lipschitz_uniform`: the `γ`-th root of the last bound.
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace MeasureTheory.NonlinearInterpolation

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}

/-- Integrand of the large part after Tonelli. -/
noncomputable def F₁ (b g : ℝ) (t s : ℝ) : ℝ≥0∞ :=
  (Iio s).indicator (fun _ ↦ ENNReal.ofReal (s ^ b)) t * ENNReal.ofReal (t ^ (-b)) *
    ENNReal.ofReal (t ^ (g - 1))

/-- Integrand of the small part after Tonelli. -/
noncomputable def F₂ (a g : ℝ) (t s : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (min s t ^ a) * ENNReal.ofReal (t ^ (-a)) * ENNReal.ofReal (t ^ (g - 1))

lemma measurable_F₁ (b g : ℝ) : Measurable fun p : ℝ × ℝ ↦ F₁ b g p.1 p.2 := by
  have : (fun p : ℝ × ℝ ↦ (Iio p.2).indicator (fun _ ↦ ENNReal.ofReal (p.2 ^ b)) p.1) =
      fun p ↦ if p.1 < p.2 then ENNReal.ofReal (p.2 ^ b) else 0 := by
    ext p; simp [indicator_apply]
  unfold F₁
  refine Measurable.mul (Measurable.mul ?_ (by fun_prop)) (by fun_prop)
  rw [this]
  exact (Measurable.ite (measurableSet_lt measurable_fst
    measurable_snd) (by fun_prop) measurable_const)

lemma measurable_F₂ (a g : ℝ) : Measurable fun p : ℝ × ℝ ↦ F₂ a g p.1 p.2 := by
  unfold F₂; fun_prop

lemma measurable_abs_comp {x : Ω → ℝ} (hx : Measurable x) :
    Measurable fun p : ℝ × Ω ↦ (p.1, |x p.2|) :=
  measurable_fst.prodMk ((continuous_abs.measurable.comp hx).comp measurable_snd)

lemma lintegral_F₁ [SFinite ν] {x : Ω → ℝ} (hx : Measurable x) {b g : ℝ} (hb : 0 < b)
    (hbg : b < g) :
    ∫⁻ t in Ioi 0, ∫⁻ ω, F₁ b g t |x ω| ∂ν =
      ENNReal.ofReal (1 / (g - b)) * ∫⁻ ω, ENNReal.ofReal (|x ω| ^ g) ∂ν := by
  have hm : Measurable (Function.uncurry fun t ω ↦ F₁ b g t |x ω|) := by
    have := (measurable_F₁ b g).comp (measurable_abs_comp hx)
    exact this
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω ↦ ?_
  simp only [F₁]
  rw [Calc.lintegral_large (abs_nonneg _) hb hbg, ← ENNReal.ofReal_mul (by
    have : 0 < g - b := by linarith
    positivity)]
  congr 1; ring

lemma lintegral_F₂ [SFinite ν] {x : Ω → ℝ} (hx : Measurable x) {a g : ℝ} (hg : 0 < g)
    (hga : g < a) :
    ∫⁻ t in Ioi 0, ∫⁻ ω, F₂ a g t |x ω| ∂ν =
      ENNReal.ofReal (1 / g + 1 / (a - g)) * ∫⁻ ω, ENNReal.ofReal (|x ω| ^ g) ∂ν := by
  have hm : Measurable (Function.uncurry fun t ω ↦ F₂ a g t |x ω|) := by
    have := (measurable_F₂ a g).comp (measurable_abs_comp hx)
    exact this
  rw [lintegral_lintegral_swap hm.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω ↦ ?_
  simp only [F₂]
  rw [Calc.lintegral_small (abs_nonneg _) hg hga, ← ENNReal.ofReal_mul (by
    have : 0 < a - g := by linarith
    positivity)]
  congr 1; ring
/-- The `L^p` seminorm of a real function, `0 < p < ∞`, as the `1/p`-th power of `∫ |f| ^ p`. -/
theorem _root_.MeasureTheory.eLpNorm_eq_lintegral_ofReal_abs_rpow {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp : p ≠ ∞) (f : Ω → ℝ) :
    eLpNorm f p ν = (∫⁻ ω, ENNReal.ofReal (|f ω| ^ p.toReal) ∂ν) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hp]
  congr 1
  exact lintegral_congr fun ω ↦ enorm_rpow_eq ENNReal.toReal_nonneg

/-- Pulling a positive constant `c` out of `∫ |u| ^ g`. -/
lemma lintegral_ofReal_abs_rpow_eq_mul (u : Ω → ℝ) {c : ℝ} (hc : 0 < c) (g : ℝ) :
    ∫⁻ ω, ENNReal.ofReal (|u ω| ^ g) ∂ν =
      ENNReal.ofReal (c ^ g) * ∫⁻ ω, ENNReal.ofReal ((‖u ω‖ / c) ^ g) ∂ν := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun ω ↦ ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [Real.norm_eq_abs, Real.div_rpow (abs_nonneg _) hc.le]
  have : 0 < c ^ g := by positivity
  field_simp

/-- The layer-cake formula for `∫ |u| ^ g`, written with the distribution function of
`‖u‖ / c` for a positive constant `c`. -/
lemma lintegral_ofReal_abs_rpow_eq_lintegral_meas_lt {u : Ω → ℝ} (hu : AEMeasurable u ν) {c : ℝ}
    (hc : 0 < c) {g : ℝ} (hg : 0 < g) :
    ∫⁻ ω, ENNReal.ofReal (|u ω| ^ g) ∂ν = ENNReal.ofReal (c ^ g) * (ENNReal.ofReal g *
      ∫⁻ t in Ioi 0, ν {ω | t < ‖u ω‖ / c} * ENNReal.ofReal (t ^ (g - 1))) := by
  rw [lintegral_ofReal_abs_rpow_eq_mul _ hc, lintegral_rpow_eq_lintegral_meas_lt_mul ν
    (f := fun ω ↦ ‖u ω‖ / c) (.of_forall fun ω ↦ div_nonneg (norm_nonneg _) hc.le)
    (hu.norm.div_const _) hg]

/-- The constant `D` of the bound `∫ |U x| ^ γ ≤ D ∫ |x| ^ γ` (`lintegral_rpow_le`); the constant
of `exists_eLpNorm_le_of_lipschitz_uniform` is `D ^ (1 / γ)`. -/
noncomputable def interpConst (β α γ : ℝ≥0∞) (L Mα : ℝ≥0) : ℝ≥0∞ :=
  ENNReal.ofReal (((Mα : ℝ) + 1 + 1) ^ γ.toReal) * (ENNReal.ofReal γ.toReal *
    ((L : ℝ≥0∞) ^ β.toReal * ENNReal.ofReal (1 / (γ.toReal - β.toReal)) +
      if α = ∞ then 0 else ENNReal.ofReal (1 / γ.toReal + 1 / (α.toReal - γ.toReal))))

lemma interpConst_ne_top (β α γ : ℝ≥0∞) (L Mα : ℝ≥0) : interpConst β α γ L Mα ≠ ∞ := by
  have hL : (L : ℝ≥0∞) ^ β.toReal ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg ENNReal.coe_ne_top
  have hC : (if α = ∞ then 0 else
      ENNReal.ofReal (1 / γ.toReal + 1 / (α.toReal - γ.toReal))) ≠ ∞ := by
    split_ifs <;> simp
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hL ENNReal.ofReal_ne_top, hC⟩))

/-- The large part of the distribution bound, weighted by `t ^ (g - 1)`: Chebyshev in `L^β` and
the Lipschitz bound, written with the integrand `F₁`. -/
lemma meas_large_mul_le [IsFiniteMeasure ν] {β : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ : β ≠ ∞) (U : (Ω → ℝ) → (Ω → ℝ))
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν)
    {x x' : Ω → ℝ} (hx : MemLp x β ν) (hxx' : x =ᵐ[ν] x') {t : ℝ} (ht : 0 < t) (g : ℝ) :
    ν {ω | ENNReal.ofReal t ≤ ‖U x ω - U (clamp t x) ω‖ₑ} * ENNReal.ofReal (t ^ (g - 1)) ≤
      (L : ℝ≥0∞) ^ β.toReal * ∫⁻ ω, F₁ β.toReal g t |x' ω| ∂ν := by
  have h := meas_large_le hβ0 hβ U hUβ L hLip hx ht
  calc _ ≤ ENNReal.ofReal (t ^ (-β.toReal)) * ((L : ℝ≥0∞) ^ β.toReal *
        ∫⁻ ω, (Iio |x ω|).indicator (fun _ ↦ ENNReal.ofReal (|x ω| ^ β.toReal)) t ∂ν) *
          ENNReal.ofReal (t ^ (g - 1)) := by gcongr
    _ = (L : ℝ≥0∞) ^ β.toReal * ((∫⁻ ω, (Iio |x ω|).indicator
          (fun _ ↦ ENNReal.ofReal (|x ω| ^ β.toReal)) t ∂ν) * ENNReal.ofReal (t ^ (-β.toReal)) *
          ENNReal.ofReal (t ^ (g - 1))) := by ring
    _ = _ := by
      rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
      simp only [F₁]
      congr 1
      exact lintegral_congr_ae (hxx'.mono fun ω h ↦ by simp only [h])

/-- The small part of the distribution bound, weighted by `t ^ (g - 1)`: Chebyshev in `L^α` and
the `L^α` bound, written with the integrand `F₂`; it vanishes for `α = ∞`. -/
lemma meas_small_mul_le [IsFiniteMeasure ν] {α : ℝ≥0∞} (hα0 : α ≠ 0) (U : (Ω → ℝ) → (Ω → ℝ)) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν)
    {x x' : Ω → ℝ} (hx : AEStronglyMeasurable x ν) (hxx' : x =ᵐ[ν] x') {t : ℝ} (ht : 0 < t)
    (g : ℝ) :
    ν {ω | ((Mα : ℝ) + 1) * t < ‖U (clamp t x) ω‖} * ENNReal.ofReal (t ^ (g - 1)) ≤
      if α = ∞ then 0 else ∫⁻ ω, F₂ α.toReal g t |x' ω| ∂ν := by
  by_cases hα : α = ∞
  · subst hα
    rw [meas_small_top U Mα hUα hx ht]
    simp
  · rw [if_neg hα]
    have h := meas_small_le hα0 hα U Mα hUα hx ht
    calc _ ≤ ENNReal.ofReal (t ^ (-α.toReal)) *
          (∫⁻ ω, ENNReal.ofReal (min |x ω| t ^ α.toReal) ∂ν) *
            ENNReal.ofReal (t ^ (g - 1)) := by gcongr
      _ = (∫⁻ ω, ENNReal.ofReal (min |x ω| t ^ α.toReal) ∂ν) *
            ENNReal.ofReal (t ^ (-α.toReal)) * ENNReal.ofReal (t ^ (g - 1)) := by ring
      _ = _ := by
        rw [← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
          ← lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        simp only [F₂]
        exact lintegral_congr_ae (hxx'.mono fun ω h ↦ by simp only [h])

/-- **Distribution bound.** At every height `t > 0`, the distribution function of
`‖U x‖ / (M_α + 2)`, weighted by `t ^ (g - 1)`, is bounded by the integrands `F₁` and `F₂`. -/
lemma meas_lt_div_mul_le [IsFiniteMeasure ν] {β α : ℝ≥0∞} (hβ0 : β ≠ 0) (hβ : β ≠ ∞) (hα0 : α ≠ 0)
    (U : (Ω → ℝ) → (Ω → ℝ)) (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν)
    {x x' : Ω → ℝ} (hx : MemLp x β ν) (hxx' : x =ᵐ[ν] x') {t : ℝ} (ht : 0 < t) (g : ℝ) :
    ν {ω | t < ‖U x ω‖ / ((Mα : ℝ) + 1 + 1)} * ENNReal.ofReal (t ^ (g - 1)) ≤
      (L : ℝ≥0∞) ^ β.toReal * ∫⁻ ω, F₁ β.toReal g t |x' ω| ∂ν +
        if α = ∞ then 0 else ∫⁻ ω, F₂ α.toReal g t |x' ω| ∂ν := by
  calc _ ≤ (ν {ω | ENNReal.ofReal t ≤ ‖U x ω - U (clamp t x) ω‖ₑ} +
        ν {ω | ((Mα : ℝ) + 1) * t < ‖U (clamp t x) ω‖}) * ENNReal.ofReal (t ^ (g - 1)) := by
          gcongr
          exact meas_lt_div_le U x _
    _ ≤ _ := by
          rw [add_mul]
          exact add_le_add (meas_large_mul_le hβ0 hβ U hUβ L hLip hx hxx' ht g)
            (meas_small_mul_le hα0 U Mα hUα hx.1 hxx' ht g)

/-- Integrating the two integrands of the distribution bound over `t > 0` (Tonelli). -/
lemma lintegral_large_add_small_eq [SFinite ν] {x : Ω → ℝ} (hx : Measurable x)
    {β α γ : ℝ≥0∞} (hβ0 : β ≠ 0) (hβγ : β < γ) (hγα : γ < α) (L : ℝ≥0) :
    ∫⁻ t in Ioi 0, ((L : ℝ≥0∞) ^ β.toReal * ∫⁻ ω, F₁ β.toReal γ.toReal t |x ω| ∂ν +
        if α = ∞ then 0 else ∫⁻ ω, F₂ α.toReal γ.toReal t |x ω| ∂ν) =
      ((L : ℝ≥0∞) ^ β.toReal * ENNReal.ofReal (1 / (γ.toReal - β.toReal)) +
        if α = ∞ then 0 else ENNReal.ofReal (1 / γ.toReal + 1 / (α.toReal - γ.toReal))) *
        ∫⁻ ω, ENNReal.ofReal (|x ω| ^ γ.toReal) ∂ν := by
  have hγtop : γ ≠ ∞ := hγα.ne_top
  have hβtop : β ≠ ∞ := (hβγ.trans hγα).ne_top
  have hb : 0 < β.toReal := ENNReal.toReal_pos hβ0 hβtop
  have hbg : β.toReal < γ.toReal := (ENNReal.toReal_lt_toReal hβtop hγtop).mpr hβγ
  have hm : Measurable fun t ↦ (L : ℝ≥0∞) ^ β.toReal * ∫⁻ ω, F₁ β.toReal γ.toReal t |x ω| ∂ν :=
    (((measurable_F₁ _ _).comp (measurable_abs_comp hx)).lintegral_prod_right').const_mul _
  rw [lintegral_add_left hm, lintegral_const_mul' _ _
    (ENNReal.rpow_ne_top_of_nonneg hb.le ENNReal.coe_ne_top), lintegral_F₁ hx hb hbg, add_mul,
    mul_assoc]
  congr 1
  by_cases hα : α = ∞
  · simp [hα]
  · simp only [if_neg hα]
    exact lintegral_F₂ hx (hb.trans hbg) ((ENNReal.toReal_lt_toReal hγtop hα).mpr hγα)

/-- **The integrated distribution bound.** The distribution bound at every height `t > 0`,
integrated over `t > 0` against `t ^ (γ - 1)`. -/
lemma lintegral_meas_lt_div_mul_le [IsFiniteMeasure ν] {β α γ : ℝ≥0∞} (hβ0 : β ≠ 0)
    (hβγ : β < γ) (hγα : γ < α) (U : (Ω → ℝ) → (Ω → ℝ))
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν)
    {x : Ω → ℝ} (hx : MemLp x γ ν) :
    ∫⁻ t in Ioi 0, ν {ω | t < ‖U x ω‖ / ((Mα : ℝ) + 1 + 1)} *
        ENNReal.ofReal (t ^ (γ.toReal - 1)) ≤
      ((L : ℝ≥0∞) ^ β.toReal * ENNReal.ofReal (1 / (γ.toReal - β.toReal)) +
        if α = ∞ then 0 else ENNReal.ofReal (1 / γ.toReal + 1 / (α.toReal - γ.toReal))) *
        ∫⁻ ω, ENNReal.ofReal (|x ω| ^ γ.toReal) ∂ν := by
  have hα0 : α ≠ 0 := (zero_le.trans_lt hγα).ne'
  have hxx' : x =ᵐ[ν] hx.1.mk x := hx.1.ae_eq_mk
  have hI : ∫⁻ ω, ENNReal.ofReal (|x ω| ^ γ.toReal) ∂ν =
      ∫⁻ ω, ENNReal.ofReal (|hx.1.mk x ω| ^ γ.toReal) ∂ν :=
    lintegral_congr_ae (hxx'.mono fun ω h ↦ by simp only [h])
  rw [hI, ← lintegral_large_add_small_eq hx.1.stronglyMeasurable_mk.measurable hβ0 hβγ hγα L]
  exact setLIntegral_mono' measurableSet_Ioi fun t ht ↦
    meas_lt_div_mul_le hβ0 (hβγ.trans hγα).ne_top hα0 U hUβ L hLip Mα hUα
      (hx.mono_exponent hβγ.le) hxx' (mem_Ioi.mp ht) _

/-- **The integrated bound.** `∫ |U x| ^ γ ≤ D ∫ |x| ^ γ` with `D = interpConst β α γ L M_α`:
the layer-cake formula for `‖U x‖ / (M_α + 2)`, the distribution bound at every height, and
Tonelli. -/
lemma lintegral_rpow_le [IsFiniteMeasure ν] {β α γ : ℝ≥0∞} (hβ0 : β ≠ 0) (hβγ : β < γ)
    (hγα : γ < α) (U : (Ω → ℝ) → (Ω → ℝ)) (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν) (Mα : ℝ≥0)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν)
    {x : Ω → ℝ} (hx : MemLp x γ ν) :
    ∫⁻ ω, ENNReal.ofReal (|U x ω| ^ γ.toReal) ∂ν ≤
      interpConst β α γ L Mα * ∫⁻ ω, ENNReal.ofReal (|x ω| ^ γ.toReal) ∂ν := by
  have hg : 0 < γ.toReal := ENNReal.toReal_pos (zero_le.trans_lt hβγ).ne' hγα.ne_top
  have hc : (0 : ℝ) < (Mα : ℝ) + 1 + 1 := by positivity
  rw [lintegral_ofReal_abs_rpow_eq_lintegral_meas_lt
    (hUβ x (hx.mono_exponent hβγ.le)).1.aemeasurable hc hg, interpConst, mul_assoc, mul_assoc]
  gcongr _ * (_ * ?_)
  exact lintegral_meas_lt_div_mul_le hβ0 hβγ hγα U hUβ L hLip Mα hUα hx

/-- **Nonlinear interpolation, uniform constant.** There is `M_γ`, depending only on `β`, `γ`,
`α`, `L` and `M_α`, such that every operator that is `L`-Lipschitz in `L^β` and satisfies
`‖U x‖_α ≤ M_α ‖x‖_α` on `L^α` satisfies `‖U x‖_γ ≤ M_γ ‖x‖_γ` on `L^γ`, `β < γ < α`, on a finite
measure space. -/
theorem _root_.MeasureTheory.exists_eLpNorm_le_of_lipschitz_uniform [IsFiniteMeasure ν]
    {β α γ : ℝ≥0∞} (hβ0 : β ≠ 0) (hβγ : β < γ) (hγα : γ < α) (L Mα : ℝ≥0) :
    ∃ Mγ : ℝ≥0, ∀ U : (Ω → ℝ) → (Ω → ℝ), (∀ x, MemLp x β ν → MemLp (U x) β ν) →
      (∀ x y, MemLp x β ν → MemLp y β ν →
        eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν) →
      (∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν) →
      ∀ x, MemLp x γ ν → MemLp (U x) γ ν ∧ eLpNorm (U x) γ ν ≤ Mγ * eLpNorm x γ ν := by
  have hγ0 : γ ≠ 0 := (zero_le.trans_lt hβγ).ne'
  have hg : 0 < γ.toReal := ENNReal.toReal_pos hγ0 hγα.ne_top
  have hD : interpConst β α γ L Mα ^ (1 / γ.toReal) ≠ ∞ :=
    ENNReal.rpow_ne_top_of_nonneg (by positivity) (interpConst_ne_top β α γ L Mα)
  refine ⟨(interpConst β α γ L Mα ^ (1 / γ.toReal)).toNNReal, fun U hUβ hLip hα x hx ↦ ?_⟩
  have hle : eLpNorm (U x) γ ν ≤ interpConst β α γ L Mα ^ (1 / γ.toReal) * eLpNorm x γ ν := by
    rw [eLpNorm_eq_lintegral_ofReal_abs_rpow hγ0 hγα.ne_top,
      eLpNorm_eq_lintegral_ofReal_abs_rpow hγ0 hγα.ne_top,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
    gcongr
    exact lintegral_rpow_le hβ0 hβγ hγα U hUβ L hLip Mα hα hx
  refine ⟨⟨(hUβ x (hx.mono_exponent hβγ.le)).1, hle.trans_lt (ENNReal.mul_lt_top hD.lt_top hx.2)⟩,
    ?_⟩
  rwa [ENNReal.coe_toNNReal hD]

/-- **Nonlinear interpolation.** An operator that is Lipschitz in `L^β` and bounded in `L^α`
(in the sense `‖U x‖_α ≤ M ‖x‖_α`) is bounded in the same sense in every `L^γ`, `β < γ < α`,
on a finite measure space. -/
theorem _root_.MeasureTheory.exists_eLpNorm_le_of_lipschitz [IsFiniteMeasure ν] {β α γ : ℝ≥0∞}
    (hβ0 : β ≠ 0) (hβγ : β < γ) (hγα : γ < α) (U : (Ω → ℝ) → (Ω → ℝ))
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν) (L : ℝ≥0)
    (hLip : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ L * eLpNorm (x - y) β ν)
    (Mα : ℝ≥0) (hα : ∀ x, MemLp x α ν → MemLp (U x) α ν ∧ eLpNorm (U x) α ν ≤ Mα * eLpNorm x α ν) :
    ∃ Mγ : ℝ≥0, ∀ x, MemLp x γ ν → MemLp (U x) γ ν ∧ eLpNorm (U x) γ ν ≤ Mγ * eLpNorm x γ ν := by
  obtain ⟨Mγ, h⟩ := exists_eLpNorm_le_of_lipschitz_uniform (ν := ν) hβ0 hβγ hγα L Mα
  exact ⟨Mγ, h U hUβ hLip hα⟩

end MeasureTheory.NonlinearInterpolation
