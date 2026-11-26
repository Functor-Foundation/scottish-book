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

public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Probability.CentralLimitTheorem

/-!
# Characteristic functions of variables with infinite variance

Khintchin's answer to Problem 126 of the Scottish Book, on any probability space: if `f` is not
square integrable, then `(∫ exp(i f / √n) dμ)ⁿ → 0`
(`ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_not_memLp`). With
`φ(s) = ∫ e^{i s f} dμ`: `|φ(s)|² = ∬ cos (s (f x - f y))` (product of `φ` and its conjugate), so
`1 - |φ(s)|² = ∬ (1 - cos (s (f x - f y)))`; since `1 - cos t ≥ t² / 4` for `|t| ≤ 1`, Fatou's
lemma gives `n (1 - |φ(1/√n)|²) → ∞`, because `∬ (f x - f y)² = ∞` when `f ∉ L²` (Tonelli);
finally `|φ(1/√n)ⁿ|² = (1 - v)ⁿ ≤ e^{-n v}` with `v = 1 - |φ(1/√n)|²`
(`Complex.norm_pow_sq_le_exp`).
The divergence step is `ProbabilityTheory.InfiniteVariance.tendsto_mul_one_sub_norm_sq_φ`; it
writes `n (1 - |φ(1/√n)|²)` as a lower integral
(`ProbabilityTheory.InfiniteVariance.ofReal_mul_one_sub_norm_sq_φ`) and applies the divergent form
of Fatou's lemma `MeasureTheory.tendsto_lintegral_nhds_top_of_le_liminf`.

The finite-variance companion `ProbabilityTheory.tendsto_integral_exp_div_sqrt_pow_of_memLp` is the
characteristic-function step of Mathlib's central limit theorem in the same form; it uses
`ProbabilityTheory.InfiniteVariance.integral_exp_div_eq_one_of_integral_sq_eq_zero` (the case
`∫ f² = 0`), `ProbabilityTheory.InfiniteVariance.integral_div_sqrt_integral_sq_sq` and
`ProbabilityTheory.InfiniteVariance.charFun_map_div_apply_inv_mul` (normalisation by `√(∫ f²)`).
Auxiliary lemmas are in the namespace `ProbabilityTheory.InfiniteVariance`.
-/

@[expose] public section

open MeasureTheory Filter Topology Set Complex
open scoped ComplexConjugate

namespace ProbabilityTheory

namespace InfiniteVariance

/-- `φ_f(s) = ∫ e^{i s f} dμ`, the characteristic function of `f` under `μ`. -/
noncomputable def φ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) (s : ℝ) : ℂ :=
  ∫ x, cexp (I * ↑(s * f x)) ∂μ

lemma exp_I_mul_mul_conj (a b : ℝ) :
    cexp (I * ↑a) * conj (cexp (I * ↑b)) = cexp (I * ↑(a - b)) := by
  rw [← exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, conj_I, conj_ofReal]
  push_cast
  ring

/-- For `|t| ≤ 1`, `1 - cos t ≥ t² / 4`. -/
lemma _root_.Real.sq_div_four_le_one_sub_cos {t : ℝ} (ht : |t| ≤ 1) :
    t ^ 2 / 4 ≤ 1 - Real.cos t := by
  have hb := Real.cos_bound ht
  have h2 : t ^ 2 ≤ 1 := by nlinarith [abs_nonneg t, sq_abs t]
  have h4 : |t| ^ 4 ≤ t ^ 2 := by
    rw [show |t| ^ 4 = (t ^ 2) ^ 2 by rw [← sq_abs t]; ring]
    nlinarith [sq_nonneg t]
  have := (abs_le.mp hb).2
  nlinarith

lemma eventually_ofReal_sq_div_four_le (u : ℝ) : ∀ᶠ n : ℕ in atTop,
    ENNReal.ofReal (u ^ 2 / 4) ≤ ENNReal.ofReal (n * (1 - Real.cos (1 / Real.sqrt n * u))) := by
  filter_upwards [eventually_ge_atTop (⌈u ^ 2⌉₊ + 1)] with n hn
  apply ENNReal.ofReal_le_ofReal
  have hn' : u ^ 2 + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (u ^ 2)
    have : ((⌈u ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  have hn0 : (0 : ℝ) < n := by nlinarith [sq_nonneg u]
  have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt hn0.le
  have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
  set t := 1 / Real.sqrt n * u with htdef
  have ht2 : (n : ℝ) * t ^ 2 = u ^ 2 := by
    rw [htdef, mul_pow, div_pow, hs]
    field_simp
  have ht1 : |t| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]
    have : t ^ 2 = u ^ 2 / n := by rw [← ht2]; field_simp
    rw [this, div_le_one hn0]
    linarith
  have := Real.sq_div_four_le_one_sub_cos ht1
  nlinarith

/-- `‖zⁿ‖² ≤ exp (-n (1 - ‖z‖²))` for every complex number `z`. -/
lemma _root_.Complex.norm_pow_sq_le_exp (z : ℂ) (n : ℕ) :
    ‖z ^ n‖ ^ 2 ≤ Real.exp (-(n * (1 - ‖z‖ ^ 2))) := by
  rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
  calc (‖z‖ ^ 2) ^ n ≤ Real.exp (-(1 - ‖z‖ ^ 2)) ^ n :=
        pow_le_pow_left₀ (by positivity) (by linarith [Real.one_sub_le_exp_neg (1 - ‖z‖ ^ 2)]) n
    _ = Real.exp (-(n * (1 - ‖z‖ ^ 2))) := by rw [← Real.exp_nat_mul]; ring_nf

/-- **Fatou's lemma, divergent form.** If `h ≤ liminf gₙ` pointwise and `∫⁻ h = ∞`, then
`∫⁻ gₙ → ∞`. -/
lemma _root_.MeasureTheory.tendsto_lintegral_nhds_top_of_le_liminf {α : Type*}
    [MeasurableSpace α] {ν : Measure α} {g : ℕ → α → ENNReal} (hg : ∀ n, AEMeasurable (g n) ν)
    {h : α → ENNReal} (hh : ∫⁻ z, h z ∂ν = ⊤) (hle : ∀ z, h z ≤ liminf (fun n ↦ g n z) atTop) :
    Tendsto (fun n ↦ ∫⁻ z, g n z ∂ν) atTop (𝓝 ⊤) := by
  have hinf : liminf (fun n ↦ ∫⁻ z, g n z ∂ν) atTop = ⊤ :=
    top_unique (hh ▸ (lintegral_mono hle).trans (lintegral_liminf_le' hg))
  exact tendsto_of_liminf_eq_limsup hinf (top_unique (hinf ▸ liminf_le_limsup))

section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {f : Ω → ℝ} (hf : Measurable f)
include hf

lemma integrable_exp_prod (s : ℝ) :
    Integrable (fun z : Ω × Ω ↦ cexp (I * ↑(s * (f z.1 - f z.2)))) (μ.prod μ) :=
  Integrable.of_bound (by fun_prop : Measurable fun z : Ω × Ω ↦
    cexp (I * ↑(s * (f z.1 - f z.2)))).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ (norm_exp_I_mul_ofReal _).le)

lemma integrable_cos_prod (s : ℝ) :
    Integrable (fun z : Ω × Ω ↦ Real.cos (s * (f z.1 - f z.2))) (μ.prod μ) :=
  Integrable.of_bound (by fun_prop : Measurable fun z : Ω × Ω ↦
    Real.cos (s * (f z.1 - f z.2))).aestronglyMeasurable 1
    (ae_of_all _ fun z ↦ by simpa using Real.abs_cos_le_one _)

lemma norm_sq_φ (s : ℝ) :
    ‖φ μ f s‖ ^ 2 = ∫ z, Real.cos (s * (f z.1 - f z.2)) ∂(μ.prod μ) := by
  have h2 : φ μ f s * conj (φ μ f s) = ∫ z, cexp (I * ↑(s * (f z.1 - f z.2))) ∂(μ.prod μ) := by
    rw [φ, ← integral_conj, ← integral_prod_mul]
    congr 1
    funext z
    rw [exp_I_mul_mul_conj]
    congr 3
    ring
  have h3 : (‖φ μ f s‖ : ℂ) ^ 2 = ∫ z, cexp (I * ↑(s * (f z.1 - f z.2))) ∂(μ.prod μ) := by
    rw [← mul_conj', h2]
  calc ‖φ μ f s‖ ^ 2 = ((‖φ μ f s‖ : ℂ) ^ 2).re := by rw [← ofReal_pow, ofReal_re]
    _ = (∫ z, cexp (I * ↑(s * (f z.1 - f z.2))) ∂(μ.prod μ)).re := by rw [h3]
    _ = ∫ z, (cexp (I * ↑(s * (f z.1 - f z.2)))).re ∂(μ.prod μ) := by
        simpa using (integral_re (integrable_exp_prod hf s)).symm
    _ = ∫ z, Real.cos (s * (f z.1 - f z.2)) ∂(μ.prod μ) := by
        congr 1
        funext z
        rw [mul_comm I]
        exact exp_ofReal_mul_I_re _

lemma one_sub_norm_sq_φ (s : ℝ) :
    1 - ‖φ μ f s‖ ^ 2 = ∫ z, (1 - Real.cos (s * (f z.1 - f z.2))) ∂(μ.prod μ) := by
  rw [integral_sub (integrable_const 1) (integrable_cos_prod hf s), norm_sq_φ hf]
  simp

/-- For `a ≥ 0`, `a (1 - ‖φ_f(s)‖²)` is the lower integral of `a (1 - cos (s (f x - f y)))` over
`Ω × Ω`. -/
lemma ofReal_mul_one_sub_norm_sq_φ {a : ℝ} (ha : 0 ≤ a) (s : ℝ) :
    ENNReal.ofReal (a * (1 - ‖φ μ f s‖ ^ 2)) =
      ∫⁻ z, ENNReal.ofReal (a * (1 - Real.cos (s * (f z.1 - f z.2)))) ∂(μ.prod μ) := by
  rw [one_sub_norm_sq_φ hf, ← integral_const_mul]
  exact ofReal_integral_eq_lintegral_ofReal
    (((integrable_const 1).sub (integrable_cos_prod hf _)).const_mul _)
    (ae_of_all _ fun z ↦ mul_nonneg ha (sub_nonneg.mpr (Real.cos_le_one _)))

lemma lintegral_sq_sub_eq_top_of_not_memLp (h2 : ¬ MemLp f 2 μ) :
    ∫⁻ z, ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / 4) ∂(μ.prod μ) = ⊤ := by
  by_contra hfin
  have hmeas : Measurable fun z : Ω × Ω ↦ ENNReal.ofReal ((f z.1 - f z.2) ^ 2 / 4) := by fun_prop
  rw [lintegral_prod _ hmeas.aemeasurable] at hfin
  obtain ⟨x₀, hx₀⟩ := (ae_lt_top' hmeas.lintegral_prod_right'.aemeasurable hfin).exists
  apply h2
  have hint : Integrable (fun y ↦ (f y - f x₀) ^ 2 / 4) μ := by
    refine ⟨(by fun_prop : Measurable fun y ↦ (f y - f x₀) ^ 2 / 4).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun y ↦ by positivity)]
    have e : ∀ y, (f x₀ - f y) ^ 2 / 4 = (f y - f x₀) ^ 2 / 4 := fun y ↦ by ring
    simpa [e] using hx₀
  have hL2 : MemLp (fun y ↦ f y - f x₀) 2 μ := by
    have hmeas' : Measurable fun y ↦ f y - f x₀ := by fun_prop
    rw [memLp_two_iff_integrable_sq hmeas'.aestronglyMeasurable]
    refine (hint.const_mul 4).congr (ae_of_all _ fun y ↦ ?_)
    simp only
    ring
  have e : f = (fun y ↦ f y - f x₀) + fun _ ↦ f x₀ := by
    funext y
    simp
  rw [e]
  exact hL2.add (memLp_const _)

/-- If `f` is not square integrable, then `n (1 - ‖φ_f(1/√n)‖²) → ∞`: by `norm_sq_φ` this is an
integral over `Ω × Ω`, and Fatou's lemma with `eventually_ofReal_sq_div_four_le` bounds its
`liminf` below by `∬ (f x - f y)² / 4 = ∞`. -/
lemma tendsto_mul_one_sub_norm_sq_φ (h2 : ¬ MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦ n * (1 - ‖φ μ f (1 / Real.sqrt n)‖ ^ 2)) atTop atTop := by
  rw [← ENNReal.tendsto_ofReal_nhds_top]
  refine Tendsto.congr (fun n ↦ (ofReal_mul_one_sub_norm_sq_φ hf (Nat.cast_nonneg n) _).symm) ?_
  exact tendsto_lintegral_nhds_top_of_le_liminf (fun n ↦ by fun_prop)
    (lintegral_sq_sub_eq_top_of_not_memLp hf h2)
    fun z ↦ le_liminf_of_le (by isBoundedDefault) (eventually_ofReal_sq_div_four_le _)

end

/- ### The finite-variance companion -/

/-- If a square integrable `f` has `∫ f² = 0`, then `∫ exp(i f / t) dμ = 1` for every `t`. -/
lemma integral_exp_div_eq_one_of_integral_sq_eq_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} (hf : Integrable (fun x ↦ f x ^ 2) μ)
    (h0 : ∫ x, f x ^ 2 ∂μ = 0) (t : ℝ) : ∫ x, cexp (I * ((f x / t : ℝ) : ℂ)) ∂μ = 1 := by
  have hz : (fun x ↦ f x ^ 2) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hf).mp h0
  rw [integral_congr_ae (g := fun _ ↦ (1 : ℂ))]
  · simp
  · filter_upwards [hz] with x hx
    have : f x = 0 := by simpa using hx
    simp [this]

/-- If `0 < ∫ f²`, then `f / √(∫ f²)` has second moment `1`. -/
lemma integral_div_sqrt_integral_sq_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (h : 0 < ∫ x, f x ^ 2 ∂μ) :
    ∫ x, (f x / Real.sqrt (∫ y, f y ^ 2 ∂μ)) ^ 2 ∂μ = 1 := by
  simp only [div_pow, Real.sq_sqrt h.le]
  rw [integral_div, div_self h.ne']

/-- For `c ≠ 0`, the characteristic function of `f / c` at `s⁻¹ * c` is `∫ exp(i f / s) dμ`. -/
lemma charFun_map_div_apply_inv_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f μ) {c : ℝ} (hc : c ≠ 0) (s : ℝ) :
    charFun (μ.map fun x ↦ f x / c) (s⁻¹ * c) = ∫ x, cexp (I * ((f x / s : ℝ) : ℂ)) ∂μ := by
  rw [charFun_apply_real, integral_map (hf.div_const c) (by fun_prop)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [mul_comm I]
  congr 1
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc
  push_cast
  field_simp

end InfiniteVariance

/-- **Khintchin's theorem** (Problem 126 of the Scottish Book): if a real function `f` on a
probability space is not square integrable, then `(∫ exp(i f / √n) dμ)ⁿ → 0`. In probabilistic
language: a real random variable `X` with infinite second moment has `φ_X(1/√n)ⁿ → 0`. Neither
`∫ f = 0` nor integrability is needed. -/
theorem tendsto_integral_exp_div_sqrt_pow_of_not_memLp {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (f : Ω → ℝ) (hm : AEStronglyMeasurable f μ)
    (h2 : ¬ MemLp f 2 μ) :
    Tendsto (fun n : ℕ ↦ (∫ x, cexp (I * ((f x / Real.sqrt n : ℝ) : ℂ)) ∂μ) ^ n) atTop (𝓝 0) := by
  set g := hm.mk f
  have hg : Measurable g := hm.stronglyMeasurable_mk.measurable
  have hfg : f =ᵐ[μ] g := hm.ae_eq_mk
  have h2' : ¬ MemLp g 2 μ := fun h ↦ h2 (h.ae_eq hfg.symm)
  -- the sequence is `InfiniteVariance.φ μ g (1 / √n) ^ n`
  have hseq : ∀ n : ℕ, (∫ x, cexp (I * ((f x / Real.sqrt n : ℝ) : ℂ)) ∂μ) ^ n =
      InfiniteVariance.φ μ g (1 / Real.sqrt n) ^ n := fun n ↦ by
    rw [InfiniteVariance.φ]
    congr 1
    exact integral_congr_ae (hfg.mono fun x hx ↦ by simp [hx, div_eq_inv_mul])
  simp_rw [hseq]
  have hsq : Tendsto (fun n : ℕ ↦ ‖InfiniteVariance.φ μ g (1 / Real.sqrt n) ^ n‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sq_nonneg _) (fun n ↦ Complex.norm_pow_sq_le_exp _ n)
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp
        (InfiniteVariance.tendsto_mul_one_sub_norm_sq_φ hg h2'))
  exact tendsto_zero_iff_norm_tendsto_zero.2 (by simpa using hsq.sqrt)

/-- The finite-variance companion: if `f ∈ L²` has mean zero and `A = ∫ f²`, then
`(∫ exp(i f / √n) dμ)ⁿ → e^{-A/2}`. This is the characteristic-function step of the central limit
theorem
(`ProbabilityTheory.tendsto_charFun_inv_sqrt_mul_pow`), applied to `f / √A` under any
probability measure; the case `A = 0` is `f = 0` a.e. -/
theorem tendsto_integral_exp_div_sqrt_pow_of_memLp {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (f : Ω → ℝ) (hf : MemLp f 2 μ) (h0 : ∫ x, f x ∂μ = 0) :
    Tendsto (fun n : ℕ ↦ (∫ x, cexp (I * ((f x / Real.sqrt n : ℝ) : ℂ)) ∂μ) ^ n) atTop
      (𝓝 (cexp (-((∫ x, f x ^ 2 ∂μ : ℝ) : ℂ) / 2))) := by
  set A := ∫ x, f x ^ 2 ∂μ with hA
  rcases (integral_nonneg fun x ↦ sq_nonneg _ : 0 ≤ A).eq_or_lt with hA0 | hApos
  · simp_rw [InfiniteVariance.integral_exp_div_eq_one_of_integral_sq_eq_zero hf.integrable_sq
      hA0.symm, one_pow, hA, ← hA0]
    simp
  · have hsA : 0 < Real.sqrt A := Real.sqrt_pos.mpr hApos
    have hX : AEMeasurable (fun x ↦ f x / Real.sqrt A) μ :=
      (hf.aestronglyMeasurable.aemeasurable).div_const _
    have hX0 : μ[fun x ↦ f x / Real.sqrt A] = 0 := by rw [integral_div, h0, zero_div]
    have key := tendsto_charFun_inv_sqrt_mul_pow hX hX0
      (InfiniteVariance.integral_div_sqrt_integral_sq_sq hApos) (Real.sqrt A)
    have hlim : cexp (-((Real.sqrt A : ℝ) : ℂ) ^ 2 / 2) = cexp (-(A : ℂ) / 2) := by
      rw [← ofReal_pow, Real.sq_sqrt hApos.le]
    rw [hlim] at key
    exact key.congr fun n ↦ by
      rw [InfiniteVariance.charFun_map_div_apply_inv_mul hf.aestronglyMeasurable.aemeasurable
        hsA.ne']

end ProbabilityTheory
