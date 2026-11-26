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
import FormalConjectures.ScottishBook.«15_1»

/-!
# Scottish Book Problem 15.1: `L^{1/2}(0, 1)` has trivial dual

Proof of `ScottishBook15_1.scottish_book_15_1.variants.trivial_dual` with Mazur's second example,
the space `E = L^{1/2}(0, 1)` (Mathlib's `Lp ℝ (1/2) μ` for Lebesgue measure `μ` on `(0, 1]`),
with the `F`-norm `‖x‖ = ∫ √|x|`. This is a group norm with `‖t x‖ = √|t| ‖x‖`.

1. `E` is complete: a series with summable `F`-norms converges, because the functions `√|xₙ|`
   have summable `L¹` norms, so `Σ √|xₙ(t)|` is finite and integrable, `Σ xₙ(t)` converges
   absolutely almost everywhere, and `√|Σₖ≥ₙ xₖ| ≤ Σₖ≥ₙ √|xₖ|`.
2. The unit ball is bounded, as for `ℓ^{1/2}`.
3. The dual is trivial (Day's argument): every `x` splits as `x₁ + x₂` with
   `‖x₁‖ = ‖x₂‖ = ‖x‖ / 2` (cut `(0, 1]` at a point given by the intermediate value theorem).
   If `φ x ≠ 0`, one half has `|φ xᵢ| ≥ |φ x| / 2`, so `y = 2 xᵢ` has `|φ y| ≥ |φ x|` and
   `‖y‖ = (√2 / 2) ‖x‖`. Iterating gives vectors tending to `0` on which `|φ| ≥ |φ x|`.
-/

open MeasureTheory Topology Filter
open scoped ENNReal

namespace Funktor.ScottishBook15_1TrivialDual

noncomputable section

lemma sqrt_abs_add_le (a b : ℝ) : √|a + b| ≤ √|a| + √|b| := by
  refine (Real.sqrt_le_sqrt (abs_add_le a b)).trans ?_
  rw [Real.sqrt_le_left (by positivity), add_sq, Real.sq_sqrt (abs_nonneg _),
    Real.sq_sqrt (abs_nonneg _)]
  nlinarith [Real.sqrt_nonneg |a|, Real.sqrt_nonneg |b|]

lemma sum_abs_le_sq {v : ℕ → ℝ} (hv : Summable fun k ↦ √|v k|) (s : Finset ℕ) :
    ∑ k ∈ s, |v k| ≤ (∑' k, √|v k|) ^ 2 :=
  calc ∑ k ∈ s, |v k| = ∑ k ∈ s, √|v k| ^ 2 := by simp [Real.sq_sqrt (abs_nonneg _)]
    _ ≤ (∑ k ∈ s, √|v k|) ^ 2 :=
      Finset.sum_sq_le_sq_sum_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    _ ≤ (∑' k, √|v k|) ^ 2 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _)
        (hv.sum_le_tsum s fun _ _ ↦ Real.sqrt_nonneg _) 2

lemma summable_abs_of_summable_sqrt {v : ℕ → ℝ} (hv : Summable fun k ↦ √|v k|) :
    Summable fun k ↦ |v k| :=
  summable_of_sum_le (fun _ ↦ abs_nonneg _) (sum_abs_le_sq hv)

/-- `√|·|` is countably subadditive. -/
lemma sqrt_abs_tsum_le {v : ℕ → ℝ} (hv : Summable fun k ↦ √|v k|) :
    √|∑' k, v k| ≤ ∑' k, √|v k| := by
  have hs : Summable fun k ↦ ‖v k‖ := by
    simpa only [Real.norm_eq_abs] using summable_abs_of_summable_sqrt hv
  have h1 : |∑' k, v k| ≤ ∑' k, |v k| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs
  have h2 : ∑' k, |v k| ≤ (∑' k, √|v k|) ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ abs_nonneg _) (sum_abs_le_sq hv)
  calc √|∑' k, v k| ≤ √((∑' k, √|v k|) ^ 2) := Real.sqrt_le_sqrt (h1.trans h2)
    _ = _ := Real.sqrt_sq (tsum_nonneg fun _ ↦ Real.sqrt_nonneg _)

/-- A series of integrable functions with summable `L¹` norms converges almost everywhere to an
integrable function (via completeness of `L¹`). -/
lemma integrable_tsum_and_ae_summable {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {F : ℕ → α → ℝ} (hF : ∀ n, Integrable (F n) ν)
    (hs : Summable fun n ↦ ∫ t, ‖F n t‖ ∂ν) :
    Integrable (fun t ↦ ∑' n, F n t) ν ∧ ∀ᵐ t ∂ν, Summable fun n ↦ F n t := by
  set A : ℕ → Lp ℝ 1 ν := fun n ↦ (hF n).toL1 (F n)
  have hA : ∀ n, ‖A n‖ = ∫ t, ‖F n t‖ ∂ν := fun n ↦ L1.norm_of_fun_eq_integral_norm (hF n)
  have hAs : ∑' n, ‖A n‖ₑ ≠ ∞ :=
    tsum_enorm_ne_top_iff_summable_norm.2 (by simpa only [hA] using hs)
  have h1 := Lp.hasSum_coeFn_tsum hAs
  have h2 : ∀ᵐ t ∂ν, ∀ n, A n t = F n t := ae_all_iff.mpr fun n ↦ (hF n).coeFn_toL1
  have h3 : ∀ᵐ t ∂ν, HasSum (fun n ↦ F n t) ((∑' n, A n : Lp ℝ 1 ν) t) := by
    filter_upwards [h1, h2] with t ht ht'
    simpa only [ht'] using ht
  refine ⟨(L1.integrable_coeFn (∑' n, A n)).congr ?_, h3.mono fun t ht ↦ ht.summable⟩
  filter_upwards [h3] with t ht using ht.tsum_eq.symm

/-- Lebesgue measure on `(0, 1]`. -/
abbrev μ : Measure ℝ := volume.restrict (Set.Ioc 0 1)

/-- Mathlib's `L^{1/2}(0, 1)`, as an additive group and real vector space. -/
abbrev L : Type := Lp ℝ (1 / 2 : ℝ≥0∞) μ

/-- The space `L^{1/2}(0, 1)` with its `F`-norm (a type synonym, so that Mathlib's `p`-norm
structure on `Lp`, meant for `p ≥ 1`, does not interfere). -/
def E : Type := L

instance : AddCommGroup E := inferInstanceAs (AddCommGroup L)

instance : Module ℝ E := inferInstanceAs (Module ℝ L)

/-- `x` as an element of `L`. -/
def E.toL (x : E) : L := x

/-- A representative of `x`. -/
def E.f (x : E) : ℝ → ℝ := x.toL

/-- The element of `E` given by an element of `L`. -/
def toE (x : L) : E := x

lemma toE_f (x : L) : (toE x).f = x := rfl

lemma f_add (x y : E) : (x + y).f =ᵐ[μ] x.f + y.f := Lp.coeFn_add x.toL y.toL

lemma f_sub (x y : E) : (x - y).f =ᵐ[μ] x.f - y.f := Lp.coeFn_sub x.toL y.toL

lemma f_neg (x : E) : (-x).f =ᵐ[μ] -x.f := Lp.coeFn_neg x.toL

lemma f_zero : (0 : E).f =ᵐ[μ] 0 := Lp.coeFn_zero ℝ (1 / 2 : ℝ≥0∞) μ

lemma f_smul (c : ℝ) (x : E) : (c • x).f =ᵐ[μ] c • x.f := Lp.coeFn_smul c x.toL

lemma f_sum (v : ℕ → E) (s : Finset ℕ) :
    (∑ k ∈ s, v k).f =ᵐ[μ] fun t ↦ ∑ k ∈ s, (v k).f t := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact f_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [f_add (v a) (∑ k ∈ s, v k), ih] with t h1 h2
    rw [h1, Pi.add_apply, h2, Finset.sum_insert ha]

lemma aestronglyMeasurable_f (x : E) : AEStronglyMeasurable x.f μ :=
  Lp.aestronglyMeasurable x.toL

lemma memLp_iff {g : ℝ → ℝ} (hg : AEStronglyMeasurable g μ) :
    MemLp g (1 / 2) μ ↔ Integrable (fun t ↦ √|g t|) μ := by
  rw [← memLp_norm_rpow_iff hg (q := 1 / 2) (by simp) (by simp),
    ENNReal.div_self (by simp) (by simp), memLp_one_iff_integrable]
  have : (1 / 2 : ℝ≥0∞).toReal = 1 / 2 := by simp
  simp only [this, Real.norm_eq_abs, ← Real.sqrt_eq_rpow]

lemma memLp_f (x : E) : MemLp x.f (1 / 2) μ := Lp.memLp x.toL

lemma integrable_sqrt (x : E) : Integrable (fun t ↦ √|x.f t|) μ :=
  (memLp_iff (aestronglyMeasurable_f x)).mp (memLp_f x)

/-- The `F`-norm `∫ √|x|`. -/
def N (x : E) : ℝ := ∫ t, √|x.f t| ∂μ

lemma N_nonneg (x : E) : 0 ≤ N x := integral_nonneg fun _ ↦ Real.sqrt_nonneg _

lemma N_congr {x : E} {g : ℝ → ℝ} (h : x.f =ᵐ[μ] g) : N x = ∫ t, √|g t| ∂μ :=
  integral_congr_ae (h.mono fun t ht ↦ by simp only [ht])

lemma N_zero : N 0 = 0 := by
  rw [N_congr f_zero]
  simp

lemma N_add_le (x y : E) : N (x + y) ≤ N x + N y := by
  rw [N_congr (f_add x y), N, N, ← integral_add (integrable_sqrt x) (integrable_sqrt y)]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    ((integrable_sqrt x).add (integrable_sqrt y)) (Eventually.of_forall fun t ↦ ?_)
  exact sqrt_abs_add_le _ _

lemma N_neg (x : E) : N (-x) = N x := by
  rw [N_congr (f_neg x), N]
  simp

lemma N_smul (c : ℝ) (x : E) : N (c • x) = √|c| * N x := by
  rw [N_congr (f_smul c x), N, ← integral_const_mul]
  congr 1
  funext t
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, Real.sqrt_mul (abs_nonneg _)]

lemma eq_zero_of_N_eq_zero {x : E} (hx : N x = 0) : x = 0 := by
  have h := (integral_eq_zero_iff_of_nonneg (fun t ↦ Real.sqrt_nonneg _)
    (integrable_sqrt x)).mp hx
  refine Lp.eq_zero_iff_ae_eq_zero.mpr (h.mono fun t ht ↦ ?_)
  exact (by simpa using ht : x.f t = 0)

/-- The `F`-norm as a group norm. -/
def fnorm : AddGroupNorm E where
  toFun := N
  map_zero' := N_zero
  add_le' := N_add_le
  neg' := N_neg
  eq_zero_of_map_eq_zero' _ := eq_zero_of_N_eq_zero

instance : NormedAddCommGroup E := fnorm.toNormedAddCommGroup

lemma norm_def (x : E) : ‖x‖ = N x := rfl

lemma norm_smul' (t : ℝ) (x : E) : ‖t • x‖ = √|t| * ‖x‖ := N_smul t x

instance : ContinuousSMul ℝ E := by
  refine .of_nhds_zero ?_ (fun x ↦ ?_) (fun a ↦ ?_) <;>
    rw [tendsto_zero_iff_norm_tendsto_zero] <;> simp only [norm_smul']
  · rw [← nhds_prod_eq]
    exact (by fun_prop : Continuous fun p : ℝ × E ↦ √|p.1| * ‖p.2‖).tendsto' 0 0 (by simp)
  · exact (by fun_prop : Continuous fun a : ℝ ↦ √|a| * ‖x‖).tendsto' 0 0 (by simp)
  · exact (by fun_prop : Continuous fun m : E ↦ √|a| * ‖m‖).tendsto' 0 0 (by simp)

instance : CompleteSpace E := by
  refine NormedAddCommGroup.completeSpace_of_summable_imp_tendsto fun u hu ↦ ?_
  set a : ℕ → ℝ → ℝ := fun n t ↦ √|(u n).f t|
  have ha : ∀ n, Integrable (a n) μ := fun n ↦ integrable_sqrt (u n)
  have hnorm : ∀ n, ∫ t, ‖a n t‖ ∂μ = ‖u n‖ := fun n ↦ by
    simp only [a, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    rfl
  have hint : ∀ m, Summable fun n ↦ ∫ t, ‖a (n + m) t‖ ∂μ := fun m ↦ by
    simpa only [hnorm] using (summable_nat_add_iff m).mpr hu
  have hsum : ∀ᵐ t ∂μ, Summable fun n ↦ a n t :=
    (integrable_tsum_and_ae_summable ha (by simpa only [hnorm] using hu)).2
  -- the pointwise sum
  set g : ℝ → ℝ := fun t ↦ ∑' n, (u n).f t
  have hgsum : ∀ᵐ t ∂μ, Summable fun n ↦ (u n).f t :=
    hsum.mono fun t ht ↦ (summable_abs_of_summable_sqrt ht).of_abs
  have hS : ∀ᵐ t ∂μ, ∀ n, (∑ k ∈ Finset.range n, u k).f t = ∑ k ∈ Finset.range n, (u k).f t :=
    ae_all_iff.mpr fun n ↦ f_sum u _
  have hgm : AEStronglyMeasurable g μ := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun n t ↦ ∑ k ∈ Finset.range n, (u k).f t)
      (fun n ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ aestronglyMeasurable_f (u k)) ?_
    filter_upwards [hgsum] with t ht using ht.hasSum.tendsto_sum_nat
  -- the tails
  have htail : ∀ m, ∀ᵐ t ∂μ, √|g t - ∑ k ∈ Finset.range m, (u k).f t| ≤
      ∑' n, a (n + m) t := fun m ↦ by
    filter_upwards [hgsum, hsum] with t ht ht'
    show √|∑' n, (u n).f t - _| ≤ _
    rw [← ht.sum_add_tsum_nat_add m, add_sub_cancel_left]
    exact sqrt_abs_tsum_le ((summable_nat_add_iff m).mpr ht')
  have htailint : ∀ m, Integrable (fun t ↦ ∑' n, a (n + m) t) μ := fun m ↦
    (integrable_tsum_and_ae_summable (fun n ↦ ha (n + m)) (hint m)).1
  have htailN : ∀ m, ∫ t, ∑' n, a (n + m) t ∂μ = ∑' n, ‖u (n + m)‖ := fun m ↦ by
    rw [← integral_tsum_of_summable_integral_norm (fun n ↦ ha (n + m)) (hint m)]
    exact tsum_congr fun n ↦ by
      rw [← hnorm]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp [a, abs_of_nonneg (Real.sqrt_nonneg _)])
  have hgmem : MemLp g (1 / 2) μ := by
    refine (memLp_iff hgm).mpr ?_
    have h0 : ∀ᵐ t ∂μ, √|g t| ≤ ∑' n, a (n + 0) t := by
      simpa using htail 0
    refine (htailint 0).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hgm.norm) ?_
    filter_upwards [h0] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact ht
  refine ⟨toE (hgmem.toLp g), ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
    (tendsto_sum_nat_add fun n ↦ ‖u n‖)
  rw [← htailN m, norm_def]
  have hf : (∑ k ∈ Finset.range m, u k - toE (hgmem.toLp g)).f =ᵐ[μ]
      fun t ↦ ∑ k ∈ Finset.range m, (u k).f t - g t := by
    filter_upwards [f_sub (∑ k ∈ Finset.range m, u k) (toE (hgmem.toLp g)), hS,
      hgmem.coeFn_toLp] with t h1 h2 h3
    rw [h1, Pi.sub_apply, h2 m, toE_f, h3]
  rw [N_congr hf]
  refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)
    (htailint m) ?_
  filter_upwards [htail m] with t ht
  rwa [abs_sub_comm]

lemma isVonNBounded_ball : Bornology.IsVonNBounded ℝ (Metric.ball (0 : E) 1) := by
  refine Metric.nhds_basis_ball.isVonNBounded_iff.mpr fun δ hδ ↦
    absorbs_iff_norm.mpr ⟨1 / δ ^ 2, fun c hc x hx ↦ ?_⟩
  rw [Real.norm_eq_abs, div_le_iff₀ (by positivity)] at hc
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  refine ⟨c⁻¹ • x, ?_, smul_inv_smul₀ hc0 x⟩
  rw [mem_ball_zero_iff] at hx ⊢
  have h1 : 1 ≤ √|c| * δ := by
    rw [← Real.sqrt_sq hδ.le, ← Real.sqrt_mul (abs_nonneg _)]
    exact Real.one_le_sqrt.mpr hc
  rw [norm_smul', abs_inv, Real.sqrt_inv, inv_mul_lt_iff₀ (by positivity)]
  nlinarith [Real.sqrt_nonneg |c|]

/-- The constant function `1`. -/
def constOne : E := toE ((memLp_const (1 : ℝ)).toLp _)

lemma norm_constOne : ‖constOne‖ = 1 := by
  rw [norm_def, N_congr (x := constOne) (memLp_const (1 : ℝ)).coeFn_toLp]
  simp

instance : Nontrivial E :=
  ⟨⟨constOne, 0, fun h ↦ by simpa [h] using norm_constOne⟩⟩

/-- Every `x` splits into two halves of equal `F`-norm. -/
lemma exists_split (x : E) : ∃ x₁ x₂ : E, x₁ + x₂ = x ∧ ‖x₁‖ = ‖x‖ / 2 ∧ ‖x₂‖ = ‖x‖ / 2 := by
  set h : ℝ → ℝ := (Set.Ioc 0 1).indicator fun t ↦ √|x.f t|
  have hh : Integrable h volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrable_sqrt x)
  set F : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, h t
  have hF : Continuous F :=
    intervalIntegral.continuous_primitive (fun _ _ ↦ hh.intervalIntegrable) 0
  -- `F s` is the integral of `√|x|` over `(0, s]`, for `s ≤ 1`
  have hFs : ∀ s ∈ Set.Icc (0 : ℝ) 1, F s = ∫ t in Set.Ioc 0 s, √|x.f t| ∂μ := by
    intro s hs
    simp only [F, intervalIntegral.integral_of_le hs.1, h]
    rw [setIntegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc]
  have hF1 : F 1 = ‖x‖ := by
    rw [hFs 1 ⟨zero_le_one, le_rfl⟩, Measure.restrict_restrict measurableSet_Ioc,
      Set.inter_self]
    rfl
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  obtain ⟨s, hs, hFs'⟩ : ‖x‖ / 2 ∈ F '' Set.Icc 0 1 :=
    intermediate_value_Icc zero_le_one hF.continuousOn
      ⟨by rw [hF0]; positivity, by rw [hF1]; linarith [norm_nonneg x]⟩
  set A : Set ℝ := Set.Ioc 0 s
  have hA : MeasurableSet A := measurableSet_Ioc
  set x₁ : E := toE (((memLp_f x).indicator hA).toLp _)
  have hx₁ : x₁.f =ᵐ[μ] A.indicator x.f := ((memLp_f x).indicator hA).coeFn_toLp
  have hsqrt : ∀ (B : Set ℝ), (fun t ↦ √|B.indicator x.f t|) = B.indicator fun t ↦ √|x.f t| := by
    intro B
    funext t
    by_cases ht : t ∈ B <;> simp [ht]
  have hN₁ : ‖x₁‖ = ‖x‖ / 2 := by
    rw [norm_def, N_congr hx₁, hsqrt, integral_indicator hA, ← hFs s hs, hFs']
  refine ⟨x₁, x - x₁, add_sub_cancel x₁ x, hN₁, ?_⟩
  have hx₂ : (x - x₁).f =ᵐ[μ] Aᶜ.indicator x.f := by
    filter_upwards [f_sub x x₁, hx₁] with t h1 h2
    rw [h1, Pi.sub_apply, h2]
    by_cases ht : t ∈ A <;> simp [ht]
  have hsplit := integral_add_compl hA (integrable_sqrt x)
  rw [norm_def, N_congr hx₁, hsqrt, integral_indicator hA] at hN₁
  rw [norm_def, N_congr hx₂, hsqrt, integral_indicator hA.compl]
  have hx : ‖x‖ = ∫ t, √|x.f t| ∂μ := rfl
  linarith

/-- Day's halving step: from `x` we get `y` with `|φ x| ≤ |φ y|` and `‖y‖ = (√2 / 2) ‖x‖`. -/
lemma exists_halving (φ : E →L[ℝ] ℝ) (x : E) :
    ∃ y : E, |φ x| ≤ |φ y| ∧ ‖y‖ = √2 / 2 * ‖x‖ := by
  obtain ⟨x₁, x₂, hx, h₁, h₂⟩ := exists_split x
  have hle : |φ x| ≤ |φ x₁| + |φ x₂| := by
    rw [← hx, map_add]
    exact abs_add_le _ _
  have h2 : |(2 : ℝ)| = 2 := abs_two
  have key : ∀ z : E, ‖z‖ = ‖x‖ / 2 → |φ x| / 2 ≤ |φ z| →
      ∃ y : E, |φ x| ≤ |φ y| ∧ ‖y‖ = √2 / 2 * ‖x‖ := fun z hz hφ ↦
    ⟨(2 : ℝ) • z, by rw [map_smul, smul_eq_mul, abs_mul, h2]; linarith, by
      rw [norm_smul', h2, hz]; ring⟩
  by_cases h : |φ x| / 2 ≤ |φ x₁|
  · exact key x₁ h₁ h
  · exact key x₂ h₂ (by linarith)

lemma dual_eq_zero (φ : E →L[ℝ] ℝ) : φ = 0 := by
  ext x
  by_contra hx
  change ¬ φ x = 0 at hx
  have hpos : 0 < |φ x| := abs_pos.mpr hx
  have hiter : ∀ n : ℕ, ∃ y : E, |φ x| ≤ |φ y| ∧ ‖y‖ = (√2 / 2) ^ n * ‖x‖ := by
    intro n
    induction n with
    | zero => exact ⟨x, le_rfl, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy, hny⟩ := ih
      obtain ⟨z, hz, hnz⟩ := exists_halving φ y
      exact ⟨z, hy.trans hz, by rw [hnz, hny, pow_succ]; ring⟩
  choose y hy hny using hiter
  have hc : √2 / 2 < 1 := by
    rw [div_lt_one two_pos, Real.sqrt_lt' two_pos]
    norm_num
  have hlim : Tendsto y atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [hny]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hc).mul_const ‖x‖
  have := ((φ.continuous.tendsto 0).comp hlim).abs
  rw [map_zero, abs_zero] at this
  exact hpos.not_ge (ge_of_tendsto' this fun n ↦ hy n)

/-- Scottish Book Problem 15.1, variant: `L^{1/2}(0, 1)` is a complete metrizable space with a
bounded ball whose continuous dual is trivial. -/
theorem scottish_book_15_1_trivial_dual :
    type_of% _root_.ScottishBook15_1.scottish_book_15_1.variants.trivial_dual :=
  ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos, isVonNBounded_ball⟩,
    inferInstance, dual_eq_zero⟩

example : type_of% scottish_book_15_1_trivial_dual =
    type_of% _root_.ScottishBook15_1.scottish_book_15_1.variants.trivial_dual := rfl

end

end Funktor.ScottishBook15_1TrivialDual
