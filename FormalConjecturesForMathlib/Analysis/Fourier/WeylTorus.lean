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

public import FormalConjecturesForMathlib.Analysis.Fourier.AddCircleShift
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.UrysohnsLemma
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weyl's equidistribution criterion on the two-torus

On the torus `𝕋 × 𝕋`, `𝕋 = ℝ/ℤ`, with the Haar probability measure `μ2`:

* `TorusWeyl.tendsto_avg`: if `chi k w ≠ 1` for every nontrivial character `chi k`, the Cesàro
  averages of every continuous function along the orbit `c + n • w` converge to its integral
  (characters by geometric sums, the span of the characters is a dense star subalgebra by the
  Stone–Weierstrass theorem, `TorusWeyl.closure_charAlg`; the good functions are closed under
  `0`, sums and scalar multiples, `TorusWeyl.zero_mem_good`, `TorusWeyl.add_mem_good`,
  `TorusWeyl.smul_mem_good`, and form a closed set).
* `TorusWeyl.tendsto_freq`: under the same hypothesis, for every set `S` whose boundary
  `closure S \ interior S` is null, the frequency of `n < N` with `c + n • w ∈ S` tends to `μ2 S`.

The last step holds in general: on a normal space with a finite weakly regular measure `μ`,

* `MeasureTheory.exists_continuous_le_indicator_lt_integral` and
  `MeasureTheory.exists_continuous_indicator_le_integral_lt`: the indicator of `S` is squeezed
  between continuous functions whose integrals approach `μ (interior S)` and `μ (closure S)`
  (Urysohn's lemma and the regularity of `μ`);
* `MeasureTheory.tendsto_card_filter_div_of_tendsto_avg`: if the Cesàro averages of every
  continuous function along `u` converge to its integral, then the visit frequencies of `u` to
  every set with null frontier converge to its measure.

The estimate for one character, `TorusWeyl.tendsto_avg_chi`, uses `norm_geom_sum_le_of_norm_le_one`
(a geometric sum with ratio `r ≠ 1`, `‖r‖ ≤ 1`, is bounded by `2 / ‖r - 1‖`),
`tendsto_inv_natCast_mul_of_norm_le` (a bounded sequence divided by `N` tends to `0`) and
`TorusWeyl.tendsto_avg_of_forall_eq_one` (the trivial character).

Used for Problem 152 of the Scottish Book (lattice points in a moving disc).
-/

@[expose] public section

open MeasureTheory Filter Topology AddCircle

noncomputable section

/- ### Urysohn sandwiches for sets with null frontier -/

namespace MeasureTheory

open Classical in
/-- The frequency of visits of `u` to `S` before time `N` is the Cesàro average of the indicator
of `S` along `u`. -/
lemma card_filter_div_eq_inv_mul_sum_indicator {X : Type*} (u : ℕ → X) (S : Set X) (N : ℕ) :
    (((Finset.range N).filter fun n ↦ u n ∈ S).card : ℝ) / N =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, S.indicator 1 (u n) := by
  rw [Finset.card_filter, Nat.cast_sum, div_eq_inv_mul]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hn : u n ∈ S <;> simp [hn]

section NullFrontier

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ]

/-- A continuous function with values in `[0, 1]` is integrable for a finite measure. -/
lemma integrable_of_forall_mem_Icc_zero_one (g : C(X, ℝ)) (hg : ∀ x, g x ∈ Set.Icc (0 : ℝ) 1) :
    Integrable g μ :=
  (integrable_const (1 : ℝ)).mono' g.continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith [(hg x).1], (hg x).2⟩)

variable [NormalSpace X] [μ.WeaklyRegular]

/-- **Inner Urysohn approximation.** Below the indicator of `S` there is a continuous function
whose integral exceeds any `r < μ.real (interior S)`. -/
theorem exists_continuous_le_indicator_lt_integral (S : Set X) {r : ℝ}
    (hr : r < μ.real (interior S)) :
    ∃ g : C(X, ℝ), (∀ x, g x ≤ S.indicator 1 x) ∧ r < ∫ x, g x ∂μ := by
  rcases lt_or_ge r 0 with hr0 | hr0
  · exact ⟨0, fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, by simpa using hr0⟩
  have hlt : ENNReal.ofReal r < μ (interior S) :=
    (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).2 hr
  obtain ⟨K, hKS, hKc, hKμ⟩ := isOpen_interior.exists_lt_isClosed hlt
  obtain ⟨g, hg0, hg1, hg01⟩ := exists_continuous_zero_one_of_isClosed
    isOpen_interior.isClosed_compl hKc (disjoint_compl_left_iff.2 hKS)
  refine ⟨g, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ interior S
    · rw [Set.indicator_of_mem (interior_subset hx)]; exact (hg01 x).2
    · rw [hg0 hx]; exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
  calc r < μ.real K := (ENNReal.ofReal_lt_iff_lt_toReal hr0 (measure_ne_top _ _)).1 hKμ
    _ ≤ ∫ x, g x ∂μ := by
      rw [← integral_indicator_one hKc.measurableSet]
      refine integral_mono ((integrable_const 1).indicator hKc.measurableSet)
        (integrable_of_forall_mem_Icc_zero_one g hg01) fun x ↦ ?_
      by_cases hx : x ∈ K
      · rw [Set.indicator_of_mem hx, hg1 hx]
      · rw [Set.indicator_of_notMem hx]; exact (hg01 x).1

/-- **Outer Urysohn approximation.** Above the indicator of `S` there is a continuous function
whose integral is below any `r > μ.real (closure S)`. -/
theorem exists_continuous_indicator_le_integral_lt (S : Set X) {r : ℝ}
    (hr : μ.real (closure S) < r) :
    ∃ h : C(X, ℝ), (∀ x, S.indicator 1 x ≤ h x) ∧ ∫ x, h x ∂μ < r := by
  have hlt : μ (closure S) < ENNReal.ofReal r := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    exact ENNReal.ofReal_lt_ofReal_iff'.2 ⟨hr, measureReal_nonneg.trans_lt hr⟩
  obtain ⟨U, hUS, hUo, hUμ⟩ := (closure S).exists_isOpen_lt_of_lt _ hlt
  obtain ⟨h, hh0, hh1, hh01⟩ := exists_continuous_zero_one_of_isClosed
    hUo.isClosed_compl isClosed_closure (disjoint_compl_left_iff.2 hUS)
  refine ⟨h, fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx, hh1 (subset_closure hx)]
    · rw [Set.indicator_of_notMem hx]; exact (hh01 x).1
  calc ∫ x, h x ∂μ ≤ μ.real U := by
        rw [← integral_indicator_one hUo.measurableSet]
        refine integral_mono (integrable_of_forall_mem_Icc_zero_one h hh01)
          ((integrable_const 1).indicator hUo.measurableSet) fun x ↦ ?_
        by_cases hx : x ∈ U
        · rw [Set.indicator_of_mem hx]; exact (hh01 x).2
        · simp [Set.indicator_of_notMem hx, hh0 hx]
    _ < r := ENNReal.toReal_lt_of_lt_ofReal hUμ

open Classical in
/-- **Equidistribution on sets with null frontier.** If the Cesàro averages of every continuous
real function along `u` converge to its integral, then for every set `S` with `μ (frontier S) = 0`
the frequency of visits of `u` to `S` converges to `μ.real S`. -/
theorem tendsto_card_filter_div_of_tendsto_avg (u : ℕ → X)
    (hu : ∀ f : C(X, ℝ), Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, f (u n))
      atTop (𝓝 (∫ x, f x ∂μ)))
    {S : Set X} (hS : μ (frontier S) = 0) :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦ u n ∈ S).card : ℝ) / N) atTop
      (𝓝 (μ.real S)) := by
  simp_rw [card_filter_div_eq_inv_mul_sum_indicator]
  rw [tendsto_order]
  refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · rw [measureReal_def, ← measure_interior_of_null_frontier hS, ← measureReal_def] at ha
    obtain ⟨g, hg, hga⟩ := exists_continuous_le_indicator_lt_integral S ha
    filter_upwards [(hu g).eventually (lt_mem_nhds hga)] with N hN
    exact hN.trans_le (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hg _)
      (by positivity))
  · rw [measureReal_def, ← measure_closure_of_null_frontier hS, ← measureReal_def] at hb
    obtain ⟨h, hh, hhb⟩ := exists_continuous_indicator_le_integral_lt S hb
    filter_upwards [(hu h).eventually (gt_mem_nhds hhb)] with N hN
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ ↦ hh _)
      (by positivity)).trans_lt hN

end NullFrontier

end MeasureTheory


/- ### Bounded partial sums -/

/-- A geometric sum with ratio `r ≠ 1` of norm at most `1` is bounded by `2 / ‖r - 1‖`. -/
lemma norm_geom_sum_le_of_norm_le_one {𝕜 : Type*} [NormedDivisionRing 𝕜] {r : 𝕜} (hr : ‖r‖ ≤ 1)
    (hr1 : r ≠ 1) (N : ℕ) : ‖∑ n ∈ Finset.range N, r ^ n‖ ≤ 2 / ‖r - 1‖ := by
  rw [geom_sum_eq hr1, norm_div]
  gcongr
  calc ‖r ^ N - 1‖ ≤ ‖r ^ N‖ + ‖(1 : 𝕜)‖ := norm_sub_le _ _
    _ ≤ 2 := by rw [norm_pow, norm_one]; linarith [pow_le_one₀ (n := N) (norm_nonneg r) hr]

/-- If the sequence `s` is bounded, then `s N / N → 0`. -/
lemma tendsto_inv_natCast_mul_of_norm_le {𝕜 : Type*} [RCLike 𝕜] {s : ℕ → 𝕜} {C : ℝ}
    (h : ∀ N, ‖s N‖ ≤ C) : Tendsto (fun N : ℕ ↦ (N : 𝕜)⁻¹ * s N) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun N ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_const_div_atTop_nhds_zero_nat C)
  rw [norm_mul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (h N) (by positivity)

namespace TorusWeyl

/-- The circle `ℝ/ℤ`. -/
abbrev 𝕋 := AddCircle (1 : ℝ)

/-- Haar probability measure on the 2-torus. -/
def μ2 : Measure (𝕋 × 𝕋) := haarAddCircle.prod haarAddCircle

instance : IsProbabilityMeasure μ2 := by unfold μ2; infer_instance

instance : μ2.WeaklyRegular := by unfold μ2; infer_instance

/-- `∫ fourier n = [n = 0]`. -/
lemma integral_fourier (n : ℤ) :
    ∫ x : 𝕋, fourier n x ∂haarAddCircle = if n = 0 then 1 else 0 := by
  split_ifs with hn
  · subst hn; simp
  · set I := ∫ x : 𝕋, fourier n x ∂haarAddCircle
    set a : 𝕋 := ((1 / (2 * n) : ℝ) : 𝕋)
    have ha : fourier n a = -1 := by
      rw [fourier_coe_apply]
      have : 2 * ↑Real.pi * Complex.I * ↑n * ↑(1 / (2 * (n : ℝ))) / ((1 : ℝ) : ℂ) =
          Real.pi * Complex.I := by
        push_cast; field_simp
      rw [this, Complex.exp_pi_mul_I]
    have h := integral_add_right_eq_self (μ := haarAddCircle) (fun x ↦ fourier n x) a
    simp only [fourier_add_apply, ha, mul_neg, mul_one, integral_neg] at h
    -- h : -I = I
    have : (2 : ℂ) * I = 0 := by linear_combination -h
    simpa using this

/-- The characters of the torus. -/
def chi (k : ℤ × ℤ) : C(𝕋 × 𝕋, ℂ) :=
  ⟨fun x ↦ fourier k.1 x.1 * fourier k.2 x.2, by fun_prop⟩

lemma chi_apply (k : ℤ × ℤ) (x : 𝕋 × 𝕋) : chi k x = fourier k.1 x.1 * fourier k.2 x.2 := rfl

lemma integral_chi (k : ℤ × ℤ) : ∫ x, chi k x ∂μ2 = if k = 0 then 1 else 0 := by
  simp only [chi_apply, μ2]
  rw [integral_prod_mul (fun x : 𝕋 ↦ fourier k.1 x) (fun y : 𝕋 ↦ fourier k.2 y),
    integral_fourier, integral_fourier]
  obtain ⟨k1, k2⟩ := k
  by_cases h1 : k1 = 0 <;> by_cases h2 : k2 = 0 <;> simp [h1, h2, Prod.ext_iff]

lemma chi_add (k : ℤ × ℤ) (x y : 𝕋 × 𝕋) : chi k (x + y) = chi k x * chi k y := by
  simp only [chi_apply, Prod.fst_add, Prod.snd_add, fourier_add_apply]; ring

lemma chi_nsmul (k : ℤ × ℤ) (n : ℕ) (x : 𝕋 × 𝕋) : chi k (n • x) = chi k x ^ n := by
  induction n with
  | zero => simp [chi_apply]
  | succ n ih => rw [succ_nsmul, chi_add, ih, pow_succ]

lemma norm_chi (k : ℤ × ℤ) (x : 𝕋 × 𝕋) : ‖chi k x‖ = 1 := by
  simp [chi_apply, fourier_apply, Circle.norm_coe]

/-- Cesàro averages along a sequence. -/
def avg (u : ℕ → 𝕋 × 𝕋) (f : 𝕋 × 𝕋 → ℂ) (N : ℕ) : ℂ :=
  (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (u n)

/-- The Cesàro averages of a function equal to `1` tend to `1`. -/
lemma tendsto_avg_of_forall_eq_one (u : ℕ → 𝕋 × 𝕋) {f : 𝕋 × 𝕋 → ℂ} (hf : ∀ x, f x = 1) :
    Tendsto (avg u f) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp only [avg, hf, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [inv_mul_cancel₀ (by exact_mod_cast (show N ≠ 0 by omega))]

/-- Weyl's estimate for one character. -/
lemma tendsto_avg_chi (c w : 𝕋 × 𝕋) (k : ℤ × ℤ) (hk : k ≠ 0 → chi k w ≠ 1) :
    Tendsto (avg (fun n ↦ c + n • w) (chi k)) atTop (𝓝 (∫ x, chi k x ∂μ2)) := by
  rw [integral_chi]
  split_ifs with h0
  · subst h0
    exact tendsto_avg_of_forall_eq_one _ fun x ↦ by simp [chi_apply]
  · refine tendsto_inv_natCast_mul_of_norm_le (C := 2 / ‖chi k w - 1‖) fun N ↦ ?_
    have hterm : ∀ n : ℕ, chi k (c + n • w) = chi k c * chi k w ^ n := fun n ↦ by
      rw [chi_add, chi_nsmul]
    simp_rw [hterm, ← Finset.mul_sum, norm_mul, norm_chi, one_mul]
    exact norm_geom_sum_le_of_norm_le_one (norm_chi k w).le (hk h0) N

lemma chi_mul (k l : ℤ × ℤ) : chi k * chi l = chi (k + l) := by
  ext x
  simp only [ContinuousMap.mul_apply, chi_apply, Prod.fst_add, Prod.snd_add, fourier_add]
  ring

lemma star_chi (k : ℤ × ℤ) : star (chi k) = chi (-k) := by
  ext x
  simp only [ContinuousMap.star_apply, chi_apply, Prod.fst_neg, Prod.snd_neg, star_mul',
    fourier_neg]
  rfl

lemma chi_zero : chi 0 = 1 := by ext x; simp [chi_apply]

/-- The span of the characters, as a star subalgebra. -/
def charAlg : StarSubalgebra ℂ C(𝕋 × 𝕋, ℂ) where
  carrier := Submodule.span ℂ (Set.range chi)
  mul_mem' {a b} ha hb := by
    have h := Submodule.mul_mem_mul ha hb
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨_, ⟨k, rfl⟩, _, ⟨l, rfl⟩, rfl⟩
    exact ⟨k + l, (chi_mul k l).symm⟩
  add_mem' := Submodule.add_mem _
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one, ← chi_zero]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {a} ha := by
    induction ha using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; rw [star_chi]; exact Submodule.subset_span ⟨-k, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => rw [star_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

lemma fourier_one_injective : Function.Injective (fun x : 𝕋 ↦ fourier 1 x) := by
  intro x y h
  simp only [fourier_apply, one_smul] at h
  exact injective_toCircle one_ne_zero (Circle.coe_inj.1 h)

lemma charAlg_separatesPoints : charAlg.SeparatesPoints := by
  intro x y hxy
  by_cases h1 : x.1 = y.1
  · have h2 : x.2 ≠ y.2 := fun h ↦ hxy (Prod.ext h1 h)
    refine ⟨_, ⟨chi (0, 1), Submodule.subset_span ⟨(0, 1), rfl⟩, rfl⟩, ?_⟩
    simp only [chi_apply, fourier_zero, one_mul]
    exact fun h ↦ h2 (fourier_one_injective h)
  · refine ⟨_, ⟨chi (1, 0), Submodule.subset_span ⟨(1, 0), rfl⟩, rfl⟩, ?_⟩
    simp only [chi_apply, fourier_zero, mul_one]
    exact fun h ↦ h1 (fourier_one_injective h)

lemma integrable_cm (f : C(𝕋 × 𝕋, ℂ)) : Integrable f μ2 :=
  f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Continuous functions whose averages along `u` converge to their integral. -/
def good (u : ℕ → 𝕋 × 𝕋) : Set C(𝕋 × 𝕋, ℂ) :=
  {f | Tendsto (avg u f) atTop (𝓝 (∫ x, f x ∂μ2))}

lemma norm_avg_sub_le (u : ℕ → 𝕋 × 𝕋) (f g : C(𝕋 × 𝕋, ℂ)) (N : ℕ) :
    ‖avg u f N - avg u g N‖ ≤ ‖f - g‖ := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [avg]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [avg, avg, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  rw [inv_mul_le_iff₀ hN']
  refine (norm_sum_le _ _).trans ?_
  calc ∑ n ∈ Finset.range N, ‖f (u n) - g (u n)‖ ≤ ∑ n ∈ Finset.range N, ‖f - g‖ :=
        Finset.sum_le_sum fun n _ ↦ by
          rw [← ContinuousMap.sub_apply]; exact ContinuousMap.norm_coe_le_norm _ _
    _ = N * ‖f - g‖ := by simp

lemma norm_integral_sub_le (f g : C(𝕋 × 𝕋, ℂ)) :
    ‖∫ x, f x ∂μ2 - ∫ x, g x ∂μ2‖ ≤ ‖f - g‖ := by
  rw [← integral_sub (integrable_cm f) (integrable_cm g)]
  refine (norm_integral_le_of_norm_le_const (C := ‖f - g‖)
    (Eventually.of_forall fun x ↦ ?_)).trans ?_
  · rw [← ContinuousMap.sub_apply]; exact ContinuousMap.norm_coe_le_norm _ _
  · simp

lemma isClosed_good (u : ℕ → 𝕋 × 𝕋) : IsClosed (good u) := by
  refine isClosed_iff_clusterPt.2 fun f hf ↦ ?_
  rw [good, Set.mem_ofPred_eq, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hg, hfg⟩ := Metric.mem_closure_iff.1 (mem_closure_iff_clusterPt.2 hf) (ε / 3)
    (by linarith)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hg (ε / 3) (by linarith)
  refine ⟨N₀, fun N hN ↦ ?_⟩
  have h1 := norm_avg_sub_le u f g N
  have h2 := norm_integral_sub_le f g
  have h3 := hN₀ N hN
  rw [dist_eq_norm] at h3 ⊢
  rw [dist_eq_norm] at hfg
  calc ‖avg u f N - ∫ x, f x ∂μ2‖
      ≤ ‖avg u f N - avg u g N‖ + ‖avg u g N - ∫ x, g x ∂μ2‖ + ‖∫ x, g x ∂μ2 - ∫ x, f x ∂μ2‖ := by
        refine (norm_sub_le_norm_sub_add_norm_sub _ (∫ x, g x ∂μ2) _).trans ?_
        gcongr
        exact norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ < ε / 3 + ε / 3 + ε / 3 := by
        rw [norm_sub_rev (∫ x, g x ∂μ2)]
        gcongr
        · exact h1.trans_lt hfg
        · exact h2.trans_lt hfg
    _ = ε := by ring

/-- The zero function is good along every sequence. -/
lemma zero_mem_good (u : ℕ → 𝕋 × 𝕋) : (0 : C(𝕋 × 𝕋, ℂ)) ∈ good u := by
  show Tendsto (avg u (⇑(0 : C(𝕋 × 𝕋, ℂ)))) atTop (𝓝 (∫ x, (0 : C(𝕋 × 𝕋, ℂ)) x ∂μ2))
  have h0 : avg u (⇑(0 : C(𝕋 × 𝕋, ℂ))) = fun _ ↦ 0 := by funext N; simp [avg]
  rw [h0]
  simp

/-- The sum of two good functions is good. -/
lemma add_mem_good {u : ℕ → 𝕋 × 𝕋} {f g : C(𝕋 × 𝕋, ℂ)} (hf : f ∈ good u) (hg : g ∈ good u) :
    f + g ∈ good u := by
  simp only [good, Set.mem_ofPred_eq, ContinuousMap.add_apply] at hf hg ⊢
  rw [integral_add (integrable_cm f) (integrable_cm g)]
  refine (hf.add hg).congr fun N ↦ ?_
  simp only [avg, ContinuousMap.add_apply, Finset.sum_add_distrib, mul_add]

/-- A scalar multiple of a good function is good. -/
lemma smul_mem_good {u : ℕ → 𝕋 × 𝕋} (a : ℂ) {f : C(𝕋 × 𝕋, ℂ)} (hf : f ∈ good u) :
    a • f ∈ good u := by
  simp only [good, Set.mem_ofPred_eq, ContinuousMap.smul_apply, smul_eq_mul] at hf ⊢
  rw [integral_const_mul]
  refine (hf.const_mul a).congr fun N ↦ ?_
  simp only [avg, ContinuousMap.smul_apply, smul_eq_mul, ← Finset.mul_sum]; ring

/-- The span of the characters is dense in `C(𝕋 × 𝕋, ℂ)` (Stone–Weierstrass). -/
lemma closure_charAlg : closure (charAlg : Set C(𝕋 × 𝕋, ℂ)) = Set.univ := by
  rw [← StarSubalgebra.topologicalClosure_coe,
    ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints _
      charAlg_separatesPoints]
  rfl

/-- **Weyl's criterion on the torus.** If `χ(w) ≠ 1` for every nontrivial character, the averages
of every continuous function along `c + n w` converge to its integral. -/
theorem tendsto_avg (c w : 𝕋 × 𝕋) (hw : ∀ k : ℤ × ℤ, k ≠ 0 → chi k w ≠ 1)
    (f : C(𝕋 × 𝕋, ℂ)) :
    Tendsto (avg (fun n ↦ c + n • w) f) atTop (𝓝 (∫ x, f x ∂μ2)) := by
  set u : ℕ → 𝕋 × 𝕋 := fun n ↦ c + n • w
  have hsub : (charAlg : Set C(𝕋 × 𝕋, ℂ)) ⊆ good u := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨k, rfl⟩ := hx; exact tendsto_avg_chi c w k (hw k)
    | zero => exact zero_mem_good u
    | add x y _ _ hx hy => exact add_mem_good hx hy
    | smul a x _ hx => exact smul_mem_good a hx
  have := closure_minimal hsub (isClosed_good u)
  rw [closure_charAlg] at this
  exact this (Set.mem_univ f)

/-- Real averages of a real continuous function. -/
lemma tendsto_ravg (c w : 𝕋 × 𝕋) (hw : ∀ k : ℤ × ℤ, k ≠ 0 → chi k w ≠ 1) (h : C(𝕋 × 𝕋, ℝ)) :
    Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ n ∈ Finset.range N, h (c + n • w)) atTop
      (𝓝 (∫ x, h x ∂μ2)) := by
  set hc : C(𝕋 × 𝕋, ℂ) := ⟨fun x ↦ (h x : ℂ), by fun_prop⟩
  have := (Complex.continuous_re.tendsto _).comp (tendsto_avg c w hw hc)
  have hint : (∫ x, hc x ∂μ2).re = ∫ x, h x ∂μ2 := by
    simp only [hc, ContinuousMap.coe_mk]
    rw [integral_complex_ofReal, Complex.ofReal_re]
  rw [hint] at this
  refine this.congr fun N ↦ ?_
  simp [avg, hc, Function.comp, Complex.re_sum]

open Classical in
/-- **Sets with null boundary**: along `c + n w` the frequency of visits to `S` tends to `μ(S)`. -/
theorem tendsto_freq (c w : 𝕋 × 𝕋) (hw : ∀ k : ℤ × ℤ, k ≠ 0 → chi k w ≠ 1) (S : Set (𝕋 × 𝕋))
    (hS : μ2 (closure S \ interior S) = 0) :
    Tendsto (fun N : ℕ ↦ (((Finset.range N).filter fun n ↦ c + n • w ∈ S).card : ℝ) / N) atTop
      (𝓝 (μ2.real S)) :=
  tendsto_card_filter_div_of_tendsto_avg _ (tendsto_ravg c w hw) hS

end TorusWeyl
