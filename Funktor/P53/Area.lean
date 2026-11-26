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
import Funktor.P53.ShortArcs
import FormalConjecturesForMathlib.MeasureTheory.Integral.IntervalIntegral.AbsDeriv

/-!
# Scottish Book Problem 53: the graph of `F` has infinite Lebesgue area

For a Lipschitz `φ`, the area element `√(1 + ‖∇φ‖²)` is almost everywhere at least `|∂ₓφ|`
(Rademacher), so by Tonelli the area is at least `∫ (∫ |∂ₓφ(x, y)| dx) dy`, and on each horizontal
line `∫ |∂ₓφ| dx` is at least the variation of `φ` along any partition (the fundamental theorem of
calculus for absolutely continuous functions). If `φ` is uniformly within `2⁻ᴺ / 16` of `F`, then
on the middle half of each strip `k < N` the saw teeth of `F` force variation `2 · 2ᵏ`, and the
middle half has length `2⁻ᵏ / 4`, so the area is at least `N / 2`.
-/

open Set Filter Topology ENNReal NNReal MeasureTheory ScottishBook53

noncomputable section

namespace Funktor.ScottishBook53

/- ### One variable -/

theorem ofReal_intervalIntegral_le_lintegral {f : ℝ → ℝ} (hf : IntervalIntegrable f volume 0 1)
    (hf0 : ∀ x, 0 ≤ f x) :
    ENNReal.ofReal (∫ x in (0 : ℝ)..1, f x) ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    ofReal_integral_eq_lintegral_ofReal hf.1 (ae_of_all _ hf0)]
  exact lintegral_mono_set Ioc_subset_Icc_self

/- ### From the area element to horizontal derivatives -/

/-- The first unit vector. -/
def e0 : EuclideanSpace ℝ (Fin 2) := pt 1 0

theorem lineDeriv_pt (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    lineDeriv ℝ φ (pt x y) e0 = deriv (fun t ↦ φ (pt t y)) x := by
  rw [lineDeriv]
  have : (fun t : ℝ ↦ φ (pt x y + t • e0)) = fun t ↦ (fun t ↦ φ (pt t y)) (x + t) := by
    funext t; congr 1; ext i; fin_cases i <;> simp [e0, pt]
  rw [this]
  exact (deriv_comp_const_add (fun t ↦ φ (pt t y)) x 0).trans (by rw [add_zero])

theorem abs_lineDeriv_le (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2))
    (hp : DifferentiableAt ℝ φ p) : |lineDeriv ℝ φ p e0| ≤ √(1 + ‖gradient φ p‖ ^ 2) := by
  rw [hp.lineDeriv_eq_fderiv]
  have : fderiv ℝ φ p e0 = inner ℝ (gradient φ p) e0 := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [this]
  have he : ‖e0‖ = 1 := by simp [e0, pt, EuclideanSpace.norm_eq]
  calc |inner ℝ (gradient φ p) e0| ≤ ‖gradient φ p‖ * ‖e0‖ := abs_real_inner_le_norm _ _
    _ = |‖gradient φ p‖| := by rw [he, mul_one, abs_norm]
    _ ≤ √(1 + ‖gradient φ p‖ ^ 2) := Real.abs_le_sqrt (by linarith)

theorem iter_le_graphArea {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) :
    ∫⁻ y in Icc (0 : ℝ) 1, ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun t ↦ φ (pt t y)) x|
      ≤ graphArea unitSquare φ := by
  have h1 : ∫⁻ p in unitSquare, ENNReal.ofReal |lineDeriv ℝ φ p e0| ≤ graphArea unitSquare φ := by
    unfold graphArea
    refine lintegral_mono_ae (ae_restrict_of_ae ?_)
    filter_upwards [hφ.ae_differentiableAt] with p hp
    exact ENNReal.ofReal_le_ofReal (abs_lineDeriv_le φ p hp)
  refine le_trans (le_of_eq ?_) h1
  let Φ : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
  have hΦ : MeasurePreserving Φ volume volume :=
    (MeasurePreserving.symm _ (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).comp
      (MeasurePreserving.symm _ (volume_preserving_finTwoArrow ℝ))
  have hΦpt : ∀ z : ℝ × ℝ, Φ z = pt z.1 z.2 := fun z ↦ by
    ext i; fin_cases i <;> simp [Φ, pt]
  have hpre : Φ ⁻¹' unitSquare = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    ext z; simp [hΦpt, unitSquare, Prod.le_def]; tauto
  rw [← hΦ.setLIntegral_comp_preimage_emb Φ.measurableEmbedding, hpre, Measure.volume_eq_prod,
    ← Measure.prod_restrict, lintegral_prod_symm]
  · simp only [hΦpt, lineDeriv_pt]
  · exact ((measurable_lineDeriv (v := e0) hφ.continuous).comp
      Φ.measurable).abs.ennreal_ofReal.aemeasurable


/- ### The saw teeth on the middle half of a strip -/

theorem abs_saw_succ_half_sub (j : ℕ) :
    |saw (((j : ℝ) + 1) / 2) - saw ((j : ℝ) / 2)| = 1 / 2 := by
  obtain ⟨i, rfl | rfl⟩ := Nat.even_or_odd' j
  · rw [show ((2 * i : ℕ) : ℝ) + 1 = 2 * (((i : ℤ) : ℝ) + 1 / 2) by push_cast; ring,
      show ((2 * i : ℕ) : ℝ) = 2 * ((i : ℤ) : ℝ) by push_cast; ring,
      mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, saw_add_half,
      saw_intCast]
    norm_num
  · rw [show ((2 * i + 1 : ℕ) : ℝ) + 1 = 2 * (((i + 1 : ℤ) : ℝ)) by push_cast; ring,
      show ((2 * i + 1 : ℕ) : ℝ) = 2 * (((i : ℤ) : ℝ) + 1 / 2) by push_cast; ring,
      mul_div_cancel_left₀ _ two_ne_zero, mul_div_cancel_left₀ _ two_ne_zero, saw_add_half,
      saw_intCast]
    norm_num

/-- The middle half of the `k`-th strip. -/
def mid (k : ℕ) : Set ℝ := Icc (5 / (8 * 2 ^ k)) (7 / (8 * 2 ^ k))

theorem mem_mid {k : ℕ} {y : ℝ} : y ∈ mid k ↔ 5 ≤ 8 * 2 ^ k * y ∧ 8 * 2 ^ k * y ≤ 7 := by
  have h : (0 : ℝ) < 8 * 2 ^ k := by positivity
  rw [mid, mem_Icc, div_le_iff₀' h, le_div_iff₀' h]

theorem mid_subset (k : ℕ) : mid k ⊆ Icc 0 1 := by
  intro y hy
  rw [mem_mid] at hy
  have h1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  constructor
  · by_contra h; push Not at h; nlinarith
  · by_contra h; push Not at h; nlinarith

theorem not_mem_mid_of_ne {k l : ℕ} {y : ℝ} (hkl : k ≠ l) (hk : y ∈ mid k) : y ∉ mid l := by
  intro hl
  rw [mem_mid] at hk hl
  have h0 : (0 : ℝ) < 2 ^ k := by positivity
  have hy : 0 < y := by nlinarith
  rcases lt_or_gt_of_ne hkl with h | h
  · have : (2 : ℝ) ^ (k + 1) ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at this
    nlinarith
  · have : (2 : ℝ) ^ (l + 1) ≤ 2 ^ k := pow_le_pow_right₀ (by norm_num) h
    rw [pow_succ] at this
    have h0' : (0 : ℝ) < 2 ^ l := by positivity
    nlinarith

theorem volume_mid (k : ℕ) : volume (mid k) = ENNReal.ofReal ((2 ^ k)⁻¹ / 4) := by
  rw [mid, Real.volume_Icc]; congr 1; field_simp; ring

/-- On a horizontal line through the middle half of strip `k < N`, a Lipschitz `φ` uniformly within
`2⁻ᴺ / 16` of `F` has `∫ |∂ₓφ| dx ≥ 2 · 2ᵏ`. -/
theorem inner_ge {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ) {N k : ℕ}
    (hk : k < N) (hη : ∀ p ∈ unitSquare, |φ p - F p| ≤ (2 ^ N)⁻¹ / 16) {y : ℝ} (hy : y ∈ mid k) :
    ENNReal.ofReal (2 * 2 ^ k) ≤
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun t ↦ φ (pt t y)) x| := by
  set g : ℝ → ℝ := fun t ↦ φ (pt t y) with hgdef
  have hlip : LipschitzWith 1 (fun t : ℝ ↦ pt t y) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      rw [dist_pt_pt_same_y, Real.dist_eq]; simp
  have hg : LipschitzWith (K * 1) g := hφ.comp hlip
  have hy01 := mid_subset k hy
  have hy' := mem_mid.1 hy
  have h0k : (0 : ℝ) < 2 ^ k := by positivity
  set n : ℕ := 16 * 4 ^ k with hn
  have hnR : (n : ℝ) = 16 * 4 ^ k := by rw [hn]; push_cast; ring
  have hn0 : (0 : ℝ) < n := by rw [hnR]; positivity
  set x : ℕ → ℝ := fun j ↦ j / n with hx
  have hxmono : Monotone x := fun i j hij ↦ by
    simp only [hx]; gcongr
  have hx0 : x 0 = 0 := by simp [hx]
  have hxn : x n = 1 := by simp only [hx]; field_simp
  have hxmem : ∀ j ≤ n, x j ∈ Icc (0 : ℝ) 1 := fun j hj ↦
    ⟨by simp only [hx]; positivity, by
      simp only [hx]; rw [div_le_one hn0]; exact_mod_cast hj⟩
  -- the value of `F` at the partition points
  have hF : ∀ j ≤ n, F (pt (x j) y) = (2 ^ k)⁻¹ * tent k y * saw ((j : ℝ) / 2) := by
    intro j hj
    rw [F_eq_term (k := k) (by rw [pt_one, pow_succ]; nlinarith)
      (by rw [pt_one]; nlinarith)]
    simp only [term, pt_one, pt_zero, hx]
    congr 2
    rw [hnR, show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
    field_simp
    ring
  have htent := tent_ge_half (k := k) (y := y) (by
    rw [abs_le]; constructor <;> nlinarith)
  have hNk : (2 ^ N : ℝ)⁻¹ ≤ (2 ^ k)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hk.le)
  have hterm : ∀ j < n, (2 ^ k)⁻¹ / 8 ≤ |g (x (j + 1)) - g (x j)| := by
    intro j hj
    have ha := hη _ (pt_mem_unitSquare (hxmem j hj.le) hy01)
    have hb := hη _ (pt_mem_unitSquare (hxmem (j + 1) hj) hy01)
    have hFd : |F (pt (x (j + 1)) y) - F (pt (x j) y)| = (2 ^ k)⁻¹ * tent k y * (1 / 2) := by
      rw [hF (j + 1) hj, hF j hj.le, ← mul_sub, abs_mul, abs_of_nonneg (by
        have := tent_nonneg k y; positivity)]
      push_cast
      rw [abs_saw_succ_half_sub]
    have hFd' : (2 ^ k)⁻¹ / 4 ≤ |F (pt (x (j + 1)) y) - F (pt (x j) y)| := by
      rw [hFd]
      have : (0 : ℝ) < (2 ^ k)⁻¹ := by positivity
      nlinarith
    simp only [hgdef]
    have tri : |F (pt (x (j + 1)) y) - F (pt (x j) y)| ≤
        |φ (pt (x (j + 1)) y) - φ (pt (x j) y)| + |φ (pt (x (j + 1)) y) - F (pt (x (j + 1)) y)|
          + |φ (pt (x j) y) - F (pt (x j) y)| := by
      calc |F (pt (x (j + 1)) y) - F (pt (x j) y)|
          = |(φ (pt (x (j + 1)) y) - φ (pt (x j) y)) - (φ (pt (x (j + 1)) y) - F (pt (x (j + 1)) y))
              + (φ (pt (x j) y) - F (pt (x j) y))| := by ring_nf
        _ ≤ _ := by
          refine (abs_add_le _ _).trans ?_
          gcongr
          exact abs_sub _ _
    linarith
  have hsum := hg.sum_abs_sub_le_integral_abs_deriv n hxmono
  rw [hx0, hxn] at hsum
  have hsum' : 2 * 2 ^ k ≤ ∑ j ∈ Finset.range n, |g (x (j + 1)) - g (x j)| := by
    calc (2 : ℝ) * 2 ^ k = ∑ _j ∈ Finset.range n, (2 ^ k)⁻¹ / 8 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hnR,
            show (4 : ℝ) ^ k = 2 ^ k * 2 ^ k by rw [← mul_pow]; norm_num]
          field_simp; ring
      _ ≤ _ := Finset.sum_le_sum fun j hj ↦ hterm j (Finset.mem_range.1 hj)
  calc ENNReal.ofReal (2 * 2 ^ k) ≤ ENNReal.ofReal (∫ t in (0 : ℝ)..1, |deriv g t|) :=
        ENNReal.ofReal_le_ofReal (hsum'.trans hsum)
    _ ≤ _ := ofReal_intervalIntegral_le_lintegral (hg.intervalIntegrable_abs_deriv 0 1)
        (fun _ ↦ abs_nonneg _)

/-- If a Lipschitz `φ` is uniformly within `2⁻ᴺ / 16` of `F` on the square, its graph has area at
least `N / 2`. -/
theorem graphArea_ge {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {K : ℝ≥0} (hφ : LipschitzWith K φ)
    {N : ℕ} (hη : ∀ p ∈ unitSquare, |φ p - F p| ≤ (2 ^ N)⁻¹ / 16) :
    ENNReal.ofReal (N / 2) ≤ graphArea unitSquare φ := by
  refine le_trans ?_ (iter_le_graphArea hφ)
  have hpt : ∀ y ∈ Icc (0 : ℝ) 1,
      ∑ k ∈ Finset.range N, (mid k).indicator (fun _ ↦ ENNReal.ofReal (2 * 2 ^ k)) y ≤
        ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun t ↦ φ (pt t y)) x| := by
    intro y _
    by_cases h : ∃ k < N, y ∈ mid k
    · obtain ⟨k, hk, hyk⟩ := h
      rw [Finset.sum_eq_single k]
      · rw [indicator_of_mem hyk]; exact inner_ge hφ hk hη hyk
      · intro l _ hlk
        rw [indicator_of_notMem (not_mem_mid_of_ne (Ne.symm hlk) hyk)]
      · intro hk'; simp at hk'; omega
    · push Not at h
      rw [Finset.sum_eq_zero]
      · exact bot_le
      · intro k hk
        rw [indicator_of_notMem (h k (Finset.mem_range.1 hk))]
  calc ENNReal.ofReal (N / 2)
      = ∑ k ∈ Finset.range N, ENNReal.ofReal (2 * 2 ^ k) * volume (mid k) := by
        have : ∀ k : ℕ, ENNReal.ofReal (2 * 2 ^ k) * volume (mid k) = ENNReal.ofReal (1 / 2) := by
          intro k
          rw [volume_mid, ← ENNReal.ofReal_mul (by positivity)]
          congr 1; field_simp; ring
        simp only [this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ = ∫⁻ y in Icc (0 : ℝ) 1,
          ∑ k ∈ Finset.range N, (mid k).indicator (fun _ ↦ ENNReal.ofReal (2 * 2 ^ k)) y := by
        rw [lintegral_finsetSum _ (fun k _ ↦
          measurable_const.indicator (show MeasurableSet (mid k) from measurableSet_Icc))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [lintegral_indicator_const (show MeasurableSet (mid k) from measurableSet_Icc),
          Measure.restrict_apply (show MeasurableSet (mid k) from measurableSet_Icc),
          inter_eq_left.2 (mid_subset k)]
    _ ≤ _ := setLIntegral_mono' measurableSet_Icc hpt

/-- **The graph of `F` over the unit square has infinite Lebesgue area.** -/
theorem lebesgueGraphArea_F : lebesgueGraphArea unitSquare F = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (r : ℝ))
  unfold lebesgueGraphArea
  refine le_iInf fun φ ↦ le_iInf fun hφ ↦ le_iInf fun hconv ↦ ?_
  have hev : ∀ᶠ n in atTop, ∀ p ∈ unitSquare, |φ n p - F p| ≤ (2 ^ N)⁻¹ / 16 := by
    have := Metric.tendstoUniformlyOn_iff.1 hconv ((2 ^ N)⁻¹ / 16) (by positivity)
    filter_upwards [this] with n hn p hp
    have := hn p hp
    rw [Real.dist_eq, abs_sub_comm] at this
    exact this.le
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [hev] with n hn
  obtain ⟨K, hK⟩ := hφ n
  refine le_trans ?_ (graphArea_ge hK hn)
  rw [← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end Funktor.ScottishBook53
