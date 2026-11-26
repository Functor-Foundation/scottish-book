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
import Funktor.P14.Average
import FormalConjecturesForMathlib.MeasureTheory.Integral.HolderDensity

/-!
# Scottish Book Problem 14: the averages converge in `Lᵖ`

The averaging operators are bounded on `Lᵖ` of the cube, `1 ≤ p`, uniformly in `δ ≤ 1` (Hölder
against the probability measure `K(x, y) dy`, or for `p = 1` the triangle inequality for
integrals, then Tonelli), and `A g → g` uniformly on the cube for a continuous `g`; by density of
continuous functions, `A w → w` in `Lᵖ` for every `w ∈ Lᵖ`.
-/

open Set Filter Topology MeasureTheory Metric ENNReal

namespace Funktor.ScottishBook14

variable {n : ℕ}

theorem ker_nonneg (δ : ℝ) (x y : Fin n → ℝ) : 0 ≤ ker δ x y :=
  mul_nonneg (pow_nonneg (scl_pos δ).le n) ((bump n δ).nonneg_normed _)

theorem continuous_ker_uncurry (δ : ℝ) :
    Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) ↦ ker δ z.1 z.2 := by
  unfold ker
  exact continuous_const.mul ((contDiff_mol δ).continuous.comp (by fun_prop))

theorem integral_mol (δ : ℝ) : ∫ z, mol n δ z = 1 := (bump n δ).integral_normed

/-- The kernel has mass `1` in `y`. -/
theorem integral_ker_right (δ : ℝ) (x : Fin n → ℝ) : ∫ y, ker δ x y = 1 := by
  have hs := scl_pos δ
  have e : ∀ y : Fin n → ℝ, x - ctr n - scl δ • (y - ctr n) =
      (x - ctr n + scl δ • ctr n) - scl δ • y := fun y ↦ by
    rw [smul_sub]; abel
  simp only [ker, e]
  rw [integral_const_mul, Measure.integral_comp_smul volume
    (fun z ↦ mol n δ (x - ctr n + scl δ • ctr n - z)),
    integral_sub_left_eq_self, integral_mol, Module.finrank_fin_fun]
  rw [abs_of_pos (by positivity), smul_eq_mul, mul_one, mul_inv_cancel₀ (by positivity)]

/-- The kernel has mass `sⁿ` in `x`. -/
theorem integral_ker_left (δ : ℝ) (y : Fin n → ℝ) : ∫ x, ker δ x y = scl δ ^ n := by
  have e : ∀ x : Fin n → ℝ, x - ctr n - scl δ • (y - ctr n) = x - (ctr n + scl δ • (y - ctr n)) :=
    fun x ↦ by abel
  simp only [ker, e]
  rw [integral_const_mul, integral_sub_right_eq_self (fun z ↦ mol n δ z), integral_mol, mul_one]

theorem integrable_ker_right (δ : ℝ) (x : Fin n → ℝ) : Integrable (ker δ x) := by
  by_contra h
  have := integral_ker_right δ x
  rw [integral_undef h] at this
  exact zero_ne_one this

theorem integrable_ker_left (δ : ℝ) (y : Fin n → ℝ) : Integrable fun x ↦ ker δ x y := by
  by_contra h
  have := integral_ker_left δ y
  rw [integral_undef h] at this
  exact (pow_pos (scl_pos δ) n).ne' this.symm

theorem lintegral_ker_right {δ : ℝ} {x : Fin n → ℝ} (hx : dist x (ctr n) < 1 / 2 + rad δ) :
    ∫⁻ y in Icc 0 1, ENNReal.ofReal (ker δ x y) = 1 := by
  rw [setLIntegral_eq_of_support_subset, ← ofReal_integral_eq_lintegral_ofReal
    (integrable_ker_right δ x) (Eventually.of_forall (ker_nonneg δ x)), integral_ker_right,
    ENNReal.ofReal_one]
  intro y hy
  have hy' : ker δ x y ≠ 0 := by
    intro h0; apply hy; simp [h0]
  have := tsupport_ker_subset hx (subset_tsupport _ hy')
  exact ⟨fun j ↦ (this j (mem_univ _)).1.le, fun j ↦ (this j (mem_univ _)).2.le⟩

theorem lintegral_ker_left_le (δ : ℝ) (y : Fin n → ℝ) :
    ∫⁻ x in Icc 0 1, ENNReal.ofReal (ker δ x y) ≤ ENNReal.ofReal (scl δ ^ n) := by
  refine (setLIntegral_le_lintegral _ _).trans (le_of_eq ?_)
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_ker_left δ y)
    (Eventually.of_forall fun x ↦ ker_nonneg δ x y), integral_ker_left]

theorem dist_lt_of_mem_Icc {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) (δ : ℝ) :
    dist x (ctr n) < 1 / 2 + rad δ := by
  rw [Icc_eq_closedBall, mem_closedBall] at hx
  linarith [rad_pos δ]

/-- Jensen's inequality for the average at a point of the cube: Hölder for `p > 1`, the triangle
inequality for integrals for `p = 1`. -/
theorem enorm_avg_rpow_le {p : ℝ} (hp : 1 ≤ p) {v : (Fin n → ℝ) → ℝ}
    (hv : AEMeasurable v (volume.restrict (Icc 0 1))) (δ : ℝ) {x : Fin n → ℝ}
    (hx : x ∈ Icc (0 : Fin n → ℝ) 1) :
    ‖avg δ v x‖ₑ ^ p ≤ ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p * ENNReal.ofReal (ker δ x y) := by
  rcases hp.lt_or_eq with hp | rfl
  · exact enorm_integral_mul_rpow_le (Real.HolderConjugate.conjExponent hp) (ker_nonneg δ x)
      (lintegral_ker_right (dist_lt_of_mem_Icc hx δ)) hv (continuous_ker δ x).aemeasurable
  · simp only [ENNReal.rpow_one]
    exact (enorm_integral_le_lintegral_enorm _).trans (le_of_eq (lintegral_congr fun y ↦ by
      rw [enorm_mul, Real.enorm_of_nonneg (ker_nonneg δ x y)]))

/-- **The averages are bounded on `Lᵖ` of the cube.** -/
theorem lintegral_avg_rpow_le {p : ℝ} (hp : 1 ≤ p) {v : (Fin n → ℝ) → ℝ}
    (hv : AEMeasurable v (volume.restrict (Icc 0 1))) (δ : ℝ) :
    ∫⁻ x in Icc 0 1, ‖avg δ v x‖ₑ ^ p ≤
      ENNReal.ofReal (scl δ ^ n) * ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p := by
  have h1 : ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖avg δ v x‖ₑ ^ p ≤
      ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p * ENNReal.ofReal (ker δ x y) := fun x hx ↦
    enorm_avg_rpow_le hp hv δ hx
  have hm : AEMeasurable (Function.uncurry fun x y ↦ ‖v y‖ₑ ^ p * ENNReal.ofReal (ker δ x y))
      ((volume.restrict (Icc (0 : Fin n → ℝ) 1)).prod (volume.restrict (Icc 0 1))) :=
    ((hv.enorm.pow_const p).comp_snd).mul
      (continuous_ker_uncurry δ).measurable.ennreal_ofReal.aemeasurable
  calc ∫⁻ x in Icc 0 1, ‖avg δ v x‖ₑ ^ p
      ≤ ∫⁻ x in Icc 0 1, ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p * ENNReal.ofReal (ker δ x y) :=
        setLIntegral_mono' measurableSet_Icc h1
    _ = ∫⁻ y in Icc 0 1, ∫⁻ x in Icc 0 1, ‖v y‖ₑ ^ p * ENNReal.ofReal (ker δ x y) :=
        lintegral_lintegral_swap hm
    _ = ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p * ∫⁻ x in Icc 0 1, ENNReal.ofReal (ker δ x y) :=
        lintegral_congr fun y ↦ lintegral_const_mul'' _
          ((continuous_ker_uncurry δ).comp (by fun_prop :
            Continuous fun x : Fin n → ℝ ↦ (x, y))).measurable.ennreal_ofReal.aemeasurable
    _ ≤ ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p * ENNReal.ofReal (scl δ ^ n) :=
        lintegral_mono fun y ↦ by gcongr; exact lintegral_ker_left_le δ y
    _ = ENNReal.ofReal (scl δ ^ n) * ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p := by
        rw [lintegral_mul_const'' _ (hv.enorm.pow_const p), mul_comm]

theorem exists_bound_mol (δ : ℝ) : ∃ C, ∀ z, ‖mol n δ z‖ ≤ C :=
  (contDiff_mol δ).continuous.bounded_above_of_compact_support
    ((bump n δ).hasCompactSupport_normed (μ := volume))

theorem continuous_avg (δ : ℝ) {v : (Fin n → ℝ) → ℝ} (hv : IntegrableOn v (Icc 0 1)) :
    Continuous (avg δ v) := by
  obtain ⟨C, hC⟩ := exists_bound_mol (n := n) δ
  refine continuous_of_dominated (bound := fun y ↦ ‖v y‖ * (scl δ ^ n * C))
    (fun x ↦ hv.aestronglyMeasurable.mul (continuous_ker δ x).aestronglyMeasurable)
    (fun x ↦ Eventually.of_forall fun y ↦ ?_) (hv.norm.mul_const _)
    (Eventually.of_forall fun y ↦ continuous_const.mul
      ((continuous_ker_uncurry δ).comp (by fun_prop : Continuous fun x : Fin n → ℝ ↦ (x, y))))
  rw [norm_mul]
  gcongr
  rw [ker, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (scl_pos δ)]
  exact mul_le_mul_of_nonneg_left (hC _) (pow_nonneg (scl_pos δ).le n)

theorem integral_ker_Icc {δ : ℝ} {x : Fin n → ℝ} (hx : dist x (ctr n) < 1 / 2 + rad δ) :
    ∫ y in Icc 0 1, ker δ x y = 1 := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero, integral_ker_right]
  intro y hy
  by_contra h
  have := tsupport_ker_subset hx (subset_tsupport _ h)
  exact hy ⟨fun j ↦ (this j (mem_univ _)).1.le, fun j ↦ (this j (mem_univ _)).2.le⟩

/-- The kernel only sees points within `5δ`. -/
theorem dist_le_of_ker_ne {δ : ℝ} {x y : Fin n → ℝ} (hx : x ∈ Icc 0 1) (h : ker δ x y ≠ 0) :
    dist y x ≤ 5 * rad δ := by
  have hm : mol n δ (x - ctr n - scl δ • (y - ctr n)) ≠ 0 := by
    intro h0; apply h; simp [ker, h0]
  have hz : ‖x - ctr n - scl δ • (y - ctr n)‖ < rad δ := by
    have := (bump n δ).support_normed_eq (μ := volume) ▸ (Function.mem_support.2 hm)
    simpa [bump] using this
  have hxc : ‖x - ctr n‖ ≤ 1 / 2 := by
    rw [Icc_eq_closedBall, mem_closedBall, dist_eq_norm] at hx; exact hx
  have e : scl δ • (y - x) = (1 - scl δ) • (x - ctr n) - (x - ctr n - scl δ • (y - ctr n)) := by
    simp only [smul_sub, sub_smul, one_smul]; abel
  have h1 : scl δ * ‖y - x‖ ≤ (scl δ - 1) * (1 / 2) + rad δ := by
    have := norm_sub_le ((1 - scl δ) • (x - ctr n)) (x - ctr n - scl δ • (y - ctr n))
    rw [← e, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (scl_pos δ),
      abs_of_nonpos (by linarith [one_lt_scl δ])] at this
    have h2 : -(1 - scl δ) * ‖x - ctr n‖ ≤ (scl δ - 1) * (1 / 2) := by
      have := one_lt_scl δ
      nlinarith
    linarith
  rw [dist_eq_norm]
  have h3 : ‖y - x‖ ≤ scl δ * ‖y - x‖ := le_mul_of_one_le_left (norm_nonneg _) (one_lt_scl δ).le
  unfold scl at h1 h3
  nlinarith [rad_pos δ, norm_nonneg (y - x)]

/-- **For a continuous function the averages converge uniformly on the cube.** -/
theorem eventually_abs_avg_sub_le {g : (Fin n → ℝ) → ℝ} (hg : Continuous g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ δ in 𝓝[>] 0, ∀ x ∈ Icc (0 : Fin n → ℝ) 1, ‖avg δ g x - g x‖ ≤ η := by
  obtain ⟨d, hd, hgd⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : Fin n → ℝ)) (b := 1)).uniformContinuousOn_of_continuous
      hg.continuousOn) η hη
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < d / 5 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (gt_mem_nhds (by positivity)))
  filter_upwards [hev] with δ ⟨hδ, hδd⟩ x hx
  have hxd := dist_lt_of_mem_Icc hx δ
  have hgi : IntegrableOn g (Icc (0 : Fin n → ℝ) 1) := hg.continuousOn.integrableOn_compact isCompact_Icc
  have hki : IntegrableOn (ker δ x) (Icc 0 1) := (integrable_ker_right δ x).integrableOn
  have e : avg δ g x - g x = ∫ y in Icc 0 1, (g y - g x) * ker δ x y := by
    rw [avg]
    simp_rw [sub_mul]
    rw [integral_sub (hgi.mul_continuousOn (continuous_ker δ x).continuousOn isCompact_Icc)
      (hki.const_mul _), integral_const_mul, integral_ker_Icc hxd, mul_one]
  rw [e]
  calc ‖∫ y in Icc 0 1, (g y - g x) * ker δ x y‖ ≤ ∫ y in Icc 0 1, η * ker δ x y := by
        refine norm_integral_le_of_norm_le (hki.const_mul _) ?_
        refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy ↦ ?_)
        rw [norm_mul, Real.norm_of_nonneg (ker_nonneg δ x y)]
        by_cases h0 : ker δ x y = 0
        · simp [h0]
        refine mul_le_mul_of_nonneg_right ?_ (ker_nonneg δ x y)
        have hyx := dist_le_of_ker_ne hx h0
        rw [rad_of_pos hδ] at hyx
        exact (hgd y hy x hx (by linarith)).le
    _ = η := by rw [integral_const_mul, integral_ker_Icc hxd, mul_one]

theorem isFiniteMeasure_cube : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
  isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne

theorem volume_cube : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

/-- The `Lᵖ` bound for the averages, in terms of `eLpNorm`. -/
theorem eLpNorm_avg_le {p : ℝ} (hp : 1 ≤ p) {v : (Fin n → ℝ) → ℝ}
    (hv : AEMeasurable v (volume.restrict (Icc 0 1))) (δ : ℝ) :
    eLpNorm (avg δ v) (ENNReal.ofReal p) (volume.restrict (Icc 0 1)) ≤
      ENNReal.ofReal (scl δ ^ n) * eLpNorm v (ENNReal.ofReal p) (volume.restrict (Icc 0 1)) := by
  have hp0 : (ENNReal.ofReal p) ≠ 0 := by simp; linarith
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by linarith)]
  have h := lintegral_avg_rpow_le hp hv δ
  have h1p : 0 ≤ 1 / p := by positivity
  calc (∫⁻ x in Icc 0 1, ‖avg δ v x‖ₑ ^ p) ^ (1 / p)
      ≤ (ENNReal.ofReal (scl δ ^ n) * ∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.rpow_le_rpow h h1p
    _ = ENNReal.ofReal (scl δ ^ n) ^ (1 / p) * (∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p) ^ (1 / p) :=
        ENNReal.mul_rpow_of_nonneg _ _ h1p
    _ ≤ ENNReal.ofReal (scl δ ^ n) * (∫⁻ y in Icc 0 1, ‖v y‖ₑ ^ p) ^ (1 / p) := by
        gcongr
        have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (scl δ ^ n) := by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_pow₀ (one_lt_scl δ).le)
        have h2 : 1 / p ≤ 1 := by rw [div_le_one (by linarith)]; linarith
        simpa using ENNReal.rpow_le_rpow_of_exponent_le h1 h2

theorem avg_sub {δ : ℝ} {v w : (Fin n → ℝ) → ℝ} (hv : IntegrableOn v (Icc 0 1))
    (hw : IntegrableOn w (Icc 0 1)) (x : Fin n → ℝ) :
    avg δ (v - w) x = avg δ v x - avg δ w x := by
  simp only [avg, Pi.sub_apply, sub_mul]
  exact integral_sub (hv.mul_continuousOn (continuous_ker δ x).continuousOn isCompact_Icc)
    (hw.mul_continuousOn (continuous_ker δ x).continuousOn isCompact_Icc)

/-- **The averages converge in `Lᵖ` of the cube.** -/
theorem tendsto_eLpNorm_avg_sub {p : ℝ} (hp : 1 ≤ p) {w : (Fin n → ℝ) → ℝ}
    (hw : MemLp w (ENNReal.ofReal p) (volume.restrict (Icc 0 1))) :
    Tendsto (fun δ ↦ eLpNorm (avg δ w - w) (ENNReal.ofReal p) (volume.restrict (Icc 0 1)))
      (𝓝[>] 0) (𝓝 0) := by
  have := isFiniteMeasure_cube (n := n)
  set μ := volume.restrict (Icc (0 : Fin n → ℝ) 1)
  set P := ENNReal.ofReal p
  have hP1 : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hwi : IntegrableOn w (Icc 0 1) := hw.integrable hP1
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  -- choose `η` with `(9ⁿ + 2) η ≤ ε`
  obtain ⟨η, hη, hηε⟩ : ∃ η : ℝ, 0 < η ∧ ENNReal.ofReal ((9 ^ n + 2) * η) ≤ ε := by
    rcases eq_or_ne ε ⊤ with rfl | hε'
    · exact ⟨1, one_pos, le_top⟩
    refine ⟨ε.toReal / (9 ^ n + 2), div_pos (ENNReal.toReal_pos hε.ne' hε') (by positivity), ?_⟩
    rw [mul_div_cancel₀ _ (by positivity), ENNReal.ofReal_toReal hε']
  obtain ⟨g₀, hg, -⟩ := hw.exists_boundedContinuous_eLpNorm_sub_le ENNReal.ofReal_ne_top
    (ENNReal.ofReal_pos.2 hη).ne'
  set g : (Fin n → ℝ) → ℝ := fun x ↦ g₀ x
  have hgc : Continuous g := g₀.continuous
  have hgi : IntegrableOn g (Icc 0 1) :=
    hgc.continuousOn.integrableOn_compact isCompact_Icc
  have hlt : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ < 1 :=
    (eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))
  filter_upwards [eventually_abs_avg_sub_le hgc hη, hlt] with δ hδ ⟨hδ0, hδ1⟩
  have hsplit : avg δ w - w = (avg δ (w - g) + (avg δ g - g)) + (g - w) := by
    ext x
    simp only [Pi.add_apply, Pi.sub_apply, avg_sub hwi hgi x]
    ring
  have m1 : AEStronglyMeasurable (avg δ (w - g)) μ :=
    (continuous_avg δ (hwi.sub hgi)).aestronglyMeasurable
  have m2 : AEStronglyMeasurable (avg δ g - g) μ :=
    ((continuous_avg δ hgi).sub hgc).aestronglyMeasurable
  have m3 : AEStronglyMeasurable (g - w) μ := hgc.aestronglyMeasurable.sub hw.1
  have b1 : eLpNorm (avg δ (w - g)) P μ ≤ ENNReal.ofReal (9 ^ n) * ENNReal.ofReal η := by
    refine (eLpNorm_avg_le hp (hw.1.sub hgc.aestronglyMeasurable).aemeasurable δ).trans ?_
    refine mul_le_mul' (ENNReal.ofReal_le_ofReal ?_) hg
    unfold scl; rw [rad_of_pos hδ0]
    exact pow_le_pow_left₀ (by linarith) (by linarith) n
  have b2 : eLpNorm (avg δ g - g) P μ ≤ ENNReal.ofReal η := by
    refine (eLpNorm_le_of_ae_bound ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun x hx ↦ hδ x hx))).trans (le_of_eq ?_)
    simp [volume_cube]
  have b3 : eLpNorm (g - w) P μ ≤ ENNReal.ofReal η := by rw [eLpNorm_sub_comm]; exact hg
  rw [hsplit]
  calc eLpNorm (avg δ (w - g) + (avg δ g - g) + (g - w)) P μ
      ≤ eLpNorm (avg δ (w - g) + (avg δ g - g)) P μ + eLpNorm (g - w) P μ :=
        eLpNorm_add_le (m1.add m2) m3 hP1
    _ ≤ (eLpNorm (avg δ (w - g)) P μ + eLpNorm (avg δ g - g) P μ) + eLpNorm (g - w) P μ := by
        gcongr; exact eLpNorm_add_le m1 m2 hP1
    _ ≤ (ENNReal.ofReal (9 ^ n) * ENNReal.ofReal η + ENNReal.ofReal η) + ENNReal.ofReal η := by
        gcongr
    _ = ENNReal.ofReal ((9 ^ n + 2) * η) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) hη.le,
          ← ENNReal.ofReal_add (by positivity) hη.le]
        ring_nf
    _ ≤ ε := hηε

end Funktor.ScottishBook14
