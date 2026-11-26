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
import Funktor.P14.Approx

/-!
# Scottish Book Problem 14 (Schauder, Mazur): proof

Polynomials are dense, together with all partial derivatives of order `≤ r`, among the functions on
the cube satisfying the hypotheses of the entry. The steps:
* (library `MeasureTheory.AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg`) absolutely
  continuous on lines ⇒ the pointwise partial derivative is the weak derivative in the open cube;
* (`Funktor.P14.Average`, `Funktor.P14.Convergence`) the averages `avg δ f` (a dilation towards the
  centre followed by a mollification) satisfy `∂ₘ (avg δ f) = s⁻ᵏ avg δ (∂ₘ f)` near the cube and
  `avg δ w → w` in `Lᵖ` of the cube;
* (`Funktor.P14.Polynomial`, the library files `LandauKernel` and `LandauKernelContDiff`,
  `Funktor.P14.Approx`) replacing the
  smooth kernel by a polynomial `Cʳ`-close to it on a ball (Landau kernels) turns `avg δ f` into a
  polynomial whose derivatives are uniformly close to those of `avg δ f` on the cube.
-/

open Set Filter Topology MeasureTheory Metric ScottishBook14
open scoped ContDiff

namespace Funktor.ScottishBook14

variable {n : ℕ}

theorem tendsto_scl_inv_pow (k : ℕ) :
    Tendsto (fun δ ↦ (scl δ)⁻¹ ^ k) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun δ : ℝ ↦ 1 + 8 * δ) (𝓝[>] 0) (𝓝 1) := by
    have : Continuous fun δ : ℝ ↦ 1 + 8 * δ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have h2 : (fun δ : ℝ ↦ 1 + 8 * δ) =ᶠ[𝓝[>] 0] scl := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    simp [scl, rad_of_pos (show 0 < δ from hδ)]
  have h3 := ((h1.congr' h2).inv₀ one_ne_zero).pow k
  simpa using h3

/-- The derivatives of the averages converge to those of `f` in `Lᵖ` of the cube. -/
theorem tendsto_eLpNorm_partialDeriv_avg {r : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : (Fin n → ℝ) → ℝ}
    (hf : IsAdmissible r p f) {k : ℕ} (hk : k ≤ r) (m : Fin k → Fin n) :
    Tendsto (fun δ ↦ eLpNorm (partialDeriv m (avg δ f) - partialDeriv m f) (ENNReal.ofReal p)
      (volume.restrict (Icc 0 1))) (𝓝[>] 0) (𝓝 0) := by
  have := isFiniteMeasure_cube (n := n)
  set μ := volume.restrict (Icc (0 : Fin n → ℝ) 1)
  set P := ENNReal.ofReal p
  have hP1 : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  set w := partialDeriv m f
  have hw : MemLp w P μ := hf.memLp k hk m
  have hwi : IntegrableOn w (Icc 0 1) := hw.integrable hP1
  have heq : ∀ δ, partialDeriv m (avg δ f) - w =ᵐ[μ]
      ((scl δ)⁻¹ ^ k • (avg δ w - w) + ((scl δ)⁻¹ ^ k - 1) • w) := by
    intro δ
    refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx ↦ ?_)
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [partialDeriv_avg hp hf δ k hk m x (dist_lt_of_mem_Icc hx δ)]
    ring
  have hbound : ∀ δ, eLpNorm (partialDeriv m (avg δ f) - w) P μ ≤
      eLpNorm (avg δ w - w) P μ + ENNReal.ofReal |(scl δ)⁻¹ ^ k - 1| * eLpNorm w P μ := by
    intro δ
    rw [eLpNorm_congr_ae (heq δ)]
    refine (eLpNorm_add_le (((continuous_avg δ hwi).aestronglyMeasurable.sub hw.1).const_smul _)
      (hw.1.const_smul _) hP1).trans (add_le_add ?_ ?_)
    · rw [eLpNorm_const_smul]
      refine (mul_le_of_le_one_left zero_le ?_)
      rw [Real.enorm_eq_ofReal_abs, ← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [abs_of_nonneg (by positivity [scl_pos δ])]
      exact pow_le_one₀ (inv_nonneg.2 (scl_pos δ).le) (inv_le_one_of_one_le₀ (one_lt_scl δ).le)
    · rw [eLpNorm_const_smul, Real.enorm_eq_ofReal_abs]
  have hlim : Tendsto (fun δ ↦ eLpNorm (avg δ w - w) P μ +
      ENNReal.ofReal |(scl δ)⁻¹ ^ k - 1| * eLpNorm w P μ) (𝓝[>] 0) (𝓝 0) := by
    have h1 := tendsto_eLpNorm_avg_sub hp hw
    have h2 : Tendsto (fun δ ↦ ENNReal.ofReal |(scl δ)⁻¹ ^ k - 1|) (𝓝[>] 0) (𝓝 0) := by
      have := ((tendsto_scl_inv_pow k).sub_const 1).abs
      simpa using ENNReal.tendsto_ofReal this
    have h3 := ENNReal.Tendsto.mul_const h2 (Or.inr hw.2.ne)
    rw [zero_mul] at h3
    simpa using h1.add h3
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le) hbound

theorem norm_arg_le {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {x y : Fin n → ℝ} (hx : x ∈ Icc 0 1)
    (hy : y ∈ Icc 0 1) : ‖x - ctr n - scl δ • (y - ctr n)‖ ≤ 5 := by
  rw [Icc_eq_closedBall, mem_closedBall, dist_eq_norm] at hx hy
  have hs : scl δ ≤ 9 := by unfold scl; rw [rad_of_pos hδ0]; linarith
  calc ‖x - ctr n - scl δ • (y - ctr n)‖ ≤ ‖x - ctr n‖ + ‖scl δ • (y - ctr n)‖ := norm_sub_le _ _
    _ = ‖x - ctr n‖ + scl δ * ‖y - ctr n‖ := by
        rw [norm_smul, Real.norm_of_nonneg (scl_pos δ).le]
    _ ≤ 1 / 2 + 9 * (1 / 2) := by gcongr
    _ = 5 := by norm_num

/-- For every `η > 0` some polynomial is within `2η` of `f` in `Lᵖ`, with all derivatives of order
`≤ r`. -/
theorem exists_poly_close {r : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : (Fin n → ℝ) → ℝ}
    (hf : IsAdmissible r p f) {η : ℝ} (hη : 0 < η) :
    ∃ Pol : MvPolynomial (Fin n) ℝ, ∀ k ≤ r, ∀ m : Fin k → Fin n,
      eLpNorm (partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m f)
        (ENNReal.ofReal p) (volume.restrict (Icc 0 1)) ≤ ENNReal.ofReal (2 * η) := by
  have := isFiniteMeasure_cube (n := n)
  set μ := volume.restrict (Icc (0 : Fin n → ℝ) 1)
  set P := ENNReal.ofReal p
  have hP1 : 1 ≤ P := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hp
  have hf0 : IntegrableOn f (Icc 0 1) := (hf.memLp 0 (Nat.zero_le r) Fin.elim0).integrable hP1
  -- the averaging step
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), (0 < δ ∧ δ < 1) ∧ ∀ k ∈ Finset.range (r + 1),
      ∀ m : Fin k → Fin n, eLpNorm (partialDeriv m (avg δ f) - partialDeriv m f) P μ ≤
        ENNReal.ofReal η := by
    refine ((eventually_mem_nhdsWithin (a := (0 : ℝ)) (s := Ioi 0)).and
      (nhdsWithin_le_nhds (gt_mem_nhds one_pos))).and ?_
    rw [Filter.eventually_all_finset]
    intro k hk
    rw [Filter.eventually_all]
    intro m
    exact (tendsto_eLpNorm_partialDeriv_avg hp hf
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)) m).eventually
        (ge_mem_nhds (ENNReal.ofReal_pos.2 hη))
  obtain ⟨δ, ⟨hδ0, hδ1⟩, hδ⟩ := hev.exists
  -- the polynomial step
  set s := scl δ
  set κ₀ : (Fin n → ℝ) → ℝ := fun z ↦ s ^ n * mol n δ z
  have hκ₀ : ContDiff ℝ ∞ κ₀ := contDiff_const.mul (contDiff_mol δ)
  have hκ₀c : HasCompactSupport κ₀ := ((bump n δ).hasCompactSupport_normed (μ := volume)).mul_left
  set C := ∫ y in Icc (0 : Fin n → ℝ) 1, |f y|
  have hC : 0 ≤ C := integral_nonneg fun y ↦ abs_nonneg _
  set η' := η / (C + 1)
  have hη' : 0 < η' := by positivity
  obtain ⟨K, hK⟩ := exists_mvPolynomial_approx hκ₀ hκ₀c 5 r hη'
  obtain ⟨Pol, hPol⟩ := exists_eval_eq_avgK K s hf0
  refine ⟨Pol, fun k hk m ↦ ?_⟩
  have hA := ScottishBook14.contDiff_partialDeriv (contDiff_eval K) m
  have hB := ScottishBook14.contDiff_partialDeriv hκ₀ m
  have hPd : partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) =
      avgK (partialDeriv m fun z ↦ MvPolynomial.eval z K) s f := by
    rw [show (fun x ↦ MvPolynomial.eval x Pol) = avgK (fun z ↦ MvPolynomial.eval z K) s f from
      funext hPol, partialDeriv_avgK (contDiff_eval K) s hf0 k m]
  have hGd : partialDeriv m (avg δ f) = avgK (partialDeriv m κ₀) s f := by
    rw [avg_eq_avgK, partialDeriv_avgK hκ₀ s hf0 k m]
  -- uniform closeness on the cube
  have hclose : ∀ x ∈ Icc (0 : Fin n → ℝ) 1,
      ‖(partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m (avg δ f)) x‖ ≤ η := by
    intro x hx
    have hg : Continuous fun y : Fin n → ℝ ↦ x - ctr n - s • (y - ctr n) := by fun_prop
    have i1 : IntegrableOn (fun y ↦ f y * partialDeriv m (fun z ↦ MvPolynomial.eval z K)
        (x - ctr n - s • (y - ctr n))) (Icc 0 1) :=
      hf0.mul_continuousOn (hA.continuous.comp hg).continuousOn isCompact_Icc
    have i2 : IntegrableOn (fun y ↦ f y * partialDeriv m κ₀ (x - ctr n - s • (y - ctr n)))
        (Icc 0 1) :=
      hf0.mul_continuousOn (hB.continuous.comp hg).continuousOn isCompact_Icc
    rw [Pi.sub_apply, hPd, hGd, avgK, avgK, ← integral_sub i1 i2]
    calc ‖∫ y in Icc 0 1, (f y * partialDeriv m (fun z ↦ MvPolynomial.eval z K)
          (x - ctr n - s • (y - ctr n)) - f y * partialDeriv m κ₀ (x - ctr n - s • (y - ctr n)))‖
        ≤ ∫ y in Icc 0 1, |f y| * η' := by
          refine norm_integral_le_of_norm_le (hf0.abs.mul_const _) ?_
          refine (ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy ↦ ?_)
          rw [← mul_sub, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hK k hk m _
            (mem_closedBall_zero_iff.2 (norm_arg_le hδ0 hδ1 hx hy))) (abs_nonneg _)
      _ = C * η' := integral_mul_const _ _
      _ ≤ η := by
          simp only [η']
          rw [mul_div_assoc', div_le_iff₀ (by positivity)]
          nlinarith
  have b1 : eLpNorm (partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m (avg δ f))
      P μ ≤ ENNReal.ofReal η := by
    refine (eLpNorm_le_of_ae_bound ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall hclose))).trans (le_of_eq ?_)
    simp [volume_cube]
  have b2 := hδ k (Finset.mem_range.2 (Nat.lt_succ_of_le hk)) m
  -- measurability
  have m1 : AEStronglyMeasurable (partialDeriv m (fun x ↦ MvPolynomial.eval x Pol)) μ := by
    rw [hPd]
    exact (ScottishBook14.contDiff_partialDeriv (contDiff_eval Pol) m).continuous
      |>.aestronglyMeasurable
      |>.congr (Eventually.of_forall fun x ↦ by rw [← hPd])
  have m2 : AEStronglyMeasurable (partialDeriv m (avg δ f)) μ := by
    have hc := ((continuous_const (y := (scl δ)⁻¹ ^ k)).mul
      (continuous_avg δ ((hf.memLp k hk m).integrable hP1))).aestronglyMeasurable (μ := μ)
    refine hc.congr ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun x hx ↦ ?_))
    exact (partialDeriv_avg hp hf δ k hk m x (dist_lt_of_mem_Icc hx δ)).symm
  have m3 : AEStronglyMeasurable (partialDeriv m f) μ := (hf.memLp k hk m).1
  have hsplit : partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m f =
      (partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m (avg δ f)) +
        (partialDeriv m (avg δ f) - partialDeriv m f) := by abel
  rw [hsplit]
  calc _ ≤ eLpNorm (partialDeriv m (fun x ↦ MvPolynomial.eval x Pol) - partialDeriv m (avg δ f)) P μ
        + eLpNorm (partialDeriv m (avg δ f) - partialDeriv m f) P μ :=
        eLpNorm_add_le (m1.sub m2) (m2.sub m3) hP1
    _ ≤ ENNReal.ofReal η + ENNReal.ofReal η := add_le_add b1 b2
    _ = ENNReal.ofReal (2 * η) := by rw [← ENNReal.ofReal_add hη.le hη.le, two_mul]

/-- The answer to Problem 14 for every exponent `p ≥ 1`: the hypothesis `p > 1` of the entry is
not needed. -/
theorem scottish_book_14.variants.one_le :
    ∀ (n r : ℕ) (p : ℝ), 1 ≤ p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible r p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs r p w f := by
  intro n r p hp f hf
  choose w hw using fun j : ℕ ↦ exists_poly_close hp hf (η := 1 / ((j : ℝ) + 1)) (by positivity)
  refine ⟨w, fun k hk m ↦ ?_⟩
  have hlim : Tendsto (fun j : ℕ ↦ ENNReal.ofReal (2 * (1 / ((j : ℝ) + 1)))) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat).const_mul (2 : ℝ)
    rw [mul_zero] at this
    simpa using ENNReal.tendsto_ofReal this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ ↦ zero_le)
    fun j ↦ hw j k hk m

/-- **Scottish Book Problem 14** (Schauder, Mazur): every function on the cube satisfying the
hypotheses of the entry for the order `r` and the exponent `p > 1` is the limit, in the mean of
order `p` together with all partial derivatives of order `≤ r`, of a sequence of polynomials. -/
theorem scottish_book_14 :
    ∀ (n r : ℕ) (p : ℝ), 1 < p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible r p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs r p w f :=
  fun n r p hp ↦ scottish_book_14.variants.one_le n r p hp.le

/-- The case `r = 1`, which the authors report having settled positively. -/
theorem scottish_book_14.variants.order_one :
    ∀ (n : ℕ) (p : ℝ), 1 < p → ∀ f : (Fin n → ℝ) → ℝ, IsAdmissible 1 p f →
      ∃ w : ℕ → MvPolynomial (Fin n) ℝ, TendstoWithDerivs 1 p w f :=
  fun n p hp f hf ↦ scottish_book_14 n 1 p hp f hf

example : type_of% Funktor.ScottishBook14.scottish_book_14 =
    type_of% _root_.ScottishBook14.scottish_book_14 := rfl

example : type_of% Funktor.ScottishBook14.scottish_book_14.variants.one_le =
    type_of% _root_.ScottishBook14.scottish_book_14.variants.one_le := rfl

example : type_of% Funktor.ScottishBook14.scottish_book_14.variants.order_one =
    type_of% _root_.ScottishBook14.scottish_book_14.variants.order_one := rfl

end Funktor.ScottishBook14
