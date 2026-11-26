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
import FormalConjecturesForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnLines.WeakDeriv
import FormalConjectures.ScottishBook.«14»

/-!
# Scottish Book Problem 14: the averaging operators (dilation and mollification at once)

For `δ > 0` let `s = 1 + 8δ` and let `ρ` be a smooth bump of integral `1` supported in the ball of
radius `δ`. The kernel `K(x, y) = sⁿ ρ(x - c - s (y - c))` (`c` the centre of the cube) averages a
function on the cube over a small ball around the point `c + (x - c) / s`; for `x` within `δ` of
the cube the kernel is supported, as a function of `y`, in the open cube. The average
`A w x = ∫_Q w(y) K(x, y) dy` therefore has derivatives `∂ᵢ (A w) = s⁻¹ A (∂ᵢ w)` near the cube, by
the weak derivative identity of `WeakDeriv`.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Funktor.ScottishBook14

variable {n : ℕ}

/-- The centre of the cube. -/
noncomputable def ctr (n : ℕ) : Fin n → ℝ := fun _ ↦ 1 / 2

/-- The radius, `δ` for positive `δ` (and `1` otherwise, to keep it positive). -/
noncomputable def rad (δ : ℝ) : ℝ := if 0 < δ then δ else 1

theorem rad_pos (δ : ℝ) : 0 < rad δ := by
  unfold rad; split_ifs with h <;> linarith

theorem rad_of_pos {δ : ℝ} (h : 0 < δ) : rad δ = δ := if_pos h

/-- The dilation factor `s = 1 + 8δ`. -/
noncomputable def scl (δ : ℝ) : ℝ := 1 + 8 * rad δ

theorem one_lt_scl (δ : ℝ) : 1 < scl δ := by unfold scl; linarith [rad_pos δ]

theorem scl_pos (δ : ℝ) : 0 < scl δ := zero_lt_one.trans (one_lt_scl δ)

/-- The bump of radius `rad δ`. -/
noncomputable def bump (n : ℕ) (δ : ℝ) : ContDiffBump (0 : Fin n → ℝ) :=
  ⟨rad δ / 2, rad δ, half_pos (rad_pos δ), half_lt_self (rad_pos δ)⟩

/-- The normalised bump. -/
noncomputable def mol (n : ℕ) (δ : ℝ) : (Fin n → ℝ) → ℝ := (bump n δ).normed volume

/-- The kernel `K(x, y) = sⁿ ρ(x - c - s (y - c))`. -/
noncomputable def ker (δ : ℝ) (x y : Fin n → ℝ) : ℝ :=
  scl δ ^ n * mol n δ (x - ctr n - scl δ • (y - ctr n))

/-- The average of `w` over the cube against the kernel. -/
noncomputable def avg (δ : ℝ) (w : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y in Icc 0 1, w y * ker δ x y

theorem Icc_eq_closedBall : (Icc 0 1 : Set (Fin n → ℝ)) = closedBall (ctr n) (1 / 2) := by
  ext x
  simp only [mem_Icc, mem_closedBall, dist_pi_le_iff (by norm_num : (0 : ℝ) ≤ 1 / 2),
    Real.dist_eq, abs_le, ctr, Pi.le_def, Pi.zero_apply, Pi.one_apply]
  constructor
  · rintro ⟨h0, h1⟩ i; constructor <;> linarith [h0 i, h1 i]
  · intro h; exact ⟨fun i ↦ by linarith [(h i).1], fun i ↦ by linarith [(h i).2]⟩

theorem pi_Ioo_eq_ball : (Set.pi univ fun _ ↦ Ioo (0 : ℝ) 1) = ball (ctr n) (1 / 2) := by
  ext x
  simp only [Set.mem_pi, mem_univ, true_implies, mem_Ioo, mem_ball,
    dist_pi_lt_iff (by norm_num : (0 : ℝ) < 1 / 2), Real.dist_eq, abs_lt, ctr]
  constructor
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]
  · intro h i; constructor <;> linarith [(h i).1, (h i).2]

/-- Near the cube the kernel at `(x, y)` vanishes unless `y` lies in the open ball of radius `1 / 2`
around the centre (the ball inscribed in the cube for the sup norm, i.e. the open cube itself). -/
theorem norm_sub_ctr_lt_of_ker_ne {δ : ℝ} {x y : Fin n → ℝ}
    (hx : dist x (ctr n) < 1 / 2 + rad δ)
    (hy : ‖x - ctr n - scl δ • (y - ctr n)‖ ≤ rad δ) : dist y (ctr n) < 1 / 2 := by
  rw [dist_eq_norm] at hx ⊢
  have h1 : scl δ * ‖y - ctr n‖ ≤ ‖x - ctr n‖ + rad δ := by
    have := norm_sub_norm_le (scl δ • (y - ctr n)) (x - ctr n)
    have h3 : ‖scl δ • (y - ctr n) - (x - ctr n)‖ = ‖x - ctr n - scl δ • (y - ctr n)‖ := by
      rw [← norm_neg, neg_sub]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (scl_pos δ), h3] at this
    linarith
  have h2 : scl δ * ‖y - ctr n‖ < scl δ * (1 / 2) := by
    unfold scl at h1 ⊢; linarith [rad_pos δ]
  exact lt_of_mul_lt_mul_left h2 (scl_pos δ).le

/-- For `x` near the cube, the kernel as a function of `y` is supported in the open cube. -/
theorem tsupport_ker_subset {δ : ℝ} {x : Fin n → ℝ} (hx : dist x (ctr n) < 1 / 2 + rad δ) :
    tsupport (ker δ x) ⊆ Set.pi univ fun _ ↦ Ioo 0 1 := by
  rw [pi_Ioo_eq_ball]
  intro y hy
  have hc : Continuous fun y : Fin n → ℝ ↦ x - ctr n - scl δ • (y - ctr n) := by fun_prop
  have h1 : tsupport (ker δ x) ⊆
      (fun y ↦ x - ctr n - scl δ • (y - ctr n)) ⁻¹' tsupport (mol n δ) := by
    refine (tsupport_mul_subset_right (f := fun _ ↦ scl δ ^ n)).trans ?_
    exact tsupport_comp_subset_preimage _ hc
  have h2 := h1 hy
  rw [mol, ContDiffBump.tsupport_normed_eq, mem_preimage, mem_closedBall, dist_zero_right] at h2
  rw [mem_ball]
  exact norm_sub_ctr_lt_of_ker_ne hx h2

theorem contDiff_mol (δ : ℝ) : ContDiff ℝ ∞ (mol n δ) := (bump n δ).contDiff_normed

theorem exists_bound_fderiv_mol (δ : ℝ) : ∃ C, ∀ z, ‖fderiv ℝ (mol n δ) z‖ ≤ C := by
  have hc : HasCompactSupport (fderiv ℝ (mol n δ)) :=
    ((bump n δ).hasCompactSupport_normed (μ := volume)).fderiv (𝕜 := ℝ)
  exact ((contDiff_mol δ).continuous_fderiv (by simp)).bounded_above_of_compact_support hc

theorem contDiff_ker (δ : ℝ) (x : Fin n → ℝ) : ContDiff ℝ ∞ (ker δ x) := by
  unfold ker
  exact contDiff_const.mul ((contDiff_mol δ).comp (by fun_prop))

theorem continuous_ker (δ : ℝ) (x : Fin n → ℝ) : Continuous (ker δ x) :=
  (contDiff_ker δ x).continuous

theorem hasCompactSupport_ker {δ : ℝ} {x : Fin n → ℝ} (hx : dist x (ctr n) < 1 / 2 + rad δ) :
    HasCompactSupport (ker δ x) :=
  IsCompact.of_isClosed_subset (isCompact_closedBall (ctr n) (1 / 2)) (isClosed_tsupport _)
    ((tsupport_ker_subset hx).trans (pi_Ioo_eq_ball.symm ▸ ball_subset_closedBall))

/-- The `x`-derivative of the kernel. -/
noncomputable def kerD (δ : ℝ) (x y v : Fin n → ℝ) : ℝ :=
  scl δ ^ n * fderiv ℝ (mol n δ) (x - ctr n - scl δ • (y - ctr n)) v

theorem continuous_kerD (δ : ℝ) (x v : Fin n → ℝ) : Continuous fun y ↦ kerD δ x y v := by
  unfold kerD
  exact continuous_const.mul ((((contDiff_mol δ).continuous_fderiv (by simp)).comp
    (by fun_prop)).clm_apply continuous_const)

theorem hasDerivAt_ker_line (δ : ℝ) (x y v : Fin n → ℝ) (r : ℝ) :
    HasDerivAt (fun r : ℝ ↦ ker δ (x + r • v) y) (kerD δ (x + r • v) y v) r := by
  unfold ker kerD
  have e : (fun r : ℝ ↦ x + r • v - ctr n - scl δ • (y - ctr n)) =
      fun r ↦ (x - ctr n - scl δ • (y - ctr n)) + r • v := by
    funext r; abel
  have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v - ctr n - scl δ • (y - ctr n)) v r := by
    rw [e]
    simpa using ((hasDerivAt_id r).smul_const v).const_add (x - ctr n - scl δ • (y - ctr n))
  have h2 := ((contDiff_mol (n := n) δ).differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt r h1
  exact h2.const_mul _

theorem lineDeriv_ker_right (δ : ℝ) (x y v : Fin n → ℝ) :
    lineDeriv ℝ (ker δ x) y v = -(scl δ * kerD δ x y v) := by
  have hA : HasFDerivAt (fun y : Fin n → ℝ ↦ x - ctr n - scl δ • (y - ctr n))
      (-(scl δ • ContinuousLinearMap.id ℝ (Fin n → ℝ))) y := by
    have := (((hasFDerivAt_id (𝕜 := ℝ) y).sub_const (ctr n)).const_smul (scl δ)).const_sub
      (x - ctr n)
    simpa using this
  have h := (((contDiff_mol (n := n) δ).differentiable (by simp) _).hasFDerivAt.comp y hA).const_mul
    (scl δ ^ n)
  have e : ker δ x =
      fun y ↦ scl δ ^ n * (mol n δ ∘ fun y ↦ x - ctr n - scl δ • (y - ctr n)) y := rfl
  rw [e, h.hasLineDerivAt v |>.lineDeriv]
  simp [kerD]
  ring

/-- Differentiation of the average under the integral sign. -/
theorem hasDerivAt_avg_line (δ : ℝ) {w : (Fin n → ℝ) → ℝ} (hw : IntegrableOn w (Icc 0 1))
    (x v : Fin n → ℝ) :
    HasDerivAt (fun r : ℝ ↦ avg δ w (x + r • v)) (∫ y in Icc 0 1, w y * kerD δ x y v) 0 := by
  obtain ⟨C, hC⟩ := exists_bound_fderiv_mol (n := n) δ
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc 0 1))
    (F := fun r y ↦ w y * ker δ (x + r • v) y) (F' := fun r y ↦ w y * kerD δ (x + r • v) y v)
    (x₀ := (0 : ℝ)) (s := univ) (bound := fun y ↦ ‖w y‖ * (scl δ ^ n * (C * ‖v‖)))
    univ_mem
    (Eventually.of_forall fun r ↦ hw.aestronglyMeasurable.mul
      (continuous_ker δ _).aestronglyMeasurable)
    (by simpa using
      (hw.mul_continuousOn (continuous_ker δ x).continuousOn isCompact_Icc).integrable)
    (hw.aestronglyMeasurable.mul (continuous_kerD δ _ v).aestronglyMeasurable)
    (Eventually.of_forall fun y r _ ↦ by
      rw [norm_mul]
      gcongr
      rw [kerD, norm_mul, norm_pow, Real.norm_eq_abs, abs_of_pos (scl_pos δ)]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (scl_pos δ).le n)
      exact ((fderiv ℝ (mol n δ) _).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v)))
    (hw.norm.mul_const _)
    (Eventually.of_forall fun y r _ ↦ (hasDerivAt_ker_line δ x y v r).const_mul (w y))
  simpa [avg] using key.2

theorem lineDeriv_avg (δ : ℝ) {w : (Fin n → ℝ) → ℝ} (hw : IntegrableOn w (Icc 0 1))
    (x v : Fin n → ℝ) :
    lineDeriv ℝ (avg δ w) x v = ∫ y in Icc 0 1, w y * kerD δ x y v :=
  (hasDerivAt_avg_line δ hw x v).deriv

/-- **The derivative of the average is the average of the derivative** (up to the factor `s⁻¹`),
near the cube, for a function absolutely continuous on lines. -/
theorem lineDeriv_avg_single {δ : ℝ} {u : (Fin n → ℝ) → ℝ} (i : Fin n)
    (hu : AbsolutelyContinuousOnLines u 0 1) (hui : IntegrableOn u (Icc 0 1))
    (hvi : IntegrableOn (fun x ↦ lineDeriv ℝ u x (Pi.single i 1)) (Icc 0 1))
    {x : Fin n → ℝ} (hx : dist x (ctr n) < 1 / 2 + rad δ) :
    lineDeriv ℝ (avg δ u) x (Pi.single i 1) =
      (scl δ)⁻¹ * avg δ (fun y ↦ lineDeriv ℝ u y (Pi.single i 1)) x := by
  have hA := AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg i hu hui hvi
    ((contDiff_ker δ x).of_le (by simp))
    (hasCompactSupport_ker hx) (tsupport_ker_subset hx)
  simp_rw [lineDeriv_ker_right] at hA
  rw [lineDeriv_avg δ hui, avg]
  have hs := (scl_pos δ).ne'
  have : ∫ y in Icc 0 1, u y * -(scl δ * kerD δ x y (Pi.single i 1)) =
      -scl δ * ∫ y in Icc 0 1, u y * kerD δ x y (Pi.single i 1) := by
    rw [← integral_const_mul]
    congr 1 with y
    ring
  rw [this] at hA
  field_simp
  linarith

theorem lineDeriv_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (g : E → ℝ) (x v : E) :
    lineDeriv ℝ (fun z ↦ a * g z) x v = a * lineDeriv ℝ g x v := by
  unfold lineDeriv
  exact deriv_const_mul_field a

/-- **Derivatives of the average of an admissible function**: near the cube,
`∂ₘ (A f) = s⁻ᵏ A (∂ₘ f)` for every multi-index `m` of order `k ≤ r`. -/
theorem partialDeriv_avg {r : ℕ} {p : ℝ} (hp : 1 ≤ p) {f : (Fin n → ℝ) → ℝ}
    (hf : ScottishBook14.IsAdmissible r p f) (δ : ℝ) :
    ∀ k ≤ r, ∀ m : Fin k → Fin n, ∀ x, dist x (ctr n) < 1 / 2 + rad δ →
      ScottishBook14.partialDeriv m (avg δ f) x =
        (scl δ)⁻¹ ^ k * avg δ (ScottishBook14.partialDeriv m f) x := by
  have : IsFiniteMeasure (volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
    isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
  have hint : ∀ k ≤ r, ∀ m : Fin k → Fin n,
      IntegrableOn (ScottishBook14.partialDeriv m f) (Icc 0 1) := fun k hk m ↦
    (hf.memLp k hk m).integrable (by simpa using hp)
  intro k
  induction k with
  | zero =>
    intro _ m x _
    simp [ScottishBook14.partialDeriv]
  | succ k ih =>
    intro hk m x hx
    have hev : ScottishBook14.partialDeriv (Fin.tail m) (avg δ f) =ᶠ[𝓝 x]
        fun z ↦ (scl δ)⁻¹ ^ k * avg δ (ScottishBook14.partialDeriv (Fin.tail m) f) z := by
      have : ball (ctr n) (1 / 2 + rad δ) ∈ 𝓝 x := isOpen_ball.mem_nhds hx
      filter_upwards [this] with z hz
      exact ih (by omega) (Fin.tail m) z hz
    have e : ScottishBook14.partialDeriv m (avg δ f) x = lineDeriv ℝ
        (ScottishBook14.partialDeriv (Fin.tail m) (avg δ f)) x (Pi.single (m 0) 1) := rfl
    rw [e, hev.lineDeriv_eq, lineDeriv_const_mul,
      lineDeriv_avg_single (m 0) (hf.absolutelyContinuousOnLines k (by omega) (Fin.tail m))
        (hint k (by omega) (Fin.tail m)) (hint (k + 1) hk m) hx, pow_succ]
    rw [mul_assoc]
    rfl

end Funktor.ScottishBook14
