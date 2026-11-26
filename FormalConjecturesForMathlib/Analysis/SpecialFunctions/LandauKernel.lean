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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Order.Group.Lattice
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The Landau kernels and polynomial approximation

The one-dimensional Landau kernel `(1 - t²)ᴺ` on `[-1, 1]` (and `0` outside) has mass at least
`3 / (4 √(N + 1))`, while its mass outside `[-e, e]` is at most `2 (1 - e²)ᴺ`
(`LandauKernel.tailMass_le`, since there the profile is at most `(1 - e²)ᴺ`:
`LandauKernel.profile_le_pow_of_le_abs`, `LandauKernel.indicator_le_abs_profile_le`); so the
proportion of mass outside `[-e, e]` tends to `0` (`LandauKernel.tailMass_div_mass_le`,
`tendsto_natCast_mul_pow_add_pow_of_abs_lt_one`). The mass bound `LandauKernel.mass_ge` compares
the profile with `3 / 4` on a short interval (`LandauKernel.three_div_four_le_profile`,
`LandauKernel.indicator_Icc_const_le_profile`, `integral_indicator_Icc_neg_const`). The
`n`-dimensional kernel at scale `R`
(`LandauKernel.kernel R N z = ∏ᵢ profile N (zᵢ / R) / (R · mass N)`) has mass `1` and is a
polynomial on the ball of radius `R`. Its mass where `d ≤ |zᵢ|` is the one-dimensional proportion
(`LandauKernel.integral_indicator_kernel`), by Fubini on a cylinder
(`MeasureTheory.integral_indicator_eval_preimage_prod`, from `Set.indicator_eval_preimage_prod`)
and the rescaled one-dimensional tail (`LandauKernel.integral_indicator_profile_div`). The mass
where `d ≤ ‖z‖` is at most `n` times that proportion (`LandauKernel.integral_tail_kernel_le`),
since this set is covered by the `n` cylinders
(`Set.indicator_le_sum_indicator_of_subset_biUnion`, `exists_le_norm_apply_of_le_pi_norm`). Hence:

* `LandauKernel.eventually_norm_conv_sub_le` (and the scalar form
  `LandauKernel.eventually_abs_conv_sub_le`): the Landau kernels are an approximate identity,
  uniformly for a continuous function with compact support and values in a Banach space. For one
  kernel (`LandauKernel.norm_conv_sub_le`), `∫ K • ψ(x - ·) - ψ x = ∫ K • (ψ(x - ·) - ψ x)`
  (`MeasureTheory.integral_smul_sub_const_of_integral_eq_one`,
  `LandauKernel.integrable_kernel_smul_comp_sub`), the integrand is bounded pointwise
  (`LandauKernel.norm_kernel_smul_sub_le`) and the bound is integrated
  (`LandauKernel.integral_mul_kernel_add_tail_le`);
* `MvPolynomial.exists_eval_eq_integral`: integrating a polynomial in `x - a(y)` against an
  integrable weight on a compact set gives a polynomial in `x`, by induction on the polynomial
  (`MvPolynomial.integrableOn_mul_eval_comp`, `MvPolynomial.setIntegral_mul_eval_add`,
  `MvPolynomial.setIntegral_mul_eval_sub_mul_X`);
* `LandauKernel.exists_eqOn_conv`: the convolution of a continuous function supported in the
  closed ball of radius `R₁` with the kernel at scale `R` is a polynomial on the ball of radius
  `R - R₁`;
* `MvPolynomial.exists_abs_eval_sub_le_of_hasCompactSupport`: a continuous compactly supported
  function on `ℝⁿ` is uniformly approximated by polynomials on every closed ball (the Weierstrass
  theorem in Landau's form). Differentiating under the integral sign, the same convolutions give
  approximation in `Cʳ` (`LandauKernelContDiff`).
-/

@[expose] public section

open Set Filter Topology MeasureTheory Metric

/- ### Indicators of cylinders against product functions -/

/-- The indicator of the cylinder `{z | z i ∈ s}` applied to a product `∏ j, g j (z j)` is again
a product, whose `i`-th factor is replaced by its indicator on `s`. -/
theorem Set.indicator_eval_preimage_prod {ι 𝕜 : Type*} [Fintype ι] [DecidableEq ι]
    [CommMonoidWithZero 𝕜] {E : ι → Type*} (g : (j : ι) → E j → 𝕜) (i : ι) (s : Set (E i))
    (z : (j : ι) → E j) :
    (Function.eval i ⁻¹' s).indicator (fun z ↦ ∏ j, g j (z j)) z =
      ∏ j, Function.update g i (s.indicator (g i)) j (z j) := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl fun j hj ↦
      congrFun (Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _) (z j)]
  by_cases h : z i ∈ s
  · rw [indicator_of_mem (show z ∈ Function.eval i ⁻¹' s from h), indicator_of_mem h,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  · rw [indicator_of_notMem (show z ∉ Function.eval i ⁻¹' s from h), indicator_of_notMem h,
      zero_mul]

/-- **Fubini for a cylinder**: the integral of a product `∏ j, g j (z j)` over the cylinder
`{z | z i ∈ s}` for a product measure is the integral of `g i` over `s` times the integrals of the
other factors. -/
theorem MeasureTheory.integral_indicator_eval_preimage_prod {ι 𝕜 : Type*} [Fintype ι]
    [DecidableEq ι] [RCLike 𝕜] {E : ι → Type*} {mE : (j : ι) → MeasurableSpace (E j)}
    {μ : (j : ι) → Measure (E j)} [∀ j, SigmaFinite (μ j)] (g : (j : ι) → E j → 𝕜) (i : ι)
    (s : Set (E i)) :
    ∫ z, (Function.eval i ⁻¹' s).indicator (fun z ↦ ∏ j, g j (z j)) z ∂Measure.pi μ =
      (∫ t, s.indicator (g i) t ∂μ i) * ∏ j ∈ Finset.univ.erase i, ∫ t, g j t ∂μ j := by
  simp_rw [indicator_eval_preimage_prod, integral_fintype_prod_eq_prod]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/- ### Covering a set by finitely many sets -/

/-- If `t` is covered by the sets `u i`, `i ∈ s`, the indicator of `t` of a nonnegative function
is at most the sum of its indicators of the `u i`. -/
theorem Set.indicator_le_sum_indicator_of_subset_biUnion {ι α M : Type*} [AddCommMonoid M]
    [PartialOrder M] [IsOrderedAddMonoid M] (s : Finset ι) {f : α → M} (hf : 0 ≤ f)
    {t : Set α} {u : ι → Set α} (h : t ⊆ ⋃ i ∈ s, u i) (x : α) :
    t.indicator f x ≤ ∑ i ∈ s, (u i).indicator f x := by
  by_cases hx : x ∈ t
  · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (h hx)
    rw [indicator_of_mem hx, ← indicator_of_mem hxi f]
    exact Finset.single_le_sum (f := fun i ↦ (u i).indicator f x)
      (fun j _ ↦ indicator_nonneg (fun y _ ↦ hf y) x) hi
  · rw [indicator_of_notMem hx]
    exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun y _ ↦ hf y) x

/-- If `0 < d ≤ ‖z‖` for the sup norm on a finite product, then `d ≤ ‖z i‖` for some `i`. -/
theorem exists_le_norm_apply_of_le_pi_norm {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, SeminormedAddCommGroup (E i)] {d : ℝ} (hd : 0 < d) {z : (i : ι) → E i}
    (h : d ≤ ‖z‖) : ∃ i, d ≤ ‖z i‖ := by
  by_contra hc
  push Not at hc
  exact ((pi_norm_lt_iff hd).2 hc).not_ge h

/- ### The Landau kernels -/

namespace LandauKernel

/-- The one-dimensional Landau kernel (not normalised). -/
noncomputable def profile (N : ℕ) (t : ℝ) : ℝ :=
  (Icc (-1 : ℝ) 1).indicator (fun t ↦ (1 - t ^ 2) ^ N) t

theorem sq_le_one_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) : t ^ 2 ≤ 1 := by
  nlinarith [ht.1, ht.2]

theorem profile_nonneg (N : ℕ) (t : ℝ) : 0 ≤ profile N t := by
  unfold profile
  by_cases ht : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem ht]; exact pow_nonneg (by linarith [sq_le_one_of_mem_Icc ht]) N
  · rw [indicator_of_notMem ht]

theorem integrable_profile (N : ℕ) : Integrable (profile N) :=
  ((continuous_const.sub (continuous_pow 2)).pow N).integrableOn_Icc.integrable_indicator
    measurableSet_Icc

/-- The mass of the Landau kernel. -/
noncomputable def mass (N : ℕ) : ℝ := ∫ t, profile N t

/-- **Bernoulli bound for the Landau profile**: if `t ∈ [-1, 1]` and `N t² ≤ 1 / 4`, then
`3 / 4 ≤ profile N t`. -/
theorem three_div_four_le_profile {N : ℕ} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1)
    (hNt : (N : ℝ) * t ^ 2 ≤ 1 / 4) : 3 / 4 ≤ profile N t := by
  rw [profile, indicator_of_mem ht]
  calc (3 / 4 : ℝ) ≤ 1 + N * -t ^ 2 := by linarith
    _ ≤ (1 + -t ^ 2) ^ N := one_add_mul_le_pow (by linarith [sq_le_one_of_mem_Icc ht]) N
    _ = (1 - t ^ 2) ^ N := by ring

/-- If `a ≤ 1` and `N a² ≤ 1 / 4`, the Landau profile dominates the constant `3 / 4` on
`[-a, a]`. -/
theorem indicator_Icc_const_le_profile {N : ℕ} {a : ℝ} (ha : a ≤ 1)
    (hNa : (N : ℝ) * a ^ 2 ≤ 1 / 4) : (Icc (-a) a).indicator (fun _ ↦ (3 / 4 : ℝ)) ≤ profile N := by
  intro t
  by_cases ht : t ∈ Icc (-a) a
  · rw [indicator_of_mem ht]
    refine three_div_four_le_profile ⟨by linarith [ht.1], by linarith [ht.2]⟩ ?_
    have : t ^ 2 ≤ a ^ 2 := by nlinarith [ht.1, ht.2]
    nlinarith [N.cast_nonneg (α := ℝ)]
  · rw [indicator_of_notMem ht]; exact profile_nonneg N t

/-- The integral of a constant `c` over the symmetric interval `[-a, a]` is `2 a c`. -/
theorem _root_.integral_indicator_Icc_neg_const {a : ℝ} (ha : 0 ≤ a) (c : ℝ) :
    ∫ t, (Icc (-a) a).indicator (fun _ ↦ c) t = 2 * a * c := by
  rw [integral_indicator_const _ measurableSet_Icc, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
  ring

theorem mass_ge (N : ℕ) : 3 / (4 * √(N + 1)) ≤ mass N := by
  have hs : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  set a := 1 / (2 * √((N : ℝ) + 1))
  have hsq : √((N : ℝ) + 1) ^ 2 = N + 1 := Real.sq_sqrt (by positivity)
  have ha1 : a ≤ 1 := by
    have : 1 ≤ √((N : ℝ) + 1) := Real.one_le_sqrt.2 (by linarith [N.cast_nonneg (α := ℝ)])
    rw [div_le_one (by positivity)]; linarith
  have ha2 : (N : ℝ) * a ^ 2 ≤ 1 / 4 := by
    have : a ^ 2 * (4 * (N + 1)) = 1 := by
      simp only [a, div_pow, mul_pow, hsq]; field_simp; norm_num
    nlinarith [N.cast_nonneg (α := ℝ)]
  calc 3 / (4 * √(N + 1)) = ∫ t, (Icc (-a) a).indicator (fun _ ↦ (3 / 4 : ℝ)) t := by
        rw [integral_indicator_Icc_neg_const (by positivity)]; simp only [a]; field_simp
    _ ≤ mass N := integral_mono
        ((integrableOn_const (C := (3 / 4 : ℝ)) (by simp)).integrable_indicator measurableSet_Icc)
        (integrable_profile N) (indicator_Icc_const_le_profile ha1 ha2)

theorem mass_pos (N : ℕ) : 0 < mass N := lt_of_lt_of_le (by positivity) (mass_ge N)

/-- The mass outside `[-e, e]`. -/
noncomputable def tailMass (N : ℕ) (e : ℝ) : ℝ := ∫ t, {t : ℝ | e ≤ |t|}.indicator (profile N) t

theorem measurableSet_le_abs (e : ℝ) : MeasurableSet {t : ℝ | e ≤ |t|} :=
  measurableSet_le measurable_const measurable_abs

theorem tailMass_nonneg (N : ℕ) (e : ℝ) : 0 ≤ tailMass N e :=
  integral_nonneg fun t ↦ indicator_nonneg (fun t _ ↦ profile_nonneg N t) t

/-- On `{t | e ≤ |t|}` with `0 ≤ e ≤ 1`, the Landau profile is at most `(1 - e²)ᴺ`. -/
theorem profile_le_pow_of_le_abs {e t : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (ht : e ≤ |t|) (N : ℕ) :
    profile N t ≤ (1 - e ^ 2) ^ N := by
  have hq : 0 ≤ 1 - e ^ 2 := by nlinarith
  by_cases ht1 : t ∈ Icc (-1 : ℝ) 1
  · rw [profile, indicator_of_mem ht1]
    have : e ^ 2 ≤ t ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ he ht 2
    exact pow_le_pow_left₀ (by linarith [sq_le_one_of_mem_Icc ht1]) (by linarith) N
  · rw [profile, indicator_of_notMem ht1]
    exact pow_nonneg hq N

/-- For `0 ≤ e ≤ 1`, the Landau profile outside `(-e, e)` is dominated by the constant
`(1 - e²)ᴺ` on `[-1, 1]`. -/
theorem indicator_le_abs_profile_le {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (N : ℕ) :
    {t : ℝ | e ≤ |t|}.indicator (profile N) ≤
      (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 - e ^ 2) ^ N) := by
  intro t
  by_cases ht1 : t ∈ Icc (-1 : ℝ) 1
  · rw [indicator_of_mem ht1 (f := fun _ ↦ (1 - e ^ 2) ^ N)]
    by_cases ht : t ∈ {t : ℝ | e ≤ |t|}
    · rw [indicator_of_mem ht]; exact profile_le_pow_of_le_abs he he1 ht N
    · rw [indicator_of_notMem ht]; exact pow_nonneg (by nlinarith) N
  · rw [indicator_of_notMem ht1 (f := fun _ ↦ (1 - e ^ 2) ^ N)]
    exact (indicator_le_self' (fun t _ ↦ profile_nonneg N t) t).trans
      (by rw [profile, indicator_of_notMem ht1])

theorem tailMass_le {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (N : ℕ) :
    tailMass N e ≤ 2 * (1 - e ^ 2) ^ N := by
  calc tailMass N e ≤ ∫ t, (Icc (-1 : ℝ) 1).indicator (fun _ ↦ (1 - e ^ 2) ^ N) t :=
        integral_mono ((integrable_profile N).indicator (measurableSet_le_abs e))
          ((integrableOn_const (by simp)).integrable_indicator measurableSet_Icc)
          (indicator_le_abs_profile_le he he1 N)
    _ = 2 * (1 - e ^ 2) ^ N := by rw [integral_indicator_Icc_neg_const zero_le_one, mul_one]

/-- For `|q| < 1`, the sequence `N qᴺ + qᴺ` tends to `0`. -/
theorem _root_.tendsto_natCast_mul_pow_add_pow_of_abs_lt_one {q : ℝ} (hq : |q| < 1) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N + q ^ N) atTop (𝓝 0) := by
  simpa using (by simpa using tendsto_pow_const_mul_const_pow_of_abs_lt_one 1 hq :
    Tendsto (fun N : ℕ ↦ (N : ℝ) * q ^ N) atTop (𝓝 0)).add
      (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hq)

/-- **Explicit concentration bound**: for `0 ≤ e ≤ 1`, the proportion of mass of the Landau
kernel outside `[-e, e]` is at most `8 / 3 (N qᴺ + qᴺ)` with `q = 1 - e²`. -/
theorem tailMass_div_mass_le {e : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (N : ℕ) :
    tailMass N e / mass N ≤ 8 / 3 * ((N : ℝ) * (1 - e ^ 2) ^ N + (1 - e ^ 2) ^ N) := by
  set q := 1 - e ^ 2
  have hq0 : 0 ≤ q := by nlinarith
  have hs : 0 < √((N : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
  have hs1 : √((N : ℝ) + 1) ≤ N + 1 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [N.cast_nonneg (α := ℝ)]
  rw [div_le_iff₀ (mass_pos N)]
  calc tailMass N e ≤ 2 * q ^ N := tailMass_le he he1 N
    _ ≤ 8 / 3 * ((N : ℝ) * q ^ N + q ^ N) * (3 / (4 * √(N + 1))) := by
        rw [show 8 / 3 * ((N : ℝ) * q ^ N + q ^ N) * (3 / (4 * √(N + 1))) =
          2 * q ^ N * ((N + 1) / √(N + 1)) by field_simp; ring]
        have : 1 ≤ ((N : ℝ) + 1) / √(N + 1) := by rw [le_div_iff₀ hs]; linarith
        nlinarith [pow_nonneg hq0 N]
    _ ≤ 8 / 3 * ((N : ℝ) * q ^ N + q ^ N) * mass N := by
        gcongr
        exact mass_ge N

/-- **The Landau kernel concentrates**: the proportion of mass outside `[-e, e]` tends to `0`. -/
theorem tendsto_tailMass_div {e : ℝ} (he : 0 < e) (he1 : e ≤ 1) :
    Tendsto (fun N ↦ tailMass N e / mass N) atTop (𝓝 0) := by
  have hq : |1 - e ^ 2| < 1 := by rw [abs_lt]; constructor <;> nlinarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using (tendsto_natCast_mul_pow_add_pow_of_abs_lt_one hq).const_mul (8 / 3))
    (fun N ↦ div_nonneg (tailMass_nonneg N e) (mass_pos N).le) (tailMass_div_mass_le he.le he1)

variable {n : ℕ}

/-- The `n`-dimensional Landau kernel at scale `R`, normalised to mass `1`. -/
noncomputable def kernel (R : ℝ) (N : ℕ) (z : Fin n → ℝ) : ℝ :=
  ∏ i, profile N (z i / R) / (R * mass N)

theorem kernel_nonneg {R : ℝ} (hR : 0 < R) (N : ℕ) (z : Fin n → ℝ) : 0 ≤ kernel R N z :=
  Finset.prod_nonneg fun _ _ ↦ div_nonneg (profile_nonneg _ _) (mul_pos hR (mass_pos N)).le

theorem integral_profile_div {R : ℝ} (hR : 0 < R) (N : ℕ) :
    ∫ t, profile N (t / R) / (R * mass N) = 1 := by
  rw [integral_div, Measure.integral_comp_div (profile N) R, abs_of_pos hR, smul_eq_mul, ← mass]
  field_simp [(mass_pos N).ne']

theorem integral_kernel {R : ℝ} (hR : 0 < R) (N : ℕ) : ∫ z, kernel (n := n) R N z = 1 := by
  unfold kernel
  rw [volume_pi, integral_fintype_prod_eq_prod (fun _ t ↦ profile N (t / R) / (R * mass N))]
  simp [integral_profile_div hR]

theorem integrable_kernel {R : ℝ} (hR : 0 < R) (N : ℕ) : Integrable (kernel (n := n) R N) := by
  by_contra h
  have := integral_kernel (n := n) hR N
  rw [integral_undef h] at this
  exact zero_ne_one this

/-- The tail of the rescaled one-dimensional kernel `t ↦ profile N (t / R) / (R · mass N)` outside
`(-d, d)` is the proportion `tailMass N (d / R) / mass N`. -/
theorem integral_indicator_profile_div {R : ℝ} (hR : 0 < R) (d : ℝ) (N : ℕ) :
    ∫ t, {t : ℝ | d ≤ |t|}.indicator (fun t ↦ profile N (t / R) / (R * mass N)) t =
      tailMass N (d / R) / mass N := by
  have h : ∀ t : ℝ, {t : ℝ | d ≤ |t|}.indicator (fun t ↦ profile N (t / R) / (R * mass N)) t =
      {u : ℝ | d / R ≤ |u|}.indicator (profile N) (t / R) / (R * mass N) := fun t ↦ by
    have hiff : d ≤ |t| ↔ d / R ≤ |t / R| := by
      rw [abs_div, abs_of_pos hR, div_le_div_iff_of_pos_right hR]
    by_cases ht : d ≤ |t|
    · rw [indicator_of_mem (show t ∈ {t : ℝ | d ≤ |t|} from ht),
        indicator_of_mem (show t / R ∈ {u : ℝ | d / R ≤ |u|} from hiff.1 ht)]
    · rw [indicator_of_notMem (show t ∉ {t : ℝ | d ≤ |t|} from ht),
        indicator_of_notMem (show t / R ∉ {u : ℝ | d / R ≤ |u|} from mt hiff.2 ht), zero_div]
  simp_rw [h]
  rw [integral_div,
    Measure.integral_comp_div (fun u ↦ {u : ℝ | d / R ≤ |u|}.indicator (profile N) u) R,
    abs_of_pos hR, smul_eq_mul, ← tailMass]
  field_simp [(mass_pos N).ne']

theorem integral_indicator_kernel {R : ℝ} (hR : 0 < R) {d : ℝ} (N : ℕ) (i : Fin n) :
    ∫ z, {z : Fin n → ℝ | d ≤ |z i|}.indicator (kernel R N) z = tailMass N (d / R) / mass N := by
  rw [volume_pi]
  refine (integral_indicator_eval_preimage_prod (E := fun _ ↦ ℝ) (μ := fun _ ↦ volume)
    (fun _ t ↦ profile N (t / R) / (R * mass N)) i {t : ℝ | d ≤ |t|}).trans ?_
  rw [integral_indicator_profile_div hR]
  simp [integral_profile_div hR]

/-- **The tail of the `n`-dimensional Landau kernel** is at most `n` times the one-dimensional
proportion. -/
theorem integral_tail_kernel_le {R : ℝ} (hR : 0 < R) {d : ℝ} (hd : 0 < d) (N : ℕ) :
    ∫ z, {z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N) z ≤
      n * (tailMass N (d / R) / mass N) := by
  have hm : ∀ i : Fin n, MeasurableSet {z : Fin n → ℝ | d ≤ |z i|} := fun i ↦
    measurableSet_le measurable_const (measurable_pi_apply i).abs
  have hle : ∀ z, {z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N) z ≤
      ∑ i, {z : Fin n → ℝ | d ≤ |z i|}.indicator (kernel R N) z :=
    indicator_le_sum_indicator_of_subset_biUnion _ (kernel_nonneg hR N) fun z hz ↦ by
      obtain ⟨i, hi⟩ := exists_le_norm_apply_of_le_pi_norm hd hz
      exact mem_iUnion₂.2 ⟨i, Finset.mem_univ i, show d ≤ |z i| from hi⟩
  calc ∫ z, {z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N) z
      ≤ ∫ z, ∑ i, {z : Fin n → ℝ | d ≤ |z i|}.indicator (kernel R N) z :=
        integral_mono ((integrable_kernel hR N).indicator
          (measurableSet_le measurable_const measurable_norm))
          (integrable_finsetSum _ fun i _ ↦ (integrable_kernel hR N).indicator (hm i)) hle
    _ = ∑ _i : Fin n, tailMass N (d / R) / mass N := by
        rw [integral_finsetSum _ fun i _ ↦ (integrable_kernel hR N).indicator (hm i)]
        exact Finset.sum_congr rfl fun i _ ↦ integral_indicator_kernel hR N i
    _ = n * (tailMass N (d / R) / mass N) := by simp

/-- Pointwise bound for the approximate identity: if `‖ψ‖ ≤ M` and `ψ` moves by less than `ε` over
distances `< d`, then `‖K z • (ψ (x - z) - ψ x)‖ ≤ ε K z + 2 M K z 1_{d ≤ ‖z‖}`. -/
theorem norm_kernel_smul_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : (Fin n → ℝ) → F} {R : ℝ} (hR : 0 < R) (N : ℕ) {M : ℝ} (hM : ∀ z, ‖ψ z‖ ≤ M) {d ε : ℝ}
    (hd : 0 < d) (hψd : ∀ {a b}, dist a b < d → dist (ψ a) (ψ b) < ε) (x z : Fin n → ℝ) :
    ‖kernel R N z • (ψ (x - z) - ψ x)‖ ≤
      ε * kernel R N z + 2 * M * {z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N) z := by
  have hLz := kernel_nonneg hR N z
  rw [norm_smul, Real.norm_of_nonneg hLz]
  by_cases hz : d ≤ ‖z‖
  · rw [indicator_of_mem (show z ∈ {z : Fin n → ℝ | d ≤ ‖z‖} from hz)]
    have hε : 0 < ε := by simpa using hψd (a := x) (b := x) (by simpa using hd)
    have : ‖ψ (x - z) - ψ x‖ ≤ 2 * M := by
      have := norm_sub_le (ψ (x - z)) (ψ x); linarith [hM (x - z), hM x]
    nlinarith [norm_nonneg (ψ (x - z) - ψ x), mul_nonneg hε.le hLz]
  · rw [indicator_of_notMem (show z ∉ {z : Fin n → ℝ | d ≤ ‖z‖} from hz), mul_zero, add_zero]
    have := hψd (show dist (x - z) x < d by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]; exact not_le.1 hz)
    rw [dist_eq_norm] at this
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right this.le hLz

/-- If `K` is integrable with integral `1`, then `∫ K • (g - c) = ∫ K • g - c`: subtracting a
constant commutes with averaging against `K`. -/
theorem _root_.MeasureTheory.integral_smul_sub_const_of_integral_eq_one {α F : Type*}
    [MeasurableSpace α] {μ : Measure α} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {K : α → ℝ} (hK : Integrable K μ) (hK1 : ∫ a, K a ∂μ = 1) {g : α → F}
    (hg : Integrable (fun a ↦ K a • g a) μ) (c : F) :
    ∫ a, K a • (g a - c) ∂μ = (∫ a, K a • g a ∂μ) - c := by
  simp_rw [smul_sub]
  rw [integral_sub hg (hK.smul_const _), integral_smul_const, hK1, one_smul]

/-- The kernel at scale `R` times a translate of a continuous bounded function is integrable. -/
theorem integrable_kernel_smul_comp_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {ψ : (Fin n → ℝ) → F} (hψ : Continuous ψ) {R : ℝ} (hR : 0 < R) (N : ℕ) {M : ℝ}
    (hM : ∀ z, ‖ψ z‖ ≤ M) (x : Fin n → ℝ) :
    Integrable fun z ↦ kernel R N z • ψ (x - z) :=
  (integrable_kernel hR N).smul_of_top_left (memLp_top_of_bound
    (hψ.comp (by fun_prop)).aestronglyMeasurable M (Eventually.of_forall fun z ↦ hM _))

/-- Integral of the majorant in `norm_kernel_smul_sub_le`: for `0 ≤ M`,
`∫ (ε K + 2 M K 1_{d ≤ ‖z‖}) ≤ ε + 2 M n` times the tail proportion beyond `d / R`. -/
theorem integral_mul_kernel_add_tail_le {R : ℝ} (hR : 0 < R) {d : ℝ} (hd : 0 < d) (N : ℕ)
    (ε : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∫ z, (ε * kernel R N z + 2 * M * {z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N) z) ≤
      ε + 2 * M * (n * (tailMass N (d / R) / mass N)) := by
  have hL := integrable_kernel (n := n) hR N
  have hT : Integrable ({z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N)) :=
    hL.indicator (measurableSet_le measurable_const measurable_norm)
  rw [integral_add (hL.const_mul _) (hT.const_mul _), integral_const_mul, integral_const_mul,
    integral_kernel hR, mul_one]
  gcongr
  exact integral_tail_kernel_le hR hd N

/-- One kernel of the approximate identity: if `‖ψ‖ ≤ M` and `ψ` moves by less than `ε` over
distances `< d`, the convolution with the kernel at scale `R` differs from `ψ` by at most
`ε + 2 M n` times the tail proportion of the one-dimensional kernel beyond `d / R`. -/
theorem norm_conv_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : (Fin n → ℝ) → F} (hψ : Continuous ψ) {R : ℝ} (hR : 0 < R) (N : ℕ)
    {M : ℝ} (hM : ∀ z, ‖ψ z‖ ≤ M) {d ε : ℝ} (hd : 0 < d)
    (hψd : ∀ {a b}, dist a b < d → dist (ψ a) (ψ b) < ε) (x : Fin n → ℝ) :
    ‖(∫ z, kernel R N z • ψ (x - z)) - ψ x‖ ≤
      ε + 2 * M * (n * (tailMass N (d / R) / mass N)) := by
  have hL := integrable_kernel (n := n) hR N
  have hT : Integrable ({z : Fin n → ℝ | d ≤ ‖z‖}.indicator (kernel R N)) :=
    hL.indicator (measurableSet_le measurable_const measurable_norm)
  rw [← integral_smul_sub_const_of_integral_eq_one hL (integral_kernel hR N)
    (integrable_kernel_smul_comp_sub hψ hR N hM x)]
  exact (norm_integral_le_of_norm_le ((hL.const_mul ε).add (hT.const_mul (2 * M)))
    (Eventually.of_forall fun z ↦ norm_kernel_smul_sub_le hR N hM hd hψd x z)).trans
    (integral_mul_kernel_add_tail_le hR hd N ε ((norm_nonneg _).trans (hM 0)))

/-- **The Landau kernels are an approximate identity** for continuous compactly supported
functions with values in a normed space, uniformly. -/
theorem eventually_norm_conv_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {ψ : (Fin n → ℝ) → F} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ x, ‖(∫ z, kernel R N z • ψ (x - z)) - ψ x‖ ≤ η := by
  obtain ⟨M₀, hM₀⟩ := hψ.bounded_above_of_compact_support hψc
  have hM : ∀ z, ‖ψ z‖ ≤ max M₀ 0 := fun z ↦ (hM₀ z).trans (le_max_left _ _)
  obtain ⟨d, hd, hψd⟩ := Metric.uniformContinuous_iff.1
    (hψc.uniformContinuous_of_continuous hψ) (η / 2) (by positivity)
  have hd' : 0 < min d R := lt_min hd hR
  have hT := (tendsto_tailMass_div (div_pos hd' hR)
    ((div_le_one hR).2 (min_le_right _ _))).const_mul ((n : ℝ) * (2 * max M₀ 0))
  rw [mul_zero] at hT
  filter_upwards [hT.eventually (ge_mem_nhds (half_pos hη))] with N hN x
  have := norm_conv_sub_le hψ hR N hM hd' (fun h ↦ hψd (h.trans_le (min_le_left _ _))) x
  nlinarith [hN]

/-- **The Landau kernels are an approximate identity**, uniformly for a continuous function with
compact support. -/
theorem eventually_abs_conv_sub_le {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) {R : ℝ} (hR : 0 < R) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ x, |(∫ z, ψ (x - z) * kernel R N z) - ψ x| ≤ η := by
  filter_upwards [eventually_norm_conv_sub_le hψ hψc hR hη] with N hN x
  simpa only [smul_eq_mul, mul_comm (kernel R N _), Real.norm_eq_abs] using hN x

end LandauKernel

/- ### Integrals of polynomials against a weight -/

section IntegralEval

variable {X σ : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [T2Space X] {μ : Measure X} {S : Set X} {h : X → ℝ}

/-- A polynomial evaluated along a continuous map, times a weight integrable on a compact set, is
integrable on that set. -/
theorem MvPolynomial.integrableOn_mul_eval_comp (K : MvPolynomial σ ℝ) (hS : IsCompact S)
    (hh : IntegrableOn h S μ) {f : X → σ → ℝ} (hf : Continuous f) :
    IntegrableOn (fun y ↦ h y * MvPolynomial.eval (f y) K) S μ :=
  hh.mul_continuousOn ((MvPolynomial.continuous_eval K).comp hf).continuousOn hS

/-- The integral of a sum of polynomials evaluated along a continuous map against a weight on a
compact set is the sum of the integrals. -/
theorem MvPolynomial.setIntegral_mul_eval_add (p q : MvPolynomial σ ℝ) (hS : IsCompact S)
    (hh : IntegrableOn h S μ) {f : X → σ → ℝ} (hf : Continuous f) :
    ∫ y in S, h y * MvPolynomial.eval (f y) (p + q) ∂μ =
      (∫ y in S, h y * MvPolynomial.eval (f y) p ∂μ) +
        ∫ y in S, h y * MvPolynomial.eval (f y) q ∂μ := by
  simp only [map_add, mul_add]
  exact integral_add (p.integrableOn_mul_eval_comp hS hh hf) (q.integrableOn_mul_eval_comp hS hh hf)

/-- Multiplying a polynomial by `X i` and evaluating at `x - a(y)` splits the integral against a
weight into `x i` times the old integral minus the integral against the weight `h · aᵢ`. -/
theorem MvPolynomial.setIntegral_mul_eval_sub_mul_X (p : MvPolynomial σ ℝ) (i : σ)
    (hS : IsCompact S) (hh : IntegrableOn h S μ) {a : X → σ → ℝ} (ha : Continuous a)
    (x : σ → ℝ) :
    ∫ y in S, h y * MvPolynomial.eval (x - a y) (p * MvPolynomial.X i) ∂μ =
      x i * (∫ y in S, h y * MvPolynomial.eval (x - a y) p ∂μ) -
        ∫ y in S, h y * a y i * MvPolynomial.eval (x - a y) p ∂μ := by
  have hai : Continuous fun y ↦ a y i := (continuous_apply i).comp ha
  have hx : Continuous fun y ↦ x - a y := by fun_prop
  rw [← integral_const_mul, ← integral_sub ((p.integrableOn_mul_eval_comp hS hh hx).const_mul _)
    (p.integrableOn_mul_eval_comp hS (hh.mul_continuousOn hai.continuousOn hS) hx)]
  congr 1 with y
  simp only [map_mul, MvPolynomial.eval_X, Pi.sub_apply]
  ring

end IntegralEval

/-- **Integrating a polynomial in `x - a(y)` against a weight gives a polynomial in `x`.** -/
theorem MvPolynomial.exists_eval_eq_integral {n : ℕ} (K : MvPolynomial (Fin n) ℝ)
    {S : Set (Fin n → ℝ)} (hS : IsCompact S) {a : (Fin n → ℝ) → Fin n → ℝ} (ha : Continuous a)
    {h : (Fin n → ℝ) → ℝ} (hh : IntegrableOn h S) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x P =
      ∫ y in S, h y * MvPolynomial.eval (x - a y) K := by
  induction K using MvPolynomial.induction_on generalizing h with
  | C c => exact ⟨MvPolynomial.C ((∫ y in S, h y) * c), fun x ↦ by simp [integral_mul_const]⟩
  | add p q hp hq =>
    obtain ⟨P₁, h₁⟩ := hp hh
    obtain ⟨P₂, h₂⟩ := hq hh
    refine ⟨P₁ + P₂, fun x ↦ ?_⟩
    rw [MvPolynomial.setIntegral_mul_eval_add p q hS hh (by fun_prop), map_add, h₁, h₂]
  | mul_X p i hp =>
    have hai : Continuous fun y ↦ a y i := (continuous_apply i).comp ha
    obtain ⟨P₁, h₁⟩ := hp hh
    obtain ⟨P₂, h₂⟩ := hp (h := fun y ↦ h y * a y i) (hh.mul_continuousOn hai.continuousOn hS)
    refine ⟨MvPolynomial.X i * P₁ - P₂, fun x ↦ ?_⟩
    rw [MvPolynomial.setIntegral_mul_eval_sub_mul_X p i hS hh ha x, map_sub, map_mul,
      MvPolynomial.eval_X, h₁, h₂]

namespace LandauKernel

variable {n : ℕ}

/-- The Landau kernel at scale `R` as a polynomial (it agrees with `kernel R N` on the ball of
radius `R`, see `kernel_eq_eval`). -/
noncomputable def poly (R : ℝ) (N : ℕ) : MvPolynomial (Fin n) ℝ :=
  ∏ i, MvPolynomial.C (1 / (R * mass N)) *
    (1 - (MvPolynomial.C (1 / R) * MvPolynomial.X i) ^ 2) ^ N

theorem kernel_eq_eval {R : ℝ} (hR : 0 < R) (N : ℕ) {z : Fin n → ℝ} (hz : ‖z‖ ≤ R) :
    kernel R N z = MvPolynomial.eval z (poly R N) := by
  unfold kernel poly
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hzi : z i / R ∈ Icc (-1 : ℝ) 1 := by
    have h1 : |z i| ≤ R := (Real.norm_eq_abs _ ▸ norm_le_pi_norm z i).trans hz
    rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hR, div_le_one hR]
    exact h1
  rw [profile, indicator_of_mem hzi]
  simp only [map_mul, map_pow, map_sub, map_one, MvPolynomial.eval_C, MvPolynomial.eval_X]
  field_simp

/-- **The Landau convolution is a polynomial near the origin**: if `φ` is continuous and supported
in the closed ball of radius `R₁`, then `x ↦ ∫ φ(x - z) kernel R N z dz` is a polynomial on the ball
of radius `R - R₁`. -/
theorem exists_eqOn_conv {R R₁ : ℝ} (hR : 0 < R) (N : ℕ) {φ : (Fin n → ℝ) → ℝ}
    (hφ : Continuous φ) (hφs : tsupport φ ⊆ closedBall 0 R₁) :
    ∃ P : MvPolynomial (Fin n) ℝ, EqOn (fun x ↦ MvPolynomial.eval x P)
      (fun x ↦ ∫ z, φ (x - z) * kernel R N z) (ball 0 (R - R₁)) := by
  obtain ⟨P, hP⟩ := MvPolynomial.exists_eval_eq_integral (poly (n := n) R N)
    (isCompact_closedBall 0 R₁) continuous_id (h := φ)
    (hφ.continuousOn.integrableOn_compact (isCompact_closedBall 0 R₁))
  refine ⟨P, fun x hx ↦ ?_⟩
  have hx' : ‖x‖ < R - R₁ := mem_ball_zero_iff.1 hx
  simp only [hP, id]
  rw [← integral_sub_left_eq_self (fun z ↦ φ (x - z) * kernel R N z) volume x]
  simp only [sub_sub_cancel]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ tsupport φ
    · have hy' : ‖y‖ ≤ R₁ := mem_closedBall_zero_iff.1 (hφs hy)
      simp only
      rw [kernel_eq_eval hR N]
      exact (norm_sub_le x y).trans (by linarith)
    · simp [image_eq_zero_of_notMem_tsupport hy]
  · intro y hy
    simp [image_eq_zero_of_notMem_tsupport (fun h ↦ hy (hφs h))]

end LandauKernel

/-- **Weierstrass approximation in Landau's form**: a continuous compactly supported function on
`ℝⁿ` is uniformly approximated by polynomials on every closed ball. -/
theorem MvPolynomial.exists_abs_eval_sub_le_of_hasCompactSupport {n : ℕ}
    {ψ : (Fin n → ℝ) → ℝ} (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) (R₀ : ℝ) {η : ℝ}
    (hη : 0 < η) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ z ∈ closedBall (0 : Fin n → ℝ) R₀,
      |MvPolynomial.eval z P - ψ z| ≤ η := by
  obtain ⟨R₁, hR₁⟩ := hψc.isBounded.subset_closedBall 0
  set R := |R₀| + |R₁| + 1
  have hR : 0 < R := by positivity
  have hψs : tsupport ψ ⊆ closedBall 0 |R₁| :=
    hR₁.trans (closedBall_subset_closedBall (le_abs_self R₁))
  obtain ⟨N, hN⟩ := (LandauKernel.eventually_abs_conv_sub_le hψ hψc hR hη).exists
  obtain ⟨P, hP⟩ := LandauKernel.exists_eqOn_conv hR N hψ hψs
  refine ⟨P, fun z hz ↦ ?_⟩
  have hzb : z ∈ ball (0 : Fin n → ℝ) (R - |R₁|) := by
    rw [mem_ball_zero_iff]
    have := mem_closedBall_zero_iff.1 hz
    have := le_abs_self R₀
    simp only [R]; linarith
  have e : MvPolynomial.eval z P = ∫ y, ψ (z - y) * LandauKernel.kernel R N y := hP hzb
  rw [e]
  exact hN z
