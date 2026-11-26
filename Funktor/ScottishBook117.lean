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
import FormalConjectures.ScottishBook.«117»

/-!
# Scottish Book Problem 117 (Fréchet): a Jordan arc with a tangent everywhere and no regular
parametrization

We prove `ScottishBook117.scottish_book_117.variants.noninjective` and derive from it
`ScottishBook117.scottish_book_117`. The arc lies in the plane `z = 0`:
`γ₀ t = P (t - 1/2)` with `P u = (X u, u², 0)` and `X u = u (1 + sin (4 log |u|) / 2)` (with
`X 0 = 0`; in the code `Real.log u = Real.log |u|`).

* Since `1/2 ≤ 1 + sin (…) / 2 ≤ 3/2`, the sign of `X u` is the sign of `u` and
  `|u| / 2 ≤ |X u| ≤ 3 |u| / 2`; with the second coordinate `u²` this makes `P` injective and
  continuous.
* For `u ≠ 0` the map `P` is differentiable with derivative whose second coordinate is `2 u ≠ 0`,
  so the arc has an oriented tangent there. At `u = 0` the second coordinate is at most `4 X²`,
  so the unit secants tend to `(1, 0, 0)` from the right and to `(-1, 0, 0)` from the left.
* The arc turns back infinitely often near the origin, self-affinely (`P (e^{-π/2} u)` is
  `(e^{-π/2} X u, e^{-π} u², 0)`): with
  `aₙ = exp (π/8 - n π/2)` and `bₙ = exp (π/4) aₙ > aₙ` we get `X aₙ = 3 aₙ / 2` and
  `X bₙ = bₙ / 2 = r X aₙ` with `r = exp (π/4) / 3 < 1`.
* Let `γ` be continuous on `[0, 1]` with image the arc (not necessarily injective). The
  intermediate value theorem for the first coordinate, between parameters of the two ends of the
  arc, gives an interior parameter `τ` with `γ τ = 0`. If `γ` has derivative `v` at `τ`, the
  third coordinate of `v` vanishes (the arc is planar), the second as well (it is a minimum of a nonnegative coordinate), and if
  `c = v₀ > 0` then, on a small interval `(τ, β]`, the first coordinate of `γ t` lies between
  `(c - ε) (t - τ)` and `(c + ε) (t - τ)`. The continuous function `√ (second coordinate)` equals
  `u` along the right half of the arc, so the intermediate value theorem gives parameters
  `τ < t₁ ≤ t₂ ≤ β` with `γ t₁ = P aₙ` and `γ t₂ = P bₙ` (for `n` large). Then
  `r X aₙ = X bₙ ≥ (c - ε) (t₂ - τ) ≥ (c - ε) (t₁ - τ) ≥ (c - ε) / (c + ε) · X aₙ`, which is false
  for `ε = c / 100`, since then `(c - ε) / (c + ε) = 99 / 101 > r`. The case `c < 0`
  follows by reversing the parameter. Hence `v = 0`.

The argument adapts Ward's (A. J. Ward, *On Jordan curves possessing a tangent everywhere*, Fund.
Math. 28 (1937) 280–288, §1, inequalities (2), (3) on p. 282: a later turning point lies closer to
the bad point than an earlier one, by a constant ratio, so the derivative of the first coordinate
vanishes, and the height bound then kills the second). Ward's construction gives a perfect set of
bad points; he remarks (p. 281) that his arc `K (a, b, h)`, whose turns accumulate only at its two
ends, already gives the negative answer, so one bad point suffices. The explicit smooth curve is
ours (to our knowledge), as are the use of the intermediate value theorem for `√ y` to find the
parameters `t₁ ≤ t₂`, the minimum argument for the second coordinate, and the observation that
injectivity of the parametrization is not needed.
-/

open Filter Set Topology
open scoped Real

namespace Funktor.ScottishBook117

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/- ### The profile `X` -/

/-- The first coordinate of the arc as a function of `u = t - 1/2`. -/
noncomputable def X (u : ℝ) : ℝ := u * (1 + Real.sin (4 * Real.log u) / 2)

lemma factor_ge (x : ℝ) : 1 / 2 ≤ 1 + Real.sin x / 2 := by
  have := Real.neg_one_le_sin x; linarith

lemma factor_le (x : ℝ) : 1 + Real.sin x / 2 ≤ 3 / 2 := by
  have := Real.sin_le_one x; linarith

lemma X_pos {u : ℝ} (hu : 0 < u) : 0 < X u :=
  mul_pos hu (by linarith [factor_ge (4 * Real.log u)])

lemma X_neg {u : ℝ} (hu : u < 0) : X u < 0 :=
  mul_neg_of_neg_of_pos hu (by linarith [factor_ge (4 * Real.log u)])

lemma X_zero : X 0 = 0 := by simp [X]

lemma abs_X_le (u : ℝ) : |X u| ≤ 3 / 2 * |u| := by
  rw [X, abs_mul, mul_comm]
  have h1 := factor_ge (4 * Real.log u)
  rw [abs_of_pos (by linarith)]
  exact mul_le_mul_of_nonneg_right (factor_le _) (abs_nonneg u)

lemma abs_X_ge (u : ℝ) : |u| / 2 ≤ |X u| := by
  rw [X, abs_mul]
  have h1 := factor_ge (4 * Real.log u)
  rw [abs_of_pos (by linarith : (0 : ℝ) < 1 + Real.sin (4 * Real.log u) / 2)]
  nlinarith [abs_nonneg u]

lemma X_eq_zero_iff {u : ℝ} : X u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have := abs_X_ge u
    rw [h, abs_zero] at this
    exact abs_eq_zero.1 (le_antisymm (by linarith) (abs_nonneg u))
  · rintro rfl; exact X_zero

lemma continuous_X : Continuous X := by
  rw [continuous_iff_continuousAt]
  intro u
  rcases eq_or_ne u 0 with rfl | hu
  · rw [ContinuousAt, X_zero]
    refine squeeze_zero_norm (fun v ↦ ?_) (?_ : Tendsto (fun v : ℝ ↦ 3 / 2 * |v|) (𝓝 0) (𝓝 0))
    · rw [Real.norm_eq_abs]; exact abs_X_le v
    · have : Tendsto (fun v : ℝ ↦ 3 / 2 * |v|) (𝓝 0) (𝓝 (3 / 2 * |0|)) :=
        (continuous_const.mul continuous_abs).tendsto 0
      simpa using this
  · exact continuousAt_id.mul (continuousAt_const.add
      ((Real.continuous_sin.continuousAt.comp
        (continuousAt_const.mul (Real.continuousAt_log hu))).div_const 2))

lemma hasDerivAt_X {u : ℝ} (hu : u ≠ 0) : ∃ d, HasDerivAt X d u :=
  ⟨_, (hasDerivAt_id u).mul ((((Real.hasDerivAt_log hu).const_mul 4).sin.div_const 2).const_add 1)⟩

/- ### The arc -/

/-- The `i`-th unit vector. -/
noncomputable def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

/-- The arc as a function of `u = t - 1/2`. -/
noncomputable def P (u : ℝ) : E3 := X u • e 0 + u ^ 2 • e 1

@[simp] lemma P_apply_zero (u : ℝ) : P u 0 = X u := by simp [P, e]

@[simp] lemma P_apply_one (u : ℝ) : P u 1 = u ^ 2 := by simp [P, e]

@[simp] lemma P_apply_two (u : ℝ) : P u 2 = 0 := by simp [P, e]

lemma P_zero : P 0 = 0 := by simp [P, X_zero]

lemma P_eq_zero_iff {u : ℝ} : P u = 0 ↔ u = 0 := by
  constructor
  · intro h
    have := congrArg (fun p : E3 ↦ p 0) h
    simpa [X_eq_zero_iff] using this
  · rintro rfl; exact P_zero

lemma P_injective : Function.Injective P := by
  intro u w h
  have h0 := congrArg (fun p : E3 ↦ p 0) h
  have h1 := congrArg (fun p : E3 ↦ p 1) h
  simp only [P_apply_zero, P_apply_one] at h0 h1
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h | rfl
  · exact h
  · rcases lt_trichotomy w 0 with hw | rfl | hw
    · linarith [X_pos (neg_pos.2 hw), X_neg hw]
    · simp
    · linarith [X_neg (neg_lt_zero.2 hw), X_pos hw]

lemma continuous_P : Continuous P :=
  (continuous_X.smul continuous_const).add ((continuous_id.pow 2).smul continuous_const)

/-- The arc of Problem 117, parametrized by `[0, 1]`. -/
noncomputable def γ₀ (t : ℝ) : E3 := P (t - 1 / 2)

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by simp [e, PiLp.norm_single]

lemma e_ne_zero (i : Fin 3) : e i ≠ 0 := by
  intro h; have := norm_e i; rw [h, norm_zero] at this; exact zero_ne_one this

lemma P_eq_smul {u : ℝ} (hu : u ≠ 0) : P u = X u • (e 0 + (u ^ 2 / X u) • e 1) := by
  have : X u ≠ 0 := fun h ↦ hu (X_eq_zero_iff.1 h)
  rw [P, smul_add, smul_smul]
  congr 2
  field_simp

lemma hasDerivAt_P {u : ℝ} (hu : u ≠ 0) : ∃ v ≠ 0, HasDerivAt P v u := by
  obtain ⟨d, hd⟩ := hasDerivAt_X hu
  have h2 : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * u) u := by
    simpa using hasDerivAt_pow 2 u
  refine ⟨d • e 0 + (2 * u) • e 1, ?_, (hd.smul_const _).add (h2.smul_const _)⟩
  intro h
  have := congrArg (fun p : E3 ↦ p 1) h
  simp [e] at this
  exact hu this

/- ### Unit secants and oriented tangents -/

/-- The unit vector in the direction of `w` (`0` for `w = 0`). -/
noncomputable def nrm (w : E3) : E3 := ‖w‖⁻¹ • w

lemma nrm_smul_of_pos {k : ℝ} (hk : 0 < k) (w : E3) : nrm (k • w) = nrm w := by
  unfold nrm
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk, smul_smul]
  congr 1
  field_simp

lemma nrm_smul_of_neg {k : ℝ} (hk : k < 0) (w : E3) : nrm (k • w) = -nrm w := by
  unfold nrm
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  have : ‖w‖ ≠ 0 := norm_ne_zero_iff.2 hw
  rw [norm_smul, Real.norm_eq_abs, abs_of_neg hk, smul_smul, ← neg_smul]
  congr 1
  field_simp
  rw [div_self hk.ne]

lemma continuousAt_nrm {w : E3} (hw : w ≠ 0) : ContinuousAt nrm w :=
  (continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hw)).smul continuousAt_id

lemma nrm_e (i : Fin 3) : nrm (e i) = e i := by simp [nrm, norm_e]

/-- A nonzero derivative gives an oriented tangent. -/
lemma hasOrientedTangentAt_of_hasDerivAt {γ : ℝ → E3} {v : E3} {t₀ : ℝ}
    (h : HasDerivAt γ v t₀) (hv : v ≠ 0) : _root_.ScottishBook117.HasOrientedTangentAt γ t₀ := by
  have hs : Tendsto (fun t ↦ nrm (slope γ t₀ t)) (𝓝[≠] t₀) (𝓝 (nrm v)) :=
    (continuousAt_nrm hv).tendsto.comp (hasDerivAt_iff_tendsto_slope.1 h)
  refine ⟨nrm v, norm_smul_inv_norm hv, ?_, ?_⟩
  · refine (hs.mono_left (nhdsWithin_mono _ fun t ht ↦ ht.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change _ = nrm (γ t - γ t₀)
    rw [slope_def_module, nrm_smul_of_pos (inv_pos.2 (sub_pos.2 ht))]
  · refine (hs.mono_left (nhdsWithin_mono _ fun t ht ↦ ht.ne)).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change _ = nrm (γ t - γ t₀)
    rw [slope_def_module, nrm_smul_of_neg (inv_lt_zero.2 (sub_neg.2 ht)), neg_neg]

lemma tendsto_ratio : Tendsto (fun u : ℝ ↦ u ^ 2 / X u) (𝓝 0) (𝓝 0) := by
  refine squeeze_zero_norm (fun u ↦ ?_) (?_ : Tendsto (fun u : ℝ ↦ 2 * |u|) (𝓝 0) (𝓝 0))
  · rw [Real.norm_eq_abs, abs_div, abs_pow]
    rcases eq_or_ne u 0 with rfl | hu
    · simp
    have h1 := abs_X_ge u
    have hpos : 0 < |u| := abs_pos.2 hu
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · exact Continuous.tendsto' (f := fun u : ℝ ↦ 2 * |u|) (by fun_prop) 0 0 (by simp)

lemma tangent_half : _root_.ScottishBook117.HasOrientedTangentAt γ₀ (1 / 2) := by
  have h1 : Tendsto (fun t : ℝ ↦ (t - 1 / 2) ^ 2 / X (t - 1 / 2)) (𝓝 (1 / 2)) (𝓝 0) := by
    have : Tendsto (fun t : ℝ ↦ t - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
      have := (continuous_sub_right (1 / 2 : ℝ)).tendsto (1 / 2)
      simpa using this
    exact tendsto_ratio.comp this
  have h2 : Tendsto (fun t : ℝ ↦ e 0 + ((t - 1 / 2) ^ 2 / X (t - 1 / 2)) • e 1) (𝓝 (1 / 2))
      (𝓝 (e 0)) := by
    simpa using tendsto_const_nhds.add (h1.smul_const (e 1))
  have h3 := (continuousAt_nrm (e_ne_zero 0)).tendsto.comp h2
  rw [nrm_e] at h3
  replace h3 := h3.mono_left (nhdsWithin_le_nhds (s := ({1 / 2}ᶜ : Set ℝ)))
  refine ⟨e 0, norm_e 0, ?_, ?_⟩
  · refine (h3.mono_left (nhdsWithin_mono _ fun t ht ↦ ht.ne')).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change _ = nrm (γ₀ t - γ₀ (1 / 2))
    have ht' : (1 : ℝ) / 2 < t := ht
    rw [γ₀, γ₀, sub_self, P_zero, sub_zero, P_eq_smul (sub_ne_zero.2 ht'.ne'),
      nrm_smul_of_pos (X_pos (sub_pos.2 ht'))]
    rfl
  · refine (h3.mono_left (nhdsWithin_mono _ fun t ht ↦ ht.ne)).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change _ = nrm (γ₀ t - γ₀ (1 / 2))
    have ht' : t < (1 : ℝ) / 2 := ht
    rw [γ₀, γ₀, sub_self, P_zero, sub_zero, P_eq_smul (sub_ne_zero.2 ht'.ne),
      nrm_smul_of_neg (X_neg (sub_neg.2 ht'))]
    rfl

lemma tangent_γ₀ (t : ℝ) : _root_.ScottishBook117.HasOrientedTangentAt γ₀ t := by
  rcases eq_or_ne t (1 / 2) with rfl | ht
  · exact tangent_half
  · obtain ⟨v, hv, hd⟩ := hasDerivAt_P (sub_ne_zero.2 ht)
    exact hasOrientedTangentAt_of_hasDerivAt (hd.comp_sub_const t (1 / 2)) hv

/- ### Points of the arc -/

lemma continuous_coord (i : Fin 3) : Continuous fun p : E3 ↦ p i := by fun_prop

lemma P_eq_P_sqrt {u : ℝ} (h : 0 < P u 0) : P u = P (Real.sqrt (P u 1)) := by
  rw [P_apply_zero] at h
  have hu : 0 < u := by
    by_contra hu
    rcases (not_lt.1 hu).lt_or_eq with hu | rfl
    · exact absurd (X_neg hu) (not_lt.2 h.le)
    · rw [X_zero] at h; exact lt_irrefl _ h
  rw [P_apply_one, Real.sqrt_sq hu.le]

/- ### The turns of the arc near the middle point -/

/-- Left points of the turns. -/
noncomputable def a (n : ℕ) : ℝ := Real.exp (π / 8 - n * (π / 2))

/-- Right points of the turns. -/
noncomputable def b (n : ℕ) : ℝ := Real.exp (π / 4) * a n

lemma X_a (n : ℕ) : X (a n) = 3 / 2 * a n := by
  have : 4 * Real.log (a n) = π / 2 - n * (2 * π) := by
    rw [a, Real.log_exp]; ring
  rw [X, this, Real.sin_sub_nat_mul_two_pi, Real.sin_pi_div_two]; ring

lemma X_b (n : ℕ) : X (b n) = Real.exp (π / 4) / 2 * a n := by
  have : 4 * Real.log (b n) = π / 2 + π - n * (2 * π) := by
    rw [b, a, ← Real.exp_add, Real.log_exp]; ring
  rw [X, this, Real.sin_sub_nat_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two, b]; ring

lemma a_pos (n : ℕ) : 0 < a n := Real.exp_pos _

lemma a_le_b (n : ℕ) : a n ≤ b n :=
  le_mul_of_one_le_left (a_pos n).le (Real.one_le_exp (by positivity))

lemma exists_b_le {y : ℝ} (hy : 0 < y) : ∃ n, b n ≤ y := by
  obtain ⟨n, hn⟩ := exists_nat_ge ((3 * π / 8 - Real.log y) / (π / 2))
  refine ⟨n, ?_⟩
  have h : b n = Real.exp (3 * π / 8 - n * (π / 2)) := by
    rw [b, a, ← Real.exp_add]; ring_nf
  rw [h, ← Real.exp_log hy, Real.exp_le_exp]
  rw [div_le_iff₀ (by positivity)] at hn
  linarith

lemma exp_pi_div_four_lt : Real.exp (π / 4) < 297 / 101 := by
  have h1 : Real.exp (π / 4) < Real.exp 1 := Real.exp_lt_exp.2 (by linarith [Real.pi_lt_four])
  have h2 := Real.exp_one_lt_d9
  norm_num at h2
  linarith

/- ### No parametrization with nonzero derivative at the middle point -/

/-- If a parametrization `γ` of (part of) the arc passes through the middle point at `τ` and the
first coordinate has a positive derivative there, we get a contradiction with the turns. -/
lemma key_pos {γ : ℝ → E3} (hc : ContinuousOn γ (Icc 0 1))
    (hmaps : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u, γ t = P u) {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ1 : τ < 1)
    (hγτ : γ τ = 0) {c : ℝ} (hc0 : 0 < c) (hd : HasDerivAt (fun t ↦ γ t 0) c τ) : False := by
  have hlo := hasDerivAt_iff_isLittleO.1 hd
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlo.def (by positivity : 0 < c / 100))
  set β := min (τ + δ / 2) 1 with hβ
  have hτβ : τ < β := lt_min (by linarith) hτ1
  have hβ1 : β ≤ 1 := min_le_right _ _
  have hβδ : β - τ < δ := by have := min_le_left (τ + δ / 2) 1; linarith
  have hsub : Icc τ β ⊆ Icc 0 1 := Icc_subset_Icc hτ0 hβ1
  -- the first coordinate is almost linear on `(τ, β]`
  have hbound : ∀ t ∈ Ioc τ β,
      99 / 100 * c * (t - τ) ≤ γ t 0 ∧ γ t 0 ≤ 101 / 100 * c * (t - τ) := by
    intro t ht
    have hpos : 0 < t - τ := sub_pos.2 ht.1
    have h := hball (show dist t τ < δ by
      rw [Real.dist_eq, abs_of_pos hpos]; linarith [ht.2])
    simp only [hγτ, smul_eq_mul, Real.norm_eq_abs, abs_of_pos hpos] at h
    have h0 : (0 : E3) 0 = 0 := rfl
    rw [h0, sub_zero, abs_le] at h
    constructor <;> nlinarith [h.1, h.2]
  -- the parameter `w t = √ (second coordinate)` along the right half of the arc
  set w : ℝ → ℝ := fun t ↦ Real.sqrt (γ t 1) with hw
  have hwc : ContinuousOn w (Icc τ β) :=
    Real.continuous_sqrt.comp_continuousOn
      ((continuous_coord 1).comp_continuousOn (hc.mono hsub))
  have hwτ : w τ = 0 := by simp [hw, hγτ]
  have hpt : ∀ t ∈ Ioc τ β, γ t = P (w t) := by
    intro t ht
    obtain ⟨u, hu⟩ := hmaps t (hsub (Ioc_subset_Icc_self ht))
    have hpos : 0 < γ t 0 := by
      have := (hbound t ht).1
      have : 0 < 99 / 100 * c * (t - τ) := by have := sub_pos.2 ht.1; positivity
      linarith
    show γ t = P (Real.sqrt (γ t 1))
    rw [hu] at hpos ⊢
    exact P_eq_P_sqrt hpos
  have hwβ : 0 < w β := by
    rcases (Real.sqrt_nonneg (γ β 1)).lt_or_eq with h | h
    · exact h
    · have h1 := hpt β ⟨hτβ, le_rfl⟩
      have h2 : w β = 0 := h.symm
      rw [h2, P_zero] at h1
      have := (hbound β ⟨hτβ, le_rfl⟩).1
      rw [h1] at this
      have : 0 < 99 / 100 * c * (β - τ) := by have := sub_pos.2 hτβ; positivity
      simp at *; linarith
  obtain ⟨n, hn⟩ := exists_b_le hwβ
  -- the two parameters
  obtain ⟨t₁, ht₁, hwt₁⟩ : a n ∈ w '' Icc τ β :=
    intermediate_value_Icc hτβ.le hwc ⟨by rw [hwτ]; exact (a_pos n).le, (a_le_b n).trans hn⟩
  have ht₁' : t₁ ∈ Ioc τ β := by
    refine ⟨lt_of_le_of_ne ht₁.1 ?_, ht₁.2⟩
    rintro rfl; rw [hwτ] at hwt₁; exact (a_pos n).ne hwt₁
  obtain ⟨t₂, ht₂, hwt₂⟩ : b n ∈ w '' Icc t₁ β :=
    intermediate_value_Icc ht₁.2 (hwc.mono (Icc_subset_Icc ht₁.1 le_rfl))
      ⟨by rw [hwt₁]; exact a_le_b n, hn⟩
  have ht₂' : t₂ ∈ Ioc τ β := ⟨ht₁'.1.trans_le ht₂.1, ht₂.2⟩
  have hx₁ : γ t₁ 0 = 3 / 2 * a n := by rw [hpt t₁ ht₁', hwt₁, P_apply_zero, X_a]
  have hx₂ : γ t₂ 0 = Real.exp (π / 4) / 2 * a n := by rw [hpt t₂ ht₂', hwt₂, P_apply_zero, X_b]
  have h₁ := (hbound t₁ ht₁').2
  have h₂ := (hbound t₂ ht₂').1
  rw [hx₁] at h₁
  rw [hx₂] at h₂
  have hmono : c * (t₁ - τ) ≤ c * (t₂ - τ) := by
    have := ht₂.1; exact mul_le_mul_of_nonneg_left (by linarith) hc0.le
  have ha := a_pos n
  have hE := exp_pi_div_four_lt
  nlinarith

lemma continuous_γ₀ : Continuous γ₀ := continuous_P.comp (continuous_sub_right _)

lemma injective_γ₀ : Function.Injective γ₀ := fun s t h ↦ by
  have := P_injective h; linarith

/-- A strengthening of **Scottish Book Problem 117**: no continuous map of `[0, 1]` onto the arc
`γ₀`, injective or not, is differentiable with nonzero derivative at every interior parameter. -/
theorem scottish_book_117_noninjective :
    type_of% _root_.ScottishBook117.scottish_book_117.variants.noninjective := by
  intro H
  obtain ⟨γ, hc, him, hder⟩ :=
    H γ₀ continuous_γ₀.continuousOn injective_γ₀.injOn (fun t _ ↦ tangent_γ₀ t)
  have hmaps : ∀ t ∈ Icc (0 : ℝ) 1, ∃ u, γ t = P u := fun t ht ↦ by
    have : γ t ∈ γ₀ '' Icc 0 1 := him ▸ mem_image_of_mem γ ht
    obtain ⟨s, -, hs⟩ := this
    exact ⟨s - 1 / 2, hs.symm⟩
  have hpre : ∀ u, γ₀ (u + 1 / 2) = P u := fun u ↦ by simp [γ₀]
  have hget : ∀ u ∈ Icc (-(1 / 2) : ℝ) (1 / 2), ∃ t ∈ Icc (0 : ℝ) 1, γ t = P u := by
    intro u hu
    have : γ₀ (u + 1 / 2) ∈ γ '' Icc 0 1 :=
      him.symm ▸ mem_image_of_mem γ₀ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨t, ht, h⟩ := this
    exact ⟨t, ht, h.trans (hpre u)⟩
  obtain ⟨tm, htm, hm⟩ := hget (-(1 / 2)) ⟨le_rfl, by norm_num⟩
  obtain ⟨tp, htp, hp⟩ := hget (1 / 2) ⟨by norm_num, le_rfl⟩
  -- a parameter of the middle point between the two ends is interior
  obtain ⟨τ, hτI, hγτ⟩ : ∃ τ ∈ Ioo (0 : ℝ) 1, γ τ = 0 := by
    have hcont : ContinuousOn (fun t ↦ γ t 0) (uIcc tm tp) :=
      (continuous_coord 0).comp_continuousOn (hc.mono (uIcc_subset_Icc htm htp))
    have hm0 : γ tm 0 < 0 := by rw [hm, P_apply_zero]; exact X_neg (by norm_num)
    have hp0 : 0 < γ tp 0 := by rw [hp, P_apply_zero]; exact X_pos (by norm_num)
    obtain ⟨t, ht, h0⟩ := intermediate_value_uIcc hcont
      (show (0 : ℝ) ∈ uIcc (γ tm 0) (γ tp 0) from mem_uIcc.2 (Or.inl ⟨hm0.le, hp0.le⟩))
    have htI : t ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc htm htp ht
    have hγt : γ t = 0 := by
      obtain ⟨u, hu⟩ := hmaps t htI
      simp only [hu, P_apply_zero, X_eq_zero_iff] at h0
      rw [hu, h0, P_zero]
    refine ⟨t, ?_, hγt⟩
    have hne_m : t ≠ tm := by
      rintro rfl; rw [hγt] at hm0; exact lt_irrefl _ hm0
    have hne_p : t ≠ tp := by
      rintro rfl; rw [hγt] at hp0; exact lt_irrefl _ hp0
    rcases mem_uIcc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨htm.1.trans_lt (lt_of_le_of_ne h1 hne_m.symm),
        (lt_of_le_of_ne h2 hne_p).trans_le htp.2⟩
    · exact ⟨htp.1.trans_lt (lt_of_le_of_ne h1 hne_p.symm),
        (lt_of_le_of_ne h2 hne_m).trans_le htm.2⟩
  obtain ⟨v, hv, hdv⟩ := hder τ hτI
  have hdi : ∀ i : Fin 3, HasDerivAt (fun t ↦ γ t i) (v i) τ := fun i ↦ by
    have := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt τ hdv
    simpa [Function.comp_def] using this
  have hnhds : Icc (0 : ℝ) 1 ∈ 𝓝 τ := Icc_mem_nhds hτI.1 hτI.2
  have hv2 : v 2 = 0 := by
    have heq : (fun t ↦ γ t 2) =ᶠ[𝓝 τ] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hnhds] with t ht
      obtain ⟨u, hu⟩ := hmaps t ht
      simp [hu]
    exact (hdi 2).unique ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq heq)
  have hv1 : v 1 = 0 := by
    have hmin : IsLocalMin (fun t ↦ γ t 1) τ := by
      filter_upwards [hnhds] with t ht
      obtain ⟨u, hu⟩ := hmaps t ht
      simp [hu, hγτ, sq_nonneg]
    exact hmin.hasDerivAt_eq_zero (hdi 1)
  have hv0 : v 0 ≠ 0 := by
    intro h0
    apply hv
    ext i
    fin_cases i <;> simp [h0, hv1, hv2]
  rcases hv0.lt_or_gt with hneg | hpos
  · -- reverse the parameter
    refine key_pos (γ := fun t ↦ γ (1 - t)) ?_ ?_ (τ := 1 - τ) (by linarith [hτI.2])
      (by linarith [hτI.1]) (by simpa using hγτ) (neg_pos.2 hneg) ?_
    · refine hc.comp (continuous_const.sub continuous_id).continuousOn ?_
      intro t ht; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · intro t ht; exact hmaps (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · have h := hdi 0
      rw [← sub_sub_cancel 1 τ] at h
      exact h.comp_const_sub 1 (1 - τ)
  · exact key_pos hc hmaps hτI.1.le hτI.2 hγτ hpos (hdi 0)


/-- **Scottish Book Problem 117** (Fréchet), answered negatively: the planar arc `γ₀` has an
oriented tangent at every interior point, but no parametrization of it, continuous and injective on
`[0, 1]`, is differentiable with nonzero derivative at every interior parameter. -/
theorem scottish_book_117 : type_of% _root_.ScottishBook117.scottish_book_117 := by
  intro H
  exact scottish_book_117_noninjective fun γ₀ hc hinj htan ↦ by
    obtain ⟨γ, hγc, -, him, hder⟩ := H γ₀ hc hinj htan
    exact ⟨γ, hγc, him, hder⟩

example : type_of% scottish_book_117 = type_of% _root_.ScottishBook117.scottish_book_117 := rfl

example : type_of% scottish_book_117_noninjective =
    type_of% _root_.ScottishBook117.scottish_book_117.variants.noninjective := rfl

end Funktor.ScottishBook117
