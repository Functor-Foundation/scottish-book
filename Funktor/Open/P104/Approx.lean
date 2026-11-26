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
import Funktor.Open.P104.Lower

/-!
# Scottish Book Problem 104 (Schauder), literal reading: the approximating sequence

For `δ > 0` the regularised function `Ue δ = c_δ y (r² + δ)^(-1/8)`, `c_δ = (1 + δ)^(1/8)`, is smooth
on the plane and equals `y` on the unit circle. Its gradient `(Pe δ, Qe δ)` satisfies
`|∇Ue δ|² ≤ 9 A²` for `δ ≤ 1` and tends to `V` pointwise off the origin as `δ → 0`. Since
`f(X, P) ≤ C (1 + A⁷)` whenever `|P|² ≤ 9 A²` (`f_le_of_sq_le`), dominated convergence gives

`∫_D f(X, ∇Ue δ_n) → J₀` for `δ_n = 1 / (n + 1)` (`approx`).
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set Filter Topology

/-- The regularisation `(r² + δ)^(-1/8)` of `A`. -/
noncomputable def Ae (δ x y : ℝ) : ℝ := (s x y + δ) ^ (-(1 / 8) : ℝ)

/-- The normalising constant `c_δ = (1 + δ)^(1/8)`. -/
noncomputable def ce (δ : ℝ) : ℝ := (1 + δ) ^ (1 / 8 : ℝ)

/-- The regularised function `c_δ y (r² + δ)^(-1/8)`. -/
noncomputable def Ue (δ x y : ℝ) : ℝ := ce δ * y * Ae δ x y

/-- `∂ₓ Ue`. -/
noncomputable def Pe (δ x y : ℝ) : ℝ := -(ce δ * (x * y / 4) * Ae δ x y ^ 9)

/-- `∂_y Ue`. -/
noncomputable def Qe (δ x y : ℝ) : ℝ := ce δ * Ae δ x y - ce δ * (y ^ 2 / 4) * Ae δ x y ^ 9

variable {δ : ℝ}

lemma sδ_pos (hδ : 0 < δ) (x y : ℝ) : 0 < s x y + δ := by
  have := s_nonneg x y
  linarith

lemma Ae_nonneg (hδ : 0 < δ) (x y : ℝ) : 0 ≤ Ae δ x y := Real.rpow_nonneg (sδ_pos hδ x y).le _

lemma Ae_pow_eight (hδ : 0 < δ) (x y : ℝ) : Ae δ x y ^ 8 * (s x y + δ) = 1 := by
  have h := sδ_pos hδ x y
  unfold Ae
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
  have e : (-(1 / 8) : ℝ) * ((8 : ℕ) : ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one, inv_mul_cancel₀ h.ne']

lemma Ae_pow_nine (hδ : 0 < δ) (x y : ℝ) :
    (s x y + δ) ^ (-(1 / 8) - 1 : ℝ) = Ae δ x y ^ 9 := by
  unfold Ae
  rw [← Real.rpow_natCast, ← Real.rpow_mul (sδ_pos hδ x y).le]
  norm_num

lemma ce_nonneg (hδ : 0 < δ) : 0 ≤ ce δ := Real.rpow_nonneg (by linarith) _

lemma ce_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) : ce δ ≤ 2 := by
  unfold ce
  calc (1 + δ) ^ (1 / 8 : ℝ) ≤ (1 + δ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    _ = 1 + δ := Real.rpow_one _
    _ ≤ 2 := by linarith

lemma Ae_le_A (hδ : 0 < δ) {x y : ℝ} (h : 0 < s x y) : Ae δ x y ≤ A x y :=
  (Real.rpow_le_rpow_iff_of_neg (sδ_pos hδ x y) h (by norm_num)).2 (by linarith)

/- ### Derivatives and boundary values -/

lemma hasDerivAt_Ae_x (hδ : 0 < δ) (x y : ℝ) :
    HasDerivAt (fun t ↦ Ae δ t y) (-(x / 4) * Ae δ x y ^ 9) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2 + δ) (2 * x) x := by
    simpa using ((hasDerivAt_pow 2 x).add_const (y ^ 2)).add_const δ
  have h2 := h1.rpow_const (p := -(1 / 8)) (Or.inl (sδ_pos hδ x y).ne')
  have e : x ^ 2 + y ^ 2 + δ = s x y + δ := rfl
  rw [e, Ae_pow_nine hδ] at h2
  exact h2.congr_deriv (by ring)

lemma hasDerivAt_Ae_y (hδ : 0 < δ) (x y : ℝ) :
    HasDerivAt (fun t ↦ Ae δ x t) (-(y / 4) * Ae δ x y ^ 9) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2 + δ) (2 * y) y := by
    simpa using ((hasDerivAt_pow 2 y).const_add (x ^ 2)).add_const δ
  have h2 := h1.rpow_const (p := -(1 / 8)) (Or.inl (sδ_pos hδ x y).ne')
  have e : x ^ 2 + y ^ 2 + δ = s x y + δ := rfl
  rw [e, Ae_pow_nine hδ] at h2
  exact h2.congr_deriv (by ring)

/-- `∂ₓ Ue = Pe`. -/
lemma hasDerivAt_Ue_x (hδ : 0 < δ) (x y : ℝ) : HasDerivAt (fun t ↦ Ue δ t y) (Pe δ x y) x := by
  have h1 := (hasDerivAt_Ae_x hδ x y).const_mul (ce δ * y)
  refine h1.congr_deriv ?_
  unfold Pe; ring

/-- `∂_y Ue = Qe`. -/
lemma hasDerivAt_Ue_y (hδ : 0 < δ) (x y : ℝ) : HasDerivAt (fun t ↦ Ue δ x t) (Qe δ x y) y := by
  have h1 := ((hasDerivAt_id' y).const_mul (ce δ)).mul (hasDerivAt_Ae_y hδ x y)
  refine h1.congr_deriv ?_
  unfold Qe; ring

/-- `Ue = y` on the unit circle. -/
lemma Ue_of_s_eq_one (hδ : 0 < δ) {x y : ℝ} (h : s x y = 1) : Ue δ x y = y := by
  have e : ce δ * Ae δ x y = 1 := by
    unfold ce Ae
    rw [h, ← Real.rpow_add (by linarith)]
    norm_num
  unfold Ue
  linear_combination y * e

/- ### Continuity -/

lemma continuous_Ae (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ ↦ Ae δ z.1 z.2 := by
  unfold Ae s
  exact (by fun_prop : Continuous fun z : ℝ × ℝ ↦ z.1 ^ 2 + z.2 ^ 2 + δ).rpow_const
    fun z ↦ Or.inl (sδ_pos hδ z.1 z.2).ne'

lemma continuous_Ue (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ ↦ Ue δ z.1 z.2 := by
  have hA := continuous_Ae hδ
  unfold Ue
  fun_prop

lemma continuous_Pe (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ ↦ Pe δ z.1 z.2 := by
  have hA := continuous_Ae hδ
  unfold Pe
  fun_prop

lemma continuous_Qe (hδ : 0 < δ) : Continuous fun z : ℝ × ℝ ↦ Qe δ z.1 z.2 := by
  have hA := continuous_Ae hδ
  unfold Qe
  fun_prop

/- ### The uniform bound on the gradients -/

/-- `|∇Ue δ|² ≤ 9 A²` for `0 < δ ≤ 1`, off the origin. -/
lemma PQ_sq_le (hδ : 0 < δ) (hδ1 : δ ≤ 1) {x y : ℝ} (h : 0 < s x y) :
    Pe δ x y ^ 2 + Qe δ x y ^ 2 ≤ 3 ^ 2 * A x y ^ 2 := by
  have h8 := Ae_pow_eight hδ x y
  have hAe := Ae_nonneg hδ x y
  have hle := Ae_le_A hδ h
  have hc := ce_le hδ hδ1
  have hc0 := ce_nonneg hδ
  have hA := A_nonneg x y
  obtain ⟨a, ha⟩ : ∃ a, a = x * Ae δ x y ^ 4 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = y * Ae δ x y ^ 4 := ⟨_, rfl⟩
  have hab : a ^ 2 + b ^ 2 ≤ 1 := by
    have e : a ^ 2 + b ^ 2 = 1 - δ * Ae δ x y ^ 8 := by
      rw [ha, hb]; unfold s at h8; linear_combination h8
    rw [e]
    have := mul_nonneg hδ.le (pow_nonneg hAe 8)
    linarith
  have key : Pe δ x y ^ 2 + Qe δ x y ^ 2 =
      (ce δ * Ae δ x y) ^ 2 * (a ^ 2 * b ^ 2 / 16 + (1 - b ^ 2 / 4) ^ 2) := by
    rw [ha, hb]; unfold Pe Qe; ring
  have hu : 0 ≤ a ^ 2 := sq_nonneg a
  have hv : 0 ≤ b ^ 2 := sq_nonneg b
  have h1v : 0 ≤ 1 - b ^ 2 := by linarith
  have hE0 : 0 ≤ a ^ 2 * b ^ 2 / 16 + (1 - b ^ 2 / 4) ^ 2 := by positivity
  have hE : a ^ 2 * b ^ 2 / 16 + (1 - b ^ 2 / 4) ^ 2 ≤ 9 / 4 := by
    nlinarith [mul_nonneg hu h1v, mul_nonneg hv h1v]
  have hcA : (ce δ * Ae δ x y) ^ 2 ≤ (2 * A x y) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc0 hAe) (mul_le_mul hc hle hAe (by norm_num)) 2
  rw [key]
  calc (ce δ * Ae δ x y) ^ 2 * (a ^ 2 * b ^ 2 / 16 + (1 - b ^ 2 / 4) ^ 2)
      ≤ (2 * A x y) ^ 2 * (9 / 4) := mul_le_mul hcA hE hE0 (by positivity)
    _ = 3 ^ 2 * A x y ^ 2 := by ring

/-- The constant `θ(71) / (2 θ'(1))`. -/
noncomputable def K' : ℝ := θ 71 / (2 * θ₁ 1)

lemma K'_nonneg : 0 ≤ K' := div_nonneg (θ_nonneg 71) (by have := θ₁_one_pos; positivity)

/-- `f(X, P) ≤ (26 + 9 K') (1 + A⁷)` whenever `|P|² ≤ 9 A²`, off the origin. -/
lemma f_le_of_sq_le {x y : ℝ} (h : 0 < s x y) (z : ℝ) {p q : ℝ}
    (hpq : p ^ 2 + q ^ 2 ≤ 3 ^ 2 * A x y ^ 2) :
    f x y z p q ≤ (26 + 9 * K') * (1 + A x y ^ 7) := by
  have hl : ℓ x y p q ≤ 71 := by
    have := ℓ_le h (c := 3) (by norm_num) hpq
    linarith
  have hB := B_nonneg x y
  have e : B x y * θ 71 = m x y * K' := by unfold B K'; ring
  have hm := m_le x y
  have h2 := A_pow_le x y (k := 2) (by norm_num)
  have h4 := A_pow_le x y (k := 4) (by norm_num)
  have h7 := pow_nonneg (A_nonneg x y) 7
  have hmK : m x y * K' ≤ 9 * (1 + A x y ^ 7) * K' :=
    mul_le_mul_of_nonneg_right (by linarith) K'_nonneg
  have hW0 : 0 ≤ p ^ 2 + q ^ 2 := by positivity
  have hW2 : (p ^ 2 + q ^ 2) ^ 2 ≤ 81 * A x y ^ 4 := by
    calc (p ^ 2 + q ^ 2) ^ 2 ≤ (3 ^ 2 * A x y ^ 2) ^ 2 := pow_le_pow_left₀ hW0 hpq 2
      _ = 81 * A x y ^ 4 := by ring
  have hBθ : B x y * θ (ℓ x y p q) ≤ B x y * θ 71 := mul_le_mul_of_nonneg_left (θ_mono hl) hB
  unfold f H
  linarith

/- ### Pointwise convergence -/

lemma tendsto_Ae {x y : ℝ} (h : 0 < s x y) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ Ae (d n) x y) atTop (𝓝 (A x y)) := by
  have h1 : Tendsto (fun n ↦ s x y + d n) atTop (𝓝 (s x y)) := by
    simpa using hd.const_add (s x y)
  exact h1.rpow_const (Or.inl h.ne')

lemma tendsto_ce {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ ce (d n)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n ↦ 1 + d n) atTop (𝓝 1) := by
    simpa using hd.const_add 1
  have h2 := h1.rpow_const (p := 1 / 8) (Or.inr (by norm_num))
  rwa [Real.one_rpow] at h2

lemma tendsto_Pe {x y : ℝ} (h : 0 < s x y) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ Pe (d n) x y) atTop (𝓝 (V1 x y)) := by
  have hA := tendsto_Ae h hd
  have hc := tendsto_ce hd
  have h1 := ((hc.mul_const (x * y / 4)).mul (hA.pow 9)).neg
  have e : V1 x y = -(1 * (x * y / 4) * A x y ^ 9) := by unfold V1 v1 ξ η; ring
  rw [e]
  exact h1

lemma tendsto_Qe {x y : ℝ} (h : 0 < s x y) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n ↦ Qe (d n) x y) atTop (𝓝 (V2 x y)) := by
  have hA := tendsto_Ae h hd
  have hc := tendsto_ce hd
  have h1 := (hc.mul hA).sub ((hc.mul_const (y ^ 2 / 4)).mul (hA.pow 9))
  have e : V2 x y = 1 * A x y - 1 * (y ^ 2 / 4) * A x y ^ 9 := by
    have h8 := A_pow_eight h
    unfold s at h8
    unfold V2 v2 ξ η
    linear_combination (A x y) * h8
  rw [e]
  exact h1

/- ### Convergence of the energies -/

/-- The parameters `δ_n = 1 / (n + 1)`. -/
noncomputable def dl (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

lemma dl_pos (n : ℕ) : 0 < dl n := by unfold dl; positivity

lemma dl_le_one (n : ℕ) : dl n ≤ 1 := by
  unfold dl
  rw [div_le_one (by positivity)]
  have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  linarith

lemma tendsto_dl : Tendsto dl atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

/-- **The approximating sequence.** The energies of `Ue δ_n` tend to `J₀`. -/
theorem approx : Tendsto (fun n : ℕ ↦ ∫⁻ z in D,
    ENNReal.ofReal (f z.1 z.2 0 (Pe (dl n) z.1 z.2) (Qe (dl n) z.1 z.2))) atTop
    (𝓝 (ENNReal.ofReal J₀)) := by
  have hJ : ENNReal.ofReal J₀ =
      ∫⁻ z in D, ENNReal.ofReal (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2)) :=
    ofReal_integral_eq_lintegral_ofReal integrableOn_f_V
      (ae_of_all _ fun z ↦ zero_le_one.trans (one_le_f _ _ _ _ _))
  rw [hJ]
  have hpos : ∀ᵐ z ∂(volume.restrict D), 0 < s z.1 z.2 := ae_restrict_of_ae (by
    filter_upwards [ae_ne_zero] with z hz
    have := hz.1
    unfold s
    positivity)
  have ib : IntegrableOn (fun z : ℝ × ℝ ↦ (26 + 9 * K') * (1 + A z.1 z.2 ^ 7)) D :=
    integrableOn_one_add_A_pow_seven.const_mul _
  refine tendsto_lintegral_of_dominated_convergence
    (fun z ↦ ENNReal.ofReal ((26 + 9 * K') * (1 + A z.1 z.2 ^ 7))) (fun n ↦ ?_) (fun n ↦ ?_) ?_ ?_
  · have hP := continuous_Pe (dl_pos n)
    have hQ := continuous_Qe (dl_pos n)
    have hc : Continuous fun z : ℝ × ℝ ↦ f z.1 z.2 0 (Pe (dl n) z.1 z.2) (Qe (dl n) z.1 z.2) :=
      contDiff_f.continuous.comp (by fun_prop : Continuous fun z : ℝ × ℝ ↦
        (z.1, z.2, (0 : ℝ), Pe (dl n) z.1 z.2, Qe (dl n) z.1 z.2))
    exact ENNReal.measurable_ofReal.comp hc.measurable
  · filter_upwards [hpos] with z hz
    exact ENNReal.ofReal_le_ofReal
      (f_le_of_sq_le hz 0 (PQ_sq_le (dl_pos n) (dl_le_one n) hz))
  · rw [← ofReal_integral_eq_lintegral_ofReal ib (ae_of_all _ fun z ↦ by
      have hK := K'_nonneg
      have h7 := pow_nonneg (A_nonneg z.1 z.2) 7
      exact mul_nonneg (by linarith) (by linarith))]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [hpos] with z hz
    have hP := tendsto_Pe hz tendsto_dl
    have hQ := tendsto_Qe hz tendsto_dl
    have hc : Continuous fun w : ℝ × ℝ ↦ f z.1 z.2 0 w.1 w.2 :=
      contDiff_f.continuous.comp (by fun_prop : Continuous fun w : ℝ × ℝ ↦
        (z.1, z.2, (0 : ℝ), w.1, w.2))
    have hreal : Tendsto (fun n : ℕ ↦ f z.1 z.2 0 (Pe (dl n) z.1 z.2) (Qe (dl n) z.1 z.2)) atTop
        (𝓝 (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2))) := by
      have h1 := hc.tendsto (V1 z.1 z.2, V2 z.1 z.2)
      have h2 := hP.prodMk_nhds hQ
      have h3 := h1.comp h2
      exact h3
    have h4 := (ENNReal.continuous_ofReal.tendsto
      (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2))).comp hreal
    exact h4

end Funktor.Open.P104
