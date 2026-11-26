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
import Funktor.Open.P104.Regular
import Funktor.Open.P104.Parts

/-!
# Scottish Book Problem 104 (Schauder), literal reading: the lower bound

Let `J₀ = ∫_D f(X, V)` be the energy of the singular function `u₀ = y r^(-1/4)` (its gradient is
`V`). Every `C¹` function `U` on the plane equal to `y` on the unit circle has strictly larger
energy (`lower`):

`J₀ < ∫_D f(X, U, ∇U)`.

Proof: the calibration inequality gives `f(X, ∇U) ≥ f(X, V) + ⟨σ, ∇U - V⟩ + |∇U - V|² / 2`
pointwise, the middle term integrates to `0` (`parts`), and `∫_D |∇U - V|² > 0` because `∇U` is
bounded on the disc while `|V| ≥ (3/4) r^(-1/4)` is not.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set

/- ### Pointwise facts valid also at the origin -/

/-- The value of the integrand along the singular gradient (also at the origin, where both sides
equal `1`). -/
lemma f_V' (x y z : ℝ) : f x y z (V1 x y) (V2 x y) = H (V1 x y) (V2 x y) + B x y * θ 1 := by
  rcases s_pos_or_zero x y with h | h
  · exact f_V h z
  · unfold f B; rw [m_of_s_eq_zero h]; simp

/-- The calibration inequality at every point of the plane. -/
lemma calibration' (x y z p q : ℝ) :
    f x y z (V1 x y) (V2 x y) + (S1 x y * (p - V1 x y) + S2 x y * (q - V2 x y)) +
      ((p - V1 x y) ^ 2 + (q - V2 x y) ^ 2) / 2 ≤ f x y z p q := by
  rcases s_pos_or_zero x y with h | h
  · exact calibration h z p q
  · have hA := A_of_s_eq_zero h
    have e1 : V1 x y = 0 := by simp [V1, v1, hA]
    have e2 : V2 x y = 0 := by simp [V2, v2, hA]
    have e3 : S1 x y = 0 := by simp [S1, g1, hA]
    have e4 : S2 x y = 0 := by simp [S2, g2, hA]
    rw [e1, e2, e3, e4, f_eq_H z (Or.inl h), f_eq_H z (Or.inl h)]
    unfold H
    nlinarith [sq_nonneg (p ^ 2 + q ^ 2)]

lemma one_le_H (p q : ℝ) : 1 ≤ H p q := by
  unfold H
  nlinarith [sq_nonneg (p ^ 2 + q ^ 2), sq_nonneg p, sq_nonneg q]

lemma one_le_f (x y z p q : ℝ) : 1 ≤ f x y z p q := (one_le_H p q).trans (H_le_f x y z p q)

/-- The constant `θ(1) / (2 θ'(1))`. -/
noncomputable def K : ℝ := θ 1 / (2 * θ₁ 1)

lemma K_nonneg : 0 ≤ K := div_nonneg (θ_nonneg 1) (by have := θ₁_one_pos; positivity)

lemma B_mul (x y : ℝ) : B x y * θ 1 = m x y * K := by unfold B K; ring

lemma H_V_le (x y : ℝ) : H (V1 x y) (V2 x y) ≤ 2 * (1 + A x y ^ 7) := by
  have hV := V_sq_le x y
  have hV0 : 0 ≤ V1 x y ^ 2 + V2 x y ^ 2 := by positivity
  have h2 := A_pow_le x y (k := 2) (by norm_num)
  have h4 := A_pow_le x y (k := 4) (by norm_num)
  have h44 : (V1 x y ^ 2 + V2 x y ^ 2) ^ 2 ≤ A x y ^ 4 := by
    calc (V1 x y ^ 2 + V2 x y ^ 2) ^ 2 ≤ (A x y ^ 2) ^ 2 := pow_le_pow_left₀ hV0 hV 2
      _ = A x y ^ 4 := by ring
  have h7 := pow_nonneg (A_nonneg x y) 7
  unfold H
  linarith

/-- `f(X, V) ≤ (2 + 9 K) (1 + A⁷)`. -/
lemma f_V_le (x y z : ℝ) : f x y z (V1 x y) (V2 x y) ≤ (2 + 9 * K) * (1 + A x y ^ 7) := by
  rw [f_V', B_mul]
  have hm := m_le x y
  have h2 := A_pow_le x y (k := 2) (by norm_num)
  have h4 := A_pow_le x y (k := 4) (by norm_num)
  have hmK : m x y * K ≤ 9 * (1 + A x y ^ 7) * K :=
    mul_le_mul_of_nonneg_right (by linarith) K_nonneg
  have := H_V_le x y
  linarith

/- ### Integrability -/

lemma measurable_m : Measurable fun z : ℝ × ℝ ↦ m z.1 z.2 := by
  have hA := measurable_A
  unfold m mm t1 t2 g1 g2 v1 v2 ξ η
  fun_prop

/-- `f(X, V)` is integrable on the disc. -/
lemma integrableOn_f_V :
    IntegrableOn (fun z : ℝ × ℝ ↦ f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2)) D := by
  refine integrableOn_of_le ?_ (C := 2 + 9 * K) fun z _ ↦ ?_
  · have e : (fun z : ℝ × ℝ ↦ f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2)) = fun z ↦
        H (V1 z.1 z.2) (V2 z.1 z.2) + m z.1 z.2 * K :=
      funext fun z ↦ by rw [f_V', B_mul]
    rw [e]
    have h1 := measurable_V1
    have h2 := measurable_V2
    have h3 := measurable_m
    unfold H
    fun_prop
  · rw [abs_of_nonneg (zero_le_one.trans (one_le_f _ _ _ _ _))]
    exact f_V_le z.1 z.2 0

/-- `|∇U - V|² / 2` is integrable on the disc. -/
lemma integrableOn_sq {P Q : ℝ × ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    IntegrableOn (fun z ↦ ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2) D := by
  obtain ⟨M1, hM1⟩ := exists_bound_D hP
  obtain ⟨M2, hM2⟩ := exists_bound_D hQ
  refine integrableOn_of_le ?_ (C := (max M1 M2 + 1) ^ 2) fun z hz ↦ ?_
  · have h1 := measurable_V1
    have h2 := measurable_V2
    have h3 := hP.measurable
    have h4 := hQ.measurable
    fun_prop
  · rw [abs_of_nonneg (by positivity)]
    have hA := A_nonneg z.1 z.2
    have hM0 : 0 ≤ max M1 M2 := (abs_nonneg _).trans ((hM1 z hz).trans (le_max_left _ _))
    have hp : |P z - V1 z.1 z.2| ≤ max M1 M2 + A z.1 z.2 := by
      have h1 := abs_sub (P z) (V1 z.1 z.2)
      have h2 := hM1 z hz
      have h3 := V1_abs_le z.1 z.2
      have h4 := le_max_left M1 M2
      linarith
    have hq : |Q z - V2 z.1 z.2| ≤ max M1 M2 + A z.1 z.2 := by
      have h1 := abs_sub (Q z) (V2 z.1 z.2)
      have h2 := hM2 z hz
      have h3 := V2_abs_le z.1 z.2
      have h4 := le_max_right M1 M2
      linarith
    have hp2 : (P z - V1 z.1 z.2) ^ 2 ≤ (max M1 M2 + A z.1 z.2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hp 2
    have hq2 : (Q z - V2 z.1 z.2) ^ 2 ≤ (max M1 M2 + A z.1 z.2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hq 2
    have h1 := A_pow_le z.1 z.2 (k := 1) (by norm_num)
    rw [pow_one] at h1
    have h2 := A_pow_le z.1 z.2 (k := 2) (by norm_num)
    have h7 := pow_nonneg hA 7
    nlinarith [mul_le_mul_of_nonneg_left h1 hM0, mul_nonneg (sq_nonneg (max M1 M2)) h7]

/- ### The lower bound -/

/-- The energy of the singular function `u₀ = y r^(-1/4)`. -/
noncomputable def J₀ : ℝ := ∫ z in D, f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2)

lemma J₀_nonneg : 0 ≤ J₀ :=
  setIntegral_nonneg measurableSet_D fun _ _ ↦ zero_le_one.trans (one_le_f _ _ _ _ _)

/-- `∫_D |∇U - V|² / 2 > 0`: a bounded gradient cannot equal `V` near the origin. -/
lemma integral_sq_pos {P Q : ℝ × ℝ → ℝ} (hP : Continuous P) (hQ : Continuous Q) :
    0 < ∫ z in D, ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2 := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ ↦ by positivity)
    (integrableOn_sq hP hQ)]
  obtain ⟨M1, hM1⟩ := exists_bound_D hP
  obtain ⟨M2, hM2⟩ := exists_bound_D hQ
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 4 * (max M1 M2) ^ 2 + 1 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; nlinarith [sq_nonneg (max M1 M2)]
  have hL0 : 0 < L := by linarith
  have hO : IsOpen ({z : ℝ × ℝ | 0 < s z.1 z.2} ∩ {z : ℝ × ℝ | s z.1 z.2 * L ^ 4 < 1}) :=
    (isOpen_lt continuous_const (by unfold s; fun_prop)).inter
      (isOpen_lt (by unfold s; fun_prop) continuous_const)
  have hne : ({z : ℝ × ℝ | 0 < s z.1 z.2} ∩ {z : ℝ × ℝ | s z.1 z.2 * L ^ 4 < 1}).Nonempty := by
    refine ⟨(1 / (2 * L ^ 2), 0), ?_, ?_⟩
    · show 0 < s (1 / (2 * L ^ 2)) 0
      unfold s; positivity
    · show s (1 / (2 * L ^ 2)) 0 * L ^ 4 < 1
      have e : s (1 / (2 * L ^ 2)) 0 * L ^ 4 = 1 / 4 := by
        unfold s; field_simp; ring
      rw [e]; norm_num
  refine (hO.measure_pos volume hne).trans_le (measure_mono ?_)
  rintro z ⟨hz1, hz2⟩
  have hz1' : 0 < s z.1 z.2 := hz1
  have hz2' : s z.1 z.2 * L ^ 4 < 1 := hz2
  have hL4 : 1 ≤ L ^ 4 := one_le_pow₀ hL1
  have hzD : z ∈ D := by
    show s z.1 z.2 < 1
    nlinarith
  refine ⟨?_, hzD⟩
  rw [Function.mem_support]
  intro h0
  have hsum : (P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2 = 0 := by linarith
  have hp : P z - V1 z.1 z.2 = 0 :=
    (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg (Q z - V2 z.1 z.2)]) (sq_nonneg _))
  have hq : Q z - V2 z.1 z.2 = 0 :=
    (pow_eq_zero_iff two_ne_zero).1
      (le_antisymm (by linarith [sq_nonneg (P z - V1 z.1 z.2)]) (sq_nonneg _))
  have hA2 := le_A_sq hz1' hz2'.le
  have hV := V_sq_ge hz1'
  have hP2 : P z ^ 2 ≤ (max M1 M2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hM1 z hzD).trans (le_max_left _ _)) 2
  have hQ2 : Q z ^ 2 ≤ (max M1 M2) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((hM2 z hzD).trans (le_max_right _ _)) 2
  have e1 : V1 z.1 z.2 = P z := by linarith
  have e2 : V2 z.1 z.2 = Q z := by linarith
  rw [e1, e2] at hV
  rw [hL] at hA2
  linarith

/-- **The lower bound.** Every `C¹` function on the plane equal to `y` on the unit circle has
energy strictly larger than `J₀`. -/
theorem lower {U P Q : ℝ × ℝ → ℝ} (hU : Continuous U) (hP : Continuous P) (hQ : Continuous Q)
    (hx : ∀ x y, HasDerivAt (fun t ↦ U (t, y)) (P (x, y)) x)
    (hy : ∀ x y, HasDerivAt (fun t ↦ U (x, t)) (Q (x, y)) y)
    (hb : ∀ z : ℝ × ℝ, s z.1 z.2 = 1 → U z = z.2) :
    ENNReal.ofReal J₀ < ∫⁻ z in D, ENNReal.ofReal (f z.1 z.2 (U z) (P z) (Q z)) := by
  have iV := integrableOn_f_V
  have iC := integrableOn_parts hP hQ
  have iR := integrableOn_sq hP hQ
  have ih : IntegrableOn (fun z ↦ f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2) +
      (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) +
      ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2) D := (iV.add iC).add iR
  have e1 := integral_add (iV.add iC) iR
  have e2 := integral_add iV iC
  have e3 := parts hU hP hQ hx hy hb
  have hR := integral_sq_pos hP hQ
  have hJ := J₀_nonneg
  simp only [Pi.add_apply] at e1 e2
  rw [e2, e3] at e1
  have e4 : ∫ z in D, (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2) +
      (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) +
      ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2) = J₀ +
      ∫ z in D, ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2 := by
    rw [e1]; unfold J₀; ring
  calc ENNReal.ofReal J₀ < ENNReal.ofReal (∫ z in D, (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2) +
        (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) +
        ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2)) :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
    _ ≤ ENNReal.ofReal (∫ z in D, max (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2) +
        (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) +
        ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2) 0) :=
        ENNReal.ofReal_le_ofReal (integral_mono ih ih.pos_part fun z ↦ le_max_left _ _)
    _ = ∫⁻ z in D, ENNReal.ofReal (max (f z.1 z.2 0 (V1 z.1 z.2) (V2 z.1 z.2) +
        (S1 z.1 z.2 * (P z - V1 z.1 z.2) + S2 z.1 z.2 * (Q z - V2 z.1 z.2)) +
        ((P z - V1 z.1 z.2) ^ 2 + (Q z - V2 z.1 z.2) ^ 2) / 2) 0) :=
        ofReal_integral_eq_lintegral_ofReal ih.pos_part (ae_of_all _ fun z ↦ le_max_right _ _)
    _ ≤ ∫⁻ z in D, ENNReal.ofReal (f z.1 z.2 (U z) (P z) (Q z)) :=
        lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal
          (max_le (calibration' z.1 z.2 (U z) (P z) (Q z))
            (zero_le_one.trans (one_le_f _ _ _ _ _)))

end Funktor.Open.P104
