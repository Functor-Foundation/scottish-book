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
import Funktor.Open.P104.Defs

/-!
# Scottish Book Problem 104 (Schauder), literal reading: the integrand satisfies the hypotheses

The integrand `f` of `Funktor/Open/P104/Defs.lean` satisfies Schauder's conditions as recorded in
`ScottishBook104.IsRegularIntegrand`:

* `contDiff_f`: `f` is `C^∞` on `ℝ⁵` (away from the fibre over the origin it is a composition of
  smooth maps; near that fibre it coincides with the polynomial `H`);
* `growth_f`: `f > (p⁴ + q⁴) / 4`;
* `regular_f`: `f_pq² < f_pp f_qq` (the Hessian of `H` is `≥ Id`, the second term is convex in `P`);
* `isRegularIntegrand_f`: the three together.

Also the calibration inequality `calibration`: for `(x, y) ≠ 0`,
`f(X, P) ≥ f(X, V) + ⟨σ, P - V⟩ + |P - V|² / 2`.
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set ScottishBook104
open scoped ContDiff Topology

/- ### Derivatives in `p`, `q` of `H(p, q) + b θ(c₁ p + c₂ q - 1)` -/

section Hessian

variable (b c₁ c₂ : ℝ)

/-- The model integrand at a fixed point `(x, y)`: `H(p, q) + b θ(c₁ p + c₂ q - 1)`. -/
noncomputable def G (p q : ℝ) : ℝ := H p q + b * θ (c₁ * p + c₂ * q - 1)

lemma hasDerivAt_G_p (p q : ℝ) : HasDerivAt (fun p' ↦ G b c₁ c₂ p' q)
    ((1 + p ^ 2 + q ^ 2) * p + b * (θ₁ (c₁ * p + c₂ * q - 1) * c₁)) p := by
  have h1 : HasDerivAt (fun p' : ℝ ↦ p' ^ 2 + q ^ 2) (2 * p) p := by
    simpa using (hasDerivAt_pow 2 p).add_const (q ^ 2)
  have hH : HasDerivAt (fun p' : ℝ ↦ H p' q) ((1 + p ^ 2 + q ^ 2) * p) p := by
    have h := ((h1.div_const 2).const_add 1).add ((h1.pow 2).div_const 4)
    unfold H
    exact h.congr_deriv (by ring)
  have hl : HasDerivAt (fun p' : ℝ ↦ c₁ * p' + c₂ * q - 1) c₁ p := by
    simpa using (((hasDerivAt_id' p).const_mul c₁).add_const (c₂ * q)).sub_const 1
  have hθ : HasDerivAt (fun p' : ℝ ↦ θ (c₁ * p' + c₂ * q - 1))
      (θ₁ (c₁ * p + c₂ * q - 1) * c₁) p :=
    by have h := (hasDerivAt_θ (c₁ * p + c₂ * q - 1)).comp p hl; exact h
  exact hH.add (hθ.const_mul b)

lemma hasDerivAt_G_q (p q : ℝ) : HasDerivAt (fun q' ↦ G b c₁ c₂ p q')
    ((1 + p ^ 2 + q ^ 2) * q + b * (θ₁ (c₁ * p + c₂ * q - 1) * c₂)) q := by
  have h1 : HasDerivAt (fun q' : ℝ ↦ p ^ 2 + q' ^ 2) (2 * q) q := by
    simpa using (hasDerivAt_pow 2 q).const_add (p ^ 2)
  have hH : HasDerivAt (fun q' : ℝ ↦ H p q') ((1 + p ^ 2 + q ^ 2) * q) q := by
    have h := ((h1.div_const 2).const_add 1).add ((h1.pow 2).div_const 4)
    unfold H
    exact h.congr_deriv (by ring)
  have hl : HasDerivAt (fun q' : ℝ ↦ c₁ * p + c₂ * q' - 1) c₂ q := by
    simpa using (((hasDerivAt_id' q).const_mul c₂).const_add (c₁ * p)).sub_const 1
  have hθ : HasDerivAt (fun q' : ℝ ↦ θ (c₁ * p + c₂ * q' - 1))
      (θ₁ (c₁ * p + c₂ * q - 1) * c₂) q :=
    by have h := (hasDerivAt_θ (c₁ * p + c₂ * q - 1)).comp q hl; exact h
  exact hH.add (hθ.const_mul b)

lemma fpp_G (x y z p q : ℝ) : fpp (fun _ _ _ ↦ G b c₁ c₂) x y z p q =
    1 + 3 * p ^ 2 + q ^ 2 + b * expNegInvGlue (c₁ * p + c₂ * q - 1) * c₁ ^ 2 := by
  unfold fpp
  have e : (fun p' ↦ deriv (fun p'' ↦ G b c₁ c₂ p'' q) p') =
      fun p' ↦ (1 + p' ^ 2 + q ^ 2) * p' + b * (θ₁ (c₁ * p' + c₂ * q - 1) * c₁) :=
    funext fun p' ↦ (hasDerivAt_G_p b c₁ c₂ p' q).deriv
  rw [e]
  have h1 : HasDerivAt (fun p' : ℝ ↦ (1 + p' ^ 2 + q ^ 2) * p') (1 + 3 * p ^ 2 + q ^ 2) p := by
    have h0 : HasDerivAt (fun p' : ℝ ↦ 1 + p' ^ 2 + q ^ 2) (2 * p) p := by
      simpa using ((hasDerivAt_pow 2 p).const_add 1).add_const (q ^ 2)
    have h := h0.mul (hasDerivAt_id' p)
    exact h.congr_deriv (by ring)
  have hl : HasDerivAt (fun p' : ℝ ↦ c₁ * p' + c₂ * q - 1) c₁ p := by
    simpa using (((hasDerivAt_id' p).const_mul c₁).add_const (c₂ * q)).sub_const 1
  have hθ : HasDerivAt (fun p' : ℝ ↦ θ₁ (c₁ * p' + c₂ * q - 1))
      (expNegInvGlue (c₁ * p + c₂ * q - 1) * c₁) p :=
    by have h := (hasDerivAt_θ₁ (c₁ * p + c₂ * q - 1)).comp p hl; exact h
  have := h1.add ((hθ.mul_const c₁).const_mul b)
  exact this.deriv.trans (by ring)

lemma fqq_G (x y z p q : ℝ) : fqq (fun _ _ _ ↦ G b c₁ c₂) x y z p q =
    1 + p ^ 2 + 3 * q ^ 2 + b * expNegInvGlue (c₁ * p + c₂ * q - 1) * c₂ ^ 2 := by
  unfold fqq
  have e : (fun q' ↦ deriv (fun q'' ↦ G b c₁ c₂ p q'') q') =
      fun q' ↦ (1 + p ^ 2 + q' ^ 2) * q' + b * (θ₁ (c₁ * p + c₂ * q' - 1) * c₂) :=
    funext fun q' ↦ (hasDerivAt_G_q b c₁ c₂ p q').deriv
  rw [e]
  have h1 : HasDerivAt (fun q' : ℝ ↦ (1 + p ^ 2 + q' ^ 2) * q') (1 + p ^ 2 + 3 * q ^ 2) q := by
    have h0 : HasDerivAt (fun q' : ℝ ↦ 1 + p ^ 2 + q' ^ 2) (2 * q) q := by
      simpa using (hasDerivAt_pow 2 q).const_add (1 + p ^ 2)
    have h := h0.mul (hasDerivAt_id' q)
    exact h.congr_deriv (by ring)
  have hl : HasDerivAt (fun q' : ℝ ↦ c₁ * p + c₂ * q' - 1) c₂ q := by
    simpa using (((hasDerivAt_id' q).const_mul c₂).const_add (c₁ * p)).sub_const 1
  have hθ : HasDerivAt (fun q' : ℝ ↦ θ₁ (c₁ * p + c₂ * q' - 1))
      (expNegInvGlue (c₁ * p + c₂ * q - 1) * c₂) q :=
    by have h := (hasDerivAt_θ₁ (c₁ * p + c₂ * q - 1)).comp q hl; exact h
  have := h1.add ((hθ.mul_const c₂).const_mul b)
  exact this.deriv.trans (by ring)

lemma fpq_G (x y z p q : ℝ) : fpq (fun _ _ _ ↦ G b c₁ c₂) x y z p q =
    2 * p * q + b * expNegInvGlue (c₁ * p + c₂ * q - 1) * (c₁ * c₂) := by
  unfold fpq
  have e : (fun q' ↦ deriv (fun p' ↦ G b c₁ c₂ p' q') p) =
      fun q' ↦ (1 + p ^ 2 + q' ^ 2) * p + b * (θ₁ (c₁ * p + c₂ * q' - 1) * c₁) :=
    funext fun q' ↦ (hasDerivAt_G_p b c₁ c₂ p q').deriv
  rw [e]
  have h1 : HasDerivAt (fun q' : ℝ ↦ (1 + p ^ 2 + q' ^ 2) * p) (2 * q * p) q := by
    have h0 : HasDerivAt (fun q' : ℝ ↦ 1 + p ^ 2 + q' ^ 2) (2 * q) q := by
      simpa using (hasDerivAt_pow 2 q).const_add (1 + p ^ 2)
    exact h0.mul_const p
  have hl : HasDerivAt (fun q' : ℝ ↦ c₁ * p + c₂ * q' - 1) c₂ q := by
    simpa using (((hasDerivAt_id' q).const_mul c₂).const_add (c₁ * p)).sub_const 1
  have hθ : HasDerivAt (fun q' : ℝ ↦ θ₁ (c₁ * p + c₂ * q' - 1))
      (expNegInvGlue (c₁ * p + c₂ * q - 1) * c₂) q :=
    by have h := (hasDerivAt_θ₁ (c₁ * p + c₂ * q - 1)).comp q hl; exact h
  have := h1.add ((hθ.mul_const c₁).const_mul b)
  exact this.deriv.trans (by ring)

/-- The Legendre condition for the model integrand, for `b ≥ 0`. -/
lemma regular_G (hb : 0 ≤ b) (x y z p q : ℝ) :
    fpq (fun _ _ _ ↦ G b c₁ c₂) x y z p q ^ 2 <
      fpp (fun _ _ _ ↦ G b c₁ c₂) x y z p q * fqq (fun _ _ _ ↦ G b c₁ c₂) x y z p q := by
  rw [fpq_G, fpp_G, fqq_G]
  have hg : 0 ≤ b * expNegInvGlue (c₁ * p + c₂ * q - 1) :=
    mul_nonneg hb (expNegInvGlue.nonneg _)
  set g := b * expNegInvGlue (c₁ * p + c₂ * q - 1)
  have key : (1 + 3 * p ^ 2 + q ^ 2 + g * c₁ ^ 2) * (1 + p ^ 2 + 3 * q ^ 2 + g * c₂ ^ 2) -
      (2 * p * q + g * (c₁ * c₂)) ^ 2 = 1 + 4 * (p ^ 2 + q ^ 2) + 3 * (p ^ 2 + q ^ 2) ^ 2 +
      g * (c₁ ^ 2 + c₂ ^ 2 + 2 * (p * c₂ - q * c₁) ^ 2 + (p * c₂) ^ 2 + (q * c₁) ^ 2 +
        (q * c₂) ^ 2 + (p * c₁) ^ 2) := by ring
  have h2 : 0 ≤ g * (c₁ ^ 2 + c₂ ^ 2 + 2 * (p * c₂ - q * c₁) ^ 2 + (p * c₂) ^ 2 + (q * c₁) ^ 2 +
        (q * c₂) ^ 2 + (p * c₁) ^ 2) := mul_nonneg hg (by positivity)
  have h3 : 0 ≤ 4 * (p ^ 2 + q ^ 2) + 3 * (p ^ 2 + q ^ 2) ^ 2 := by positivity
  linarith

end Hessian

lemma f_eq_G (x y z p q : ℝ) :
    f x y z p q = G (B x y) (2 * T1 x y / m x y) (2 * T2 x y / m x y) p q := rfl

/-- The Legendre condition `f_pq² < f_pp f_qq`. -/
theorem regular_f (x y z p q : ℝ) :
    fpq f x y z p q ^ 2 < fpp f x y z p q * fqq f x y z p q := by
  have h := regular_G (B x y) (2 * T1 x y / m x y) (2 * T2 x y / m x y) (B_nonneg x y) x y z p q
  unfold fpq fpp fqq at h ⊢
  simp only [f_eq_G]
  exact h

/-- The growth condition with `M = 1/4`, `a = 2`. -/
theorem growth_f (x y z p q : ℝ) :
    1 / 4 * (|p| ^ ((2 : ℝ) + 2) + |q| ^ ((2 : ℝ) + 2)) < f x y z p q := by
  have hp : |p| ^ ((2 : ℝ) + 2) = p ^ 4 := by
    rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs]
    exact abs_of_nonneg (by positivity)
  have hq : |q| ^ ((2 : ℝ) + 2) = q ^ 4 := by
    rw [show (2 : ℝ) + 2 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs]
    exact abs_of_nonneg (by positivity)
  rw [hp, hq]
  refine lt_of_lt_of_le ?_ (H_le_f x y z p q)
  unfold H
  nlinarith [sq_nonneg p, sq_nonneg q, mul_nonneg (sq_nonneg p) (sq_nonneg q)]

/- ### Smoothness -/

section Smooth

/-- The type of the five variables `(x, y, z, p, q)`. -/
local notation "E5" => ℝ × ℝ × ℝ × ℝ × ℝ

lemma contDiff_H5 : ContDiff ℝ ∞ (fun w : E5 ↦ H w.2.2.2.1 w.2.2.2.2) := by
  unfold H; fun_prop

lemma contDiffAt_f_of_pos (w₀ : E5) (h : 0 < s w₀.1 w₀.2.1) :
    ContDiffAt ℝ ∞ (fun w : E5 ↦ f w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w₀ := by
  have hA : ContDiffAt ℝ ∞ (fun w : E5 ↦ A w.1 w.2.1) w₀ := by
    unfold A s
    exact ContDiffAt.rpow_const_of_ne (by fun_prop) h.ne'
  have hξ : ContDiffAt ℝ ∞ (fun w : E5 ↦ ξ w.1 w.2.1) w₀ := (hA.pow 4).mul (by fun_prop)
  have hη : ContDiffAt ℝ ∞ (fun w : E5 ↦ η w.1 w.2.1) w₀ := (hA.pow 4).mul (by fun_prop)
  have hAξη : ContDiffAt ℝ ∞ (fun w : E5 ↦ (A w.1 w.2.1, ξ w.1 w.2.1, η w.1 w.2.1)) w₀ :=
    hA.prodMk (hξ.prodMk hη)
  have ht1 : ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ t1 u.1 u.2.1 u.2.2) := by
    unfold t1 g1 v1 v2; fun_prop
  have ht2 : ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ t2 u.1 u.2.1 u.2.2) := by
    unfold t2 g2 v1 v2; fun_prop
  have hmm : ContDiff ℝ ∞ (fun u : ℝ × ℝ × ℝ ↦ mm u.1 u.2.1 u.2.2) := by
    unfold mm t1 t2 g1 g2 v1 v2; fun_prop
  have hT1 : ContDiffAt ℝ ∞ (fun w : E5 ↦ T1 w.1 w.2.1) w₀ := ht1.contDiffAt.comp w₀ hAξη
  have hT2 : ContDiffAt ℝ ∞ (fun w : E5 ↦ T2 w.1 w.2.1) w₀ := ht2.contDiffAt.comp w₀ hAξη
  have hm : ContDiffAt ℝ ∞ (fun w : E5 ↦ m w.1 w.2.1) w₀ := hmm.contDiffAt.comp w₀ hAξη
  have hm0 : m w₀.1 w₀.2.1 ≠ 0 := (m_pos h).ne'
  have hp : ContDiffAt ℝ ∞ (fun w : E5 ↦ w.2.2.2.1) w₀ := by fun_prop
  have hq : ContDiffAt ℝ ∞ (fun w : E5 ↦ w.2.2.2.2) w₀ := by fun_prop
  have hℓ : ContDiffAt ℝ ∞ (fun w : E5 ↦ ℓ w.1 w.2.1 w.2.2.2.1 w.2.2.2.2) w₀ :=
    ((((contDiffAt_const.mul hT1).div hm hm0).mul hp).add
      (((contDiffAt_const.mul hT2).div hm hm0).mul hq)).sub contDiffAt_const
  have hθ : ContDiffAt ℝ ∞ (fun w : E5 ↦ θ (ℓ w.1 w.2.1 w.2.2.2.1 w.2.2.2.2)) w₀ :=
    contDiff_θ.contDiffAt.comp w₀ hℓ
  have hB : ContDiffAt ℝ ∞ (fun w : E5 ↦ B w.1 w.2.1) w₀ := hm.div_const _
  exact contDiff_H5.contDiffAt.add (hB.mul hθ)

lemma contDiffAt_f_of_zero (w₀ : E5) (h : s w₀.1 w₀.2.1 = 0) :
    ContDiffAt ℝ ∞ (fun w : E5 ↦ f w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) w₀ := by
  refine contDiff_H5.contDiffAt.congr_of_eventuallyEq ?_
  set R : ℝ := 576 * (w₀.2.2.2.1 ^ 2 + w₀.2.2.2.2 ^ 2 + 1) with hR
  have hR0 : 0 < R := by positivity
  have hU1 : IsOpen {w : E5 | s w.1 w.2.1 * R ^ 4 < 1} := by
    unfold s; exact isOpen_lt (by fun_prop) (by fun_prop)
  have hU2 : IsOpen {w : E5 | 576 * (w.2.2.2.1 ^ 2 + w.2.2.2.2 ^ 2) < R} :=
    isOpen_lt (by fun_prop) (by fun_prop)
  have hmem : w₀ ∈ {w : E5 | s w.1 w.2.1 * R ^ 4 < 1} ∩
      {w : E5 | 576 * (w.2.2.2.1 ^ 2 + w.2.2.2.2 ^ 2) < R} := by
    refine ⟨?_, ?_⟩
    · show s w₀.1 w₀.2.1 * R ^ 4 < 1
      rw [h]; norm_num
    · show 576 * (w₀.2.2.2.1 ^ 2 + w₀.2.2.2.2 ^ 2) < R
      rw [hR]; linarith
  filter_upwards [(hU1.inter hU2).mem_nhds hmem] with w hw
  obtain ⟨hw1, hw2⟩ := hw
  refine f_eq_H _ ?_
  rcases s_pos_or_zero w.1 w.2.1 with hs | hs
  · exact Or.inr ((le_of_lt hw2).trans (le_A_sq hs (le_of_lt hw1)))
  · exact Or.inl hs

/-- `f` is smooth on `ℝ⁵`. -/
theorem contDiff_f : ContDiff ℝ ∞ (fun w : E5 ↦ f w.1 w.2.1 w.2.2.1 w.2.2.2.1 w.2.2.2.2) :=
  contDiff_iff_contDiffAt.2 fun w₀ ↦ by
    rcases s_pos_or_zero w₀.1 w₀.2.1 with h | h
    · exact contDiffAt_f_of_pos w₀ h
    · exact contDiffAt_f_of_zero w₀ h

end Smooth

/-- The integrand `f` satisfies Schauder's conditions. -/
theorem isRegularIntegrand_f : IsRegularIntegrand f where
  contDiff := contDiff_f
  growth := ⟨1 / 4, by norm_num, 2, by norm_num, growth_f⟩
  regular := regular_f

/- ### The calibration inequality -/

lemma S1_eq (x y : ℝ) : S1 x y = T1 x y + (1 + V1 x y ^ 2 + V2 x y ^ 2) * V1 x y := by
  unfold S1 T1 V1 V2 t1; ring

lemma S2_eq (x y : ℝ) : S2 x y = T2 x y + (1 + V1 x y ^ 2 + V2 x y ^ 2) * V2 x y := by
  unfold S2 T2 V1 V2 t2; ring

/-- The value of the integrand along the singular gradient. -/
lemma f_V {x y : ℝ} (h : 0 < s x y) (z : ℝ) :
    f x y z (V1 x y) (V2 x y) = H (V1 x y) (V2 x y) + B x y * θ 1 := by
  unfold f; rw [ℓ_V h]

/-- Quantitative convexity of `H`. -/
lemma H_convex (p q a b : ℝ) :
    H a b + (1 + a ^ 2 + b ^ 2) * (a * (p - a) + b * (q - b)) +
      ((p - a) ^ 2 + (q - b) ^ 2) / 2 ≤ H p q := by
  unfold H
  nlinarith [sq_nonneg (p ^ 2 + q ^ 2 - a ^ 2 - b ^ 2),
    mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b))
      (add_nonneg (sq_nonneg (p - a)) (sq_nonneg (q - b)))]

/-- **Calibration inequality.** For `(x, y) ≠ 0` and all `P = (p, q)`:
`f(X, P) ≥ f(X, V) + ⟨σ, P - V⟩ + |P - V|² / 2`. -/
theorem calibration {x y : ℝ} (h : 0 < s x y) (z p q : ℝ) :
    f x y z (V1 x y) (V2 x y) + (S1 x y * (p - V1 x y) + S2 x y * (q - V2 x y)) +
      ((p - V1 x y) ^ 2 + (q - V2 x y) ^ 2) / 2 ≤ f x y z p q := by
  have hm := m_pos h
  have hθ1 := θ₁_one_pos
  rw [f_V h, S1_eq, S2_eq]
  have hH := H_convex p q (V1 x y) (V2 x y)
  have ht := mul_le_mul_of_nonneg_left (θ_tangent (ℓ x y p q)) (B_nonneg x y)
  have hB : B x y * (θ₁ 1 * (ℓ x y p q - 1)) =
      T1 x y * (p - V1 x y) + T2 x y * (q - V2 x y) := by
    have hmV : T1 x y * V1 x y + T2 x y * V2 x y = m x y := rfl
    rw [ℓ_eq h]
    unfold B
    field_simp
    linear_combination (2 : ℝ) * hmV
  unfold f
  nlinarith
