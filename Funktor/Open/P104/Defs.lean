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
import FormalConjectures.ScottishBook.«104»

/-!
# Scottish Book Problem 104 (Schauder), literal reading: definitions and pointwise estimates

Work in progress towards a formal check that the literal statement recorded in
`FormalConjectures/ScottishBook/104.lean` is false (a remark on the wording of the entry, not a
solution of a research problem). The mathematics follows the human proof kept with the project
notes (`wyniki/104-dowod.md`), with `α = 3/4`, `κ = 1/4`, `C₁ = 4`, `C₃ = 8`.

Notation. For `(x, y) ≠ 0` put `r = √(x² + y²)`, `a = r^(-1/4)` and `(u, v) = (x, y) / r`. Then
`a⁴ = 1 / r`, so `u = a⁴ x`, `v = a⁴ y` and `u² + v² = 1`. All objects of the proof are polynomials
in `a, u, v`:

* `V = ∇ (y r^(-1/4)) = a (-u v / 4, u² + 3 v² / 4)`, the gradient of the singular function;
* `σ = (u v (a + 6 a³), a (3 u² + 4 v²) + a³ (2 u² + 8 v²))`, a divergence-free field;
* `τ = σ - (1 + |V|²) V` and `m = ⟨τ, V⟩ ≥ 2 a² + a⁴`.

At the origin the real power `0 ^ (-1/8)` is `0` in Lean, so `a = 0` and all fields vanish; this
makes the integrand below equal to `H` over the origin without a case distinction.

The integrand is `f(x, y, z, p, q) = H(p, q) + B(x, y) θ(ℓ(x, y, p, q))`, where
`H = 1 + |P|² / 2 + |P|⁴ / 4`, `θ` is a smooth convex function vanishing on `(-∞, 0]`
(the second primitive of `expNegInvGlue`), `B = m / (2 θ'(1))` and `ℓ = 2 ⟨P, τ⟩ / m - 1`.

Main statements of this file:
* `v_sq`, `gv`, `g_sq_le`, `t_sq_le`, `mm_ge`, `mm_le`, `two_mul_le`: the pointwise algebra;
* `θ_tangent`, `θ_mono`, `θ_of_nonpos`, `contDiff_θ`: properties of `θ`;
* `f_eq_H`: `f = H` as soon as `576 |P|² ≤ a²` (in particular near the fibre over the origin).
-/

namespace Funktor.Open.P104

open Real MeasureTheory Set
open scoped ContDiff Topology

noncomputable section

/- ### Algebra in the variables `a = r^(-1/4)`, `(u, v) = X / r` -/

section Algebra

/-- First component of `V`. -/
def v1 (a u v : ℝ) : ℝ := -(a * u * v) / 4

/-- Second component of `V`. -/
def v2 (a u v : ℝ) : ℝ := a * (u ^ 2 + 3 / 4 * v ^ 2)

/-- First component of `σ`. -/
def g1 (a u v : ℝ) : ℝ := u * v * (a + 6 * a ^ 3)

/-- Second component of `σ`. -/
def g2 (a u v : ℝ) : ℝ := a * (3 * u ^ 2 + 4 * v ^ 2) + a ^ 3 * (2 * u ^ 2 + 8 * v ^ 2)

/-- First component of `τ = σ - (1 + |V|²) V`. -/
def t1 (a u v : ℝ) : ℝ := g1 a u v - (1 + v1 a u v ^ 2 + v2 a u v ^ 2) * v1 a u v

/-- Second component of `τ = σ - (1 + |V|²) V`. -/
def t2 (a u v : ℝ) : ℝ := g2 a u v - (1 + v1 a u v ^ 2 + v2 a u v ^ 2) * v2 a u v

/-- `m = ⟨τ, V⟩`. -/
def mm (a u v : ℝ) : ℝ := t1 a u v * v1 a u v + t2 a u v * v2 a u v

variable {a u v : ℝ}

lemma v_sq (h : u ^ 2 + v ^ 2 = 1) :
    v1 a u v ^ 2 + v2 a u v ^ 2 = a ^ 2 * (u ^ 2 + 9 / 16 * v ^ 2) := by
  unfold v1 v2
  linear_combination (a ^ 2 * (u ^ 2 + 9 / 16 * v ^ 2)) * h

lemma v_sq_nonneg : 0 ≤ v1 a u v ^ 2 + v2 a u v ^ 2 := by positivity

lemma v_sq_le (h : u ^ 2 + v ^ 2 = 1) : v1 a u v ^ 2 + v2 a u v ^ 2 ≤ a ^ 2 := by
  have hu : u ^ 2 = 1 - v ^ 2 := by linarith
  rw [v_sq h, hu]
  nlinarith [mul_nonneg (sq_nonneg a) (sq_nonneg v)]

lemma v_sq_ge (h : u ^ 2 + v ^ 2 = 1) : 9 / 16 * a ^ 2 ≤ v1 a u v ^ 2 + v2 a u v ^ 2 := by
  have hu : u ^ 2 = 1 - v ^ 2 := by linarith
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [sq_nonneg u]
  rw [v_sq h, hu]
  nlinarith [mul_nonneg (sq_nonneg a) h1]

lemma gv (h : u ^ 2 + v ^ 2 = 1) :
    g1 a u v * v1 a u v + g2 a u v * v2 a u v = 3 * a ^ 2 + a ^ 4 * (2 * u ^ 2 + 6 * v ^ 2) := by
  unfold g1 g2 v1 v2
  linear_combination (3 * a ^ 2 * (u ^ 2 + v ^ 2 + 1) + a ^ 4 * (2 * u ^ 2 + 6 * v ^ 2)) * h

lemma g_sq_le (h : u ^ 2 + v ^ 2 = 1) :
    g1 a u v ^ 2 + g2 a u v ^ 2 ≤ 16 * a ^ 2 + 64 * a ^ 4 + 64 * a ^ 6 := by
  have hu : u ^ 2 = 1 - v ^ 2 := by linarith
  have h1 : 0 ≤ 1 - v ^ 2 := by nlinarith [sq_nonneg u]
  have e1 : g1 a u v ^ 2 = (1 - v ^ 2) * v ^ 2 * (a + 6 * a ^ 3) ^ 2 := by
    unfold g1; rw [← hu]; ring
  have e2 : g2 a u v = a * (3 + v ^ 2) + a ^ 3 * (2 + 6 * v ^ 2) := by
    unfold g2; rw [hu]; ring
  rw [e1, e2]
  have h2 : 0 ≤ a ^ 2 * (1 - v ^ 2) := mul_nonneg (sq_nonneg a) h1
  have h4 : 0 ≤ a ^ 4 * (1 - v ^ 2) := mul_nonneg (by positivity) h1
  have h6 : 0 ≤ a ^ 6 * (1 - v ^ 2) := mul_nonneg (by positivity) h1
  nlinarith [h2, h4, h6]

lemma t_sq_le (h : u ^ 2 + v ^ 2 = 1) :
    t1 a u v ^ 2 + t2 a u v ^ 2 ≤ 144 * (a + a ^ 3) ^ 2 := by
  have hW0 : 0 ≤ v1 a u v ^ 2 + v2 a u v ^ 2 := v_sq_nonneg
  have hW : v1 a u v ^ 2 + v2 a u v ^ 2 ≤ a ^ 2 := v_sq_le h
  have hg := g_sq_le (a := a) h
  unfold t1 t2
  set W := v1 a u v ^ 2 + v2 a u v ^ 2 with hWdef
  have e : (1 + v1 a u v ^ 2 + v2 a u v ^ 2) = 1 + W := by rw [hWdef]; ring
  rw [e]
  have h1 : (g1 a u v - (1 + W) * v1 a u v) ^ 2 ≤
      2 * g1 a u v ^ 2 + 2 * ((1 + W) * v1 a u v) ^ 2 := by
    nlinarith [sq_nonneg (g1 a u v + (1 + W) * v1 a u v)]
  have h2 : (g2 a u v - (1 + W) * v2 a u v) ^ 2 ≤
      2 * g2 a u v ^ 2 + 2 * ((1 + W) * v2 a u v) ^ 2 := by
    nlinarith [sq_nonneg (g2 a u v + (1 + W) * v2 a u v)]
  have h3 : ((1 + W) * v1 a u v) ^ 2 + ((1 + W) * v2 a u v) ^ 2 = (1 + W) ^ 2 * W := by
    rw [hWdef]; ring
  have h4 : (1 + W) ^ 2 * W ≤ (1 + a ^ 2) ^ 2 * a ^ 2 := by gcongr
  nlinarith [sq_nonneg a, sq_nonneg (a ^ 2), sq_nonneg (a ^ 3)]

lemma mm_eq : mm a u v = g1 a u v * v1 a u v + g2 a u v * v2 a u v -
    (1 + (v1 a u v ^ 2 + v2 a u v ^ 2)) * (v1 a u v ^ 2 + v2 a u v ^ 2) := by
  unfold mm t1 t2; ring

lemma mm_ge (h : u ^ 2 + v ^ 2 = 1) : 2 * a ^ 2 + a ^ 4 ≤ mm a u v := by
  have hW0 : 0 ≤ v1 a u v ^ 2 + v2 a u v ^ 2 := v_sq_nonneg
  have hW : v1 a u v ^ 2 + v2 a u v ^ 2 ≤ a ^ 2 := v_sq_le h
  rw [mm_eq, gv h]
  set W := v1 a u v ^ 2 + v2 a u v ^ 2
  have h4 : (1 + W) * W ≤ (1 + a ^ 2) * a ^ 2 := by gcongr
  have hu : u ^ 2 = 1 - v ^ 2 := by linarith
  rw [hu]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a ^ 4) (sq_nonneg v)]

lemma mm_le (h : u ^ 2 + v ^ 2 = 1) : mm a u v ≤ 3 * a ^ 2 + 6 * a ^ 4 := by
  have hW0 : 0 ≤ v1 a u v ^ 2 + v2 a u v ^ 2 := v_sq_nonneg
  rw [mm_eq, gv h]
  set W := v1 a u v ^ 2 + v2 a u v ^ 2
  have h4 : 0 ≤ (1 + W) * W := by positivity
  have hv : v ^ 2 = 1 - u ^ 2 := by linarith
  rw [hv]
  nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ a ^ 4) (sq_nonneg u)]

/-- `2 ⟨P, τ⟩ ≤ 24 c m` whenever `|P| ≤ c a`. -/
lemma two_mul_le (h : u ^ 2 + v ^ 2 = 1) (ha : 0 ≤ a) {c p q : ℝ} (hc : 0 ≤ c)
    (hpq : p ^ 2 + q ^ 2 ≤ c ^ 2 * a ^ 2) :
    2 * (t1 a u v * p + t2 a u v * q) ≤ 24 * c * mm a u v := by
  have hm : a * (a + a ^ 3) ≤ mm a u v := by
    have := mm_ge (a := a) h
    nlinarith [sq_nonneg a]
  have hm0 : 0 ≤ a * (a + a ^ 3) := by positivity
  have ht := t_sq_le (a := a) h
  have hcs : (t1 a u v * p + t2 a u v * q) ^ 2 ≤
      (t1 a u v ^ 2 + t2 a u v ^ 2) * (p ^ 2 + q ^ 2) := by
    nlinarith [sq_nonneg (t1 a u v * q - t2 a u v * p)]
  have h1 : (t1 a u v ^ 2 + t2 a u v ^ 2) * (p ^ 2 + q ^ 2) ≤
      144 * (a + a ^ 3) ^ 2 * (c ^ 2 * a ^ 2) := by
    gcongr
  have h2 : (2 * (t1 a u v * p + t2 a u v * q)) ^ 2 ≤ (24 * c * (a * (a + a ^ 3))) ^ 2 := by
    nlinarith
  have h3 : 2 * (t1 a u v * p + t2 a u v * q) ≤ 24 * c * (a * (a + a ^ 3)) :=
    (abs_le_of_sq_le_sq' h2 (by positivity)).2
  have h4 : 24 * c * (a * (a + a ^ 3)) ≤ 24 * c * mm a u v := by gcongr
  linarith

end Algebra

/- ### The function `θ` -/

section Theta

/-- `θ₁(t) = ∫₀ᵗ expNegInvGlue`, the derivative of `θ`. -/
def θ₁ (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..t, expNegInvGlue w

/-- `θ(t) = ∫₀ᵗ θ₁`: smooth, convex, nondecreasing, zero on `(-∞, 0]`. -/
def θ (t : ℝ) : ℝ := ∫ w in (0 : ℝ)..t, θ₁ w

lemma continuous_glue : Continuous expNegInvGlue := (expNegInvGlue.contDiff (n := 0)).continuous

lemma hasDerivAt_θ₁ (t : ℝ) : HasDerivAt θ₁ (expNegInvGlue t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_glue.intervalIntegrable _ _)
    (continuous_glue.stronglyMeasurableAtFilter _ _) continuous_glue.continuousAt

lemma deriv_θ₁ : deriv θ₁ = expNegInvGlue := funext fun t ↦ (hasDerivAt_θ₁ t).deriv

lemma differentiable_θ₁ : Differentiable ℝ θ₁ := fun t ↦ (hasDerivAt_θ₁ t).differentiableAt

lemma continuous_θ₁ : Continuous θ₁ := differentiable_θ₁.continuous

lemma contDiff_θ₁ : ContDiff ℝ ∞ θ₁ :=
  contDiff_infty_iff_deriv.2 ⟨differentiable_θ₁, by rw [deriv_θ₁]; exact expNegInvGlue.contDiff⟩

lemma hasDerivAt_θ (t : ℝ) : HasDerivAt θ (θ₁ t) t :=
  intervalIntegral.integral_hasDerivAt_right (continuous_θ₁.intervalIntegrable _ _)
    (continuous_θ₁.stronglyMeasurableAtFilter _ _) continuous_θ₁.continuousAt

lemma deriv_θ : deriv θ = θ₁ := funext fun t ↦ (hasDerivAt_θ t).deriv

lemma differentiable_θ : Differentiable ℝ θ := fun t ↦ (hasDerivAt_θ t).differentiableAt

lemma contDiff_θ : ContDiff ℝ ∞ θ :=
  contDiff_infty_iff_deriv.2 ⟨differentiable_θ, by rw [deriv_θ]; exact contDiff_θ₁⟩

lemma θ₁_mono : Monotone θ₁ :=
  monotone_of_deriv_nonneg differentiable_θ₁ fun t ↦ by
    rw [deriv_θ₁]; exact expNegInvGlue.nonneg t

lemma θ₁_zero : θ₁ 0 = 0 := by simp [θ₁]

lemma θ₁_nonneg (t : ℝ) : 0 ≤ θ₁ t := by
  rcases le_total 0 t with h | h
  · simpa [θ₁_zero] using θ₁_mono h
  · have : θ₁ t = ∫ _w in (0 : ℝ)..t, (0 : ℝ) := by
      unfold θ₁
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [uIcc_of_ge h] at hw
      exact expNegInvGlue.zero_of_nonpos hw.2
    rw [this]; simp

lemma θ₁_one_pos : 0 < θ₁ 1 :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (continuous_glue.intervalIntegrable _ _)
    (fun _ hw ↦ expNegInvGlue.pos_of_pos hw.1) one_pos

lemma θ_mono : Monotone θ :=
  monotone_of_deriv_nonneg differentiable_θ fun t ↦ by rw [deriv_θ]; exact θ₁_nonneg t

lemma θ_zero : θ 0 = 0 := by simp [θ]

lemma θ₁_of_nonpos {t : ℝ} (h : t ≤ 0) : θ₁ t = 0 :=
  le_antisymm (by simpa [θ₁_zero] using θ₁_mono h) (θ₁_nonneg t)

lemma θ_of_nonpos {t : ℝ} (h : t ≤ 0) : θ t = 0 := by
  have : θ t = ∫ _w in (0 : ℝ)..t, (0 : ℝ) := by
    unfold θ
    refine intervalIntegral.integral_congr fun w hw ↦ ?_
    rw [uIcc_of_ge h] at hw
    exact θ₁_of_nonpos hw.2
  rw [this]; simp

lemma θ_nonneg (t : ℝ) : 0 ≤ θ t := by
  rcases le_total 0 t with h | h
  · simpa [θ_zero] using θ_mono h
  · rw [θ_of_nonpos h]

/-- The tangent line of the convex function `θ` at `1` lies below its graph. -/
lemma θ_tangent (t : ℝ) : θ 1 + θ₁ 1 * (t - 1) ≤ θ t := by
  have hd : ∀ w, HasDerivAt (fun w ↦ θ w - θ₁ 1 * w) (θ₁ w - θ₁ 1) w := fun w ↦ by
    have h := (hasDerivAt_θ w).sub ((hasDerivAt_id' w).const_mul (θ₁ 1))
    rw [mul_one] at h
    exact h
  have hdiff : Differentiable ℝ (fun w ↦ θ w - θ₁ 1 * w) := fun w ↦ (hd w).differentiableAt
  rcases le_total 1 t with h | h
  · have hmono : MonotoneOn (fun w ↦ θ w - θ₁ 1 * w) (Ici 1) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 1) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun w hw ↦ by
          rw [interior_Ici] at hw
          rw [(hd w).deriv]
          exact sub_nonneg.2 (θ₁_mono (le_of_lt hw))
    have := hmono (mem_Ici.2 le_rfl) (mem_Ici.2 h) h
    simp only at this
    linarith
  · have hanti : AntitoneOn (fun w ↦ θ w - θ₁ 1 * w) (Iic 1) :=
      antitoneOn_of_deriv_nonpos (convex_Iic 1) hdiff.continuous.continuousOn
        hdiff.differentiableOn fun w hw ↦ by
          rw [interior_Iic] at hw
          rw [(hd w).deriv]
          exact sub_nonpos.2 (θ₁_mono (le_of_lt hw))
    have := hanti (mem_Iic.2 h) (mem_Iic.2 le_rfl) h
    simp only at this
    linarith

end Theta

/- ### The fields on the plane -/

/-- `s = x² + y² = r²`. -/
def s (x y : ℝ) : ℝ := x ^ 2 + y ^ 2

/-- `A = r^(-1/4) = s^(-1/8)`; equal to `0` at the origin. -/
def A (x y : ℝ) : ℝ := s x y ^ (-(1 / 8) : ℝ)

/-- `ξ = x / r`, written as `A⁴ x`. -/
def ξ (x y : ℝ) : ℝ := A x y ^ 4 * x

/-- `η = y / r`, written as `A⁴ y`. -/
def η (x y : ℝ) : ℝ := A x y ^ 4 * y

/-- First component of `V = ∇(y r^(-1/4))`. -/
def V1 (x y : ℝ) : ℝ := v1 (A x y) (ξ x y) (η x y)

/-- Second component of `V = ∇(y r^(-1/4))`. -/
def V2 (x y : ℝ) : ℝ := v2 (A x y) (ξ x y) (η x y)

/-- First component of the divergence-free field `σ`. -/
def S1 (x y : ℝ) : ℝ := g1 (A x y) (ξ x y) (η x y)

/-- Second component of the divergence-free field `σ`. -/
def S2 (x y : ℝ) : ℝ := g2 (A x y) (ξ x y) (η x y)

/-- First component of `τ = σ - ∇H(V)`. -/
def T1 (x y : ℝ) : ℝ := t1 (A x y) (ξ x y) (η x y)

/-- Second component of `τ = σ - ∇H(V)`. -/
def T2 (x y : ℝ) : ℝ := t2 (A x y) (ξ x y) (η x y)

/-- `m = ⟨τ, V⟩`. -/
def m (x y : ℝ) : ℝ := mm (A x y) (ξ x y) (η x y)

lemma s_nonneg (x y : ℝ) : 0 ≤ s x y := by unfold s; positivity

lemma s_eq_zero_iff {x y : ℝ} : s x y = 0 ↔ x = 0 ∧ y = 0 := by
  unfold s
  constructor
  · intro h
    exact ⟨by nlinarith [sq_nonneg x, sq_nonneg y], by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · rintro ⟨rfl, rfl⟩; norm_num

lemma s_pos_or_zero (x y : ℝ) : 0 < s x y ∨ s x y = 0 :=
  (s_nonneg x y).lt_or_eq.imp id Eq.symm

lemma A_nonneg (x y : ℝ) : 0 ≤ A x y := Real.rpow_nonneg (s_nonneg x y) _

lemma A_pos {x y : ℝ} (h : 0 < s x y) : 0 < A x y := Real.rpow_pos_of_pos h _

lemma A_of_s_eq_zero {x y : ℝ} (h : s x y = 0) : A x y = 0 := by
  unfold A; rw [h]; exact Real.zero_rpow (by norm_num)

lemma A_pow_eight {x y : ℝ} (h : 0 < s x y) : A x y ^ 8 * s x y = 1 := by
  unfold A
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
  have e : (-(1 / 8) : ℝ) * ((8 : ℕ) : ℝ) = -1 := by norm_num
  rw [e, Real.rpow_neg_one, inv_mul_cancel₀ h.ne']

lemma ξ_sq_add_η_sq {x y : ℝ} (h : 0 < s x y) : ξ x y ^ 2 + η x y ^ 2 = 1 := by
  have := A_pow_eight h
  unfold s at this
  unfold ξ η
  linear_combination this

/-- `A² ≥ R` on the disc `s R⁴ ≤ 1` (punctured): `A` blows up at the origin. -/
lemma le_A_sq {x y R : ℝ} (hs : 0 < s x y) (h : s x y * R ^ 4 ≤ 1) :
    R ≤ A x y ^ 2 := by
  by_contra hcon
  rw [not_le] at hcon
  have h1 : (A x y ^ 2) ^ 4 < R ^ 4 := pow_lt_pow_left₀ hcon (by positivity) (by norm_num)
  have h2 := A_pow_eight hs
  nlinarith [mul_lt_mul_of_pos_right h1 hs]

lemma V_sq_le (x y : ℝ) : V1 x y ^ 2 + V2 x y ^ 2 ≤ A x y ^ 2 := by
  rcases s_pos_or_zero x y with h | h
  · exact v_sq_le (ξ_sq_add_η_sq h)
  · simp [V1, V2, v1, v2, A_of_s_eq_zero h]

lemma V_sq_ge {x y : ℝ} (h : 0 < s x y) : 9 / 16 * A x y ^ 2 ≤ V1 x y ^ 2 + V2 x y ^ 2 :=
  v_sq_ge (ξ_sq_add_η_sq h)

lemma m_ge {x y : ℝ} (h : 0 < s x y) : 2 * A x y ^ 2 + A x y ^ 4 ≤ m x y :=
  mm_ge (ξ_sq_add_η_sq h)

lemma m_pos {x y : ℝ} (h : 0 < s x y) : 0 < m x y := by
  have := m_ge h
  have := A_pos h
  nlinarith [sq_pos_of_pos this, pow_pos this 4]

lemma m_of_s_eq_zero {x y : ℝ} (h : s x y = 0) : m x y = 0 := by
  simp [m, mm, t1, t2, v1, v2, g1, g2, A_of_s_eq_zero h]

lemma m_nonneg (x y : ℝ) : 0 ≤ m x y := by
  rcases s_pos_or_zero x y with h | h
  · exact (m_pos h).le
  · rw [m_of_s_eq_zero h]

lemma m_le (x y : ℝ) : m x y ≤ 3 * A x y ^ 2 + 6 * A x y ^ 4 := by
  rcases s_pos_or_zero x y with h | h
  · exact mm_le (ξ_sq_add_η_sq h)
  · rw [m_of_s_eq_zero h]; positivity

lemma T_sq_le (x y : ℝ) : T1 x y ^ 2 + T2 x y ^ 2 ≤ 144 * (A x y + A x y ^ 3) ^ 2 := by
  rcases s_pos_or_zero x y with h | h
  · exact t_sq_le (ξ_sq_add_η_sq h)
  · simp [T1, T2, t1, t2, v1, v2, g1, g2, A_of_s_eq_zero h]

lemma S_sq_le (x y : ℝ) :
    S1 x y ^ 2 + S2 x y ^ 2 ≤ 16 * A x y ^ 2 + 64 * A x y ^ 4 + 64 * A x y ^ 6 := by
  rcases s_pos_or_zero x y with h | h
  · exact g_sq_le (ξ_sq_add_η_sq h)
  · simp [S1, S2, g1, g2, A_of_s_eq_zero h]

lemma SV {x y : ℝ} (h : 0 < s x y) : S1 x y * V1 x y + S2 x y * V2 x y =
    3 * A x y ^ 2 + A x y ^ 4 * (2 * ξ x y ^ 2 + 6 * η x y ^ 2) :=
  gv (ξ_sq_add_η_sq h)

/-- `2 ⟨P, τ⟩ ≤ 24 c m` whenever `|P| ≤ c A` (away from the origin). -/
lemma two_mul_T_le {x y : ℝ} (h : 0 < s x y) {c p q : ℝ} (hc : 0 ≤ c)
    (hpq : p ^ 2 + q ^ 2 ≤ c ^ 2 * A x y ^ 2) :
    2 * (T1 x y * p + T2 x y * q) ≤ 24 * c * m x y :=
  two_mul_le (ξ_sq_add_η_sq h) (A_nonneg x y) hc hpq

/- ### The integrand -/

/-- The base integrand `H(P) = 1 + |P|² / 2 + |P|⁴ / 4`. -/
def H (p q : ℝ) : ℝ := 1 + (p ^ 2 + q ^ 2) / 2 + (p ^ 2 + q ^ 2) ^ 2 / 4

/-- The coefficient `B = m / (2 θ'(1))`. -/
def B (x y : ℝ) : ℝ := m x y / (2 * θ₁ 1)

/-- The argument of `θ`: `ℓ(P) = 2 ⟨P, τ⟩ / m - 1`, affine in `P`. -/
def ℓ (x y p q : ℝ) : ℝ := 2 * T1 x y / m x y * p + 2 * T2 x y / m x y * q - 1

/-- The integrand of the counterexample; it does not depend on `z`. -/
def f (x y _z p q : ℝ) : ℝ := H p q + B x y * θ (ℓ x y p q)

lemma B_nonneg (x y : ℝ) : 0 ≤ B x y :=
  div_nonneg (m_nonneg x y) (by have := θ₁_one_pos; positivity)

lemma ℓ_eq {x y : ℝ} (h : 0 < s x y) (p q : ℝ) :
    ℓ x y p q = (2 * (T1 x y * p + T2 x y * q) - m x y) / m x y := by
  have := (m_pos h).ne'
  unfold ℓ; field_simp

/-- `ℓ(V) = 1`. -/
lemma ℓ_V {x y : ℝ} (h : 0 < s x y) : ℓ x y (V1 x y) (V2 x y) = 1 := by
  have hm := (m_pos h).ne'
  rw [ℓ_eq h]
  have : T1 x y * V1 x y + T2 x y * V2 x y = m x y := rfl
  rw [this]; field_simp; ring

/-- `ℓ(P) ≤ 24 c - 1` whenever `|P| ≤ c A`. -/
lemma ℓ_le {x y : ℝ} (h : 0 < s x y) {c p q : ℝ} (hc : 0 ≤ c)
    (hpq : p ^ 2 + q ^ 2 ≤ c ^ 2 * A x y ^ 2) : ℓ x y p q ≤ 24 * c - 1 := by
  have hm := m_pos h
  rw [ℓ_eq h, div_le_iff₀ hm]
  have := two_mul_T_le h hc hpq
  nlinarith

lemma H_le_f (x y z p q : ℝ) : H p q ≤ f x y z p q := by
  unfold f
  have := mul_nonneg (B_nonneg x y) (θ_nonneg (ℓ x y p q))
  linarith

/-- `f = H` as soon as `576 |P|² ≤ A²`, and over the origin. -/
lemma f_eq_H {x y : ℝ} (z : ℝ) {p q : ℝ}
    (h : s x y = 0 ∨ 576 * (p ^ 2 + q ^ 2) ≤ A x y ^ 2) : f x y z p q = H p q := by
  unfold f
  rcases s_pos_or_zero x y with hs | hs
  · rcases h with h | h
    · exact absurd h hs.ne'
    · have hl : ℓ x y p q ≤ 24 * (1 / 24) - 1 :=
        ℓ_le hs (by norm_num) (by nlinarith)
      rw [θ_of_nonpos (by linarith)]; ring
  · simp [B, m_of_s_eq_zero hs]

end

end Funktor.Open.P104
