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
# Scottish Book Problem 104 (Schauder), literal reading: partial derivatives

Partial derivatives (as derivatives of one-variable sections) of the objects of
`Funktor/Open/P104/Defs.lean`, away from the origin:

* `hasDerivAt_u₀_x`, `hasDerivAt_u₀_y`: the gradient of the singular function `u₀ = y r^(-1/4)`
  is `V`;
* `hasDerivAt_S1_x`, `hasDerivAt_S2_y`: `∂ₓ σ₁ = D1` and `∂_y σ₂ = -D1`, so `σ` is divergence-free;
* `D1_abs_le`: `|D1| ≤ 4 A⁵ + 23 A⁷` (integrable on the disc, since `A⁷ = r^(-7/4)`);
* `u₀_sq_le_one`, `u₀_of_s_eq_one`: `|u₀| ≤ 1` on the unit disc and `u₀ = y` on the unit circle.
-/

namespace Funktor.Open.P104

open Real Set

/-- The singular function `u₀(x, y) = y r^(-1/4)`. -/
noncomputable def u₀ (x y : ℝ) : ℝ := y * A x y

/-- `D1 = ∂ₓ σ₁ = -∂_y σ₂`. -/
noncomputable def D1 (x y : ℝ) : ℝ :=
  y * (A x y ^ 9 + 6 * A x y ^ 11) - x ^ 2 * y / 4 * (9 * A x y ^ 17 + 66 * A x y ^ 19)

lemma rpow_sub_one_eq {x y : ℝ} (h : 0 < s x y) : s x y ^ (-(1 / 8) - 1 : ℝ) = A x y ^ 9 := by
  unfold A
  rw [← Real.rpow_natCast, ← Real.rpow_mul h.le]
  norm_num

lemma hasDerivAt_A_x {x y : ℝ} (h : 0 < s x y) :
    HasDerivAt (fun t ↦ A t y) (-(x / 4) * A x y ^ 9) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).add_const (y ^ 2)
  have h2 := h1.rpow_const (p := -(1 / 8)) (Or.inl h.ne')
  have e : x ^ 2 + y ^ 2 = s x y := rfl
  rw [e, rpow_sub_one_eq h] at h2
  exact h2.congr_deriv (by ring)

lemma hasDerivAt_A_y {x y : ℝ} (h : 0 < s x y) :
    HasDerivAt (fun t ↦ A x t) (-(y / 4) * A x y ^ 9) y := by
  have h1 : HasDerivAt (fun t : ℝ ↦ x ^ 2 + t ^ 2) (2 * y) y := by
    simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
  have h2 := h1.rpow_const (p := -(1 / 8)) (Or.inl h.ne')
  have e : x ^ 2 + y ^ 2 = s x y := rfl
  rw [e, rpow_sub_one_eq h] at h2
  exact h2.congr_deriv (by ring)

/-- `∂ₓ u₀ = V₁`. -/
lemma hasDerivAt_u₀_x {x y : ℝ} (h : 0 < s x y) : HasDerivAt (fun t ↦ u₀ t y) (V1 x y) x := by
  have h1 := (hasDerivAt_A_x h).const_mul y
  refine h1.congr_deriv ?_
  unfold V1 v1 ξ η; ring

/-- `∂_y u₀ = V₂`. -/
lemma hasDerivAt_u₀_y {x y : ℝ} (h : 0 < s x y) : HasDerivAt (fun t ↦ u₀ x t) (V2 x y) y := by
  have h1 := (hasDerivAt_id' y).mul (hasDerivAt_A_y h)
  refine h1.congr_deriv ?_
  have h8 := A_pow_eight h
  unfold s at h8
  unfold V2 v2 ξ η
  linear_combination (-A x y) * h8

lemma S1_flat (x y : ℝ) : S1 x y = x * y * (A x y ^ 9 + 6 * A x y ^ 11) := by
  unfold S1 g1 ξ η; ring

lemma S2_flat (x y : ℝ) : S2 x y =
    A x y ^ 9 * (3 * x ^ 2 + 4 * y ^ 2) + A x y ^ 11 * (2 * x ^ 2 + 8 * y ^ 2) := by
  unfold S2 g2 ξ η; ring

/-- `∂ₓ σ₁ = D1`. -/
lemma hasDerivAt_S1_x {x y : ℝ} (h : 0 < s x y) : HasDerivAt (fun t ↦ S1 t y) (D1 x y) x := by
  have e : (fun t ↦ S1 t y) = fun t ↦ t * y * (A t y ^ 9 + 6 * A t y ^ 11) :=
    funext fun t ↦ S1_flat t y
  rw [e]
  have hA := hasDerivAt_A_x h
  have h1 := ((hasDerivAt_id' x).mul_const y).mul ((hA.pow 9).add ((hA.pow 11).const_mul 6))
  refine h1.congr_deriv ?_
  simp only [Pi.add_apply, Pi.pow_apply]
  unfold D1; ring

/-- `∂_y σ₂ = -D1`: together with `hasDerivAt_S1_x`, the field `σ` is divergence-free. -/
lemma hasDerivAt_S2_y {x y : ℝ} (h : 0 < s x y) : HasDerivAt (fun t ↦ S2 x t) (-D1 x y) y := by
  have e : (fun t ↦ S2 x t) = fun t ↦
      A x t ^ 9 * (3 * x ^ 2 + 4 * t ^ 2) + A x t ^ 11 * (2 * x ^ 2 + 8 * t ^ 2) :=
    funext fun t ↦ S2_flat x t
  rw [e]
  have hA := hasDerivAt_A_y h
  have h3 : HasDerivAt (fun t : ℝ ↦ 3 * x ^ 2 + 4 * t ^ 2) (4 * (2 * y)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_mul 4).const_add (3 * x ^ 2)
  have h4 : HasDerivAt (fun t : ℝ ↦ 2 * x ^ 2 + 8 * t ^ 2) (8 * (2 * y)) y := by
    simpa using ((hasDerivAt_pow 2 y).const_mul 8).const_add (2 * x ^ 2)
  have h1 := ((hA.pow 9).mul h3).add ((hA.pow 11).mul h4)
  refine h1.congr_deriv ?_
  simp only [Pi.pow_apply]
  have h8 := A_pow_eight h
  unfold s at h8
  unfold D1
  linear_combination (-(9 * y * A x y ^ 9 + 22 * y * A x y ^ 11)) * h8

lemma D1_eq (x y : ℝ) : D1 x y = A x y ^ 5 * η x y *
    (1 + 6 * A x y ^ 2 - ξ x y ^ 2 / 4 * (9 + 66 * A x y ^ 2)) := by
  unfold D1 ξ η; ring

lemma D1_abs_le (x y : ℝ) : |D1 x y| ≤ 4 * A x y ^ 5 + 23 * A x y ^ 7 := by
  rcases s_pos_or_zero x y with h | h
  · have hξη := ξ_sq_add_η_sq h
    have hA := A_nonneg x y
    have hη : |η x y| ≤ 1 := by
      rw [abs_le_one_iff_mul_self_le_one]; nlinarith [sq_nonneg (ξ x y)]
    have hξ : ξ x y ^ 2 ≤ 1 := by nlinarith [sq_nonneg (η x y)]
    have hE : |1 + 6 * A x y ^ 2 - ξ x y ^ 2 / 4 * (9 + 66 * A x y ^ 2)| ≤
        4 + 23 * A x y ^ 2 := by
      rw [abs_le]
      constructor
      · nlinarith [sq_nonneg (ξ x y), sq_nonneg (A x y),
          mul_nonneg (sub_nonneg.2 hξ) (sq_nonneg (A x y))]
      · nlinarith [sq_nonneg (ξ x y), sq_nonneg (A x y),
          mul_nonneg (sq_nonneg (ξ x y)) (sq_nonneg (A x y))]
    rw [D1_eq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hA 5)]
    calc A x y ^ 5 * |η x y| * |1 + 6 * A x y ^ 2 - ξ x y ^ 2 / 4 * (9 + 66 * A x y ^ 2)|
        ≤ A x y ^ 5 * 1 * (4 + 23 * A x y ^ 2) := by gcongr
      _ = 4 * A x y ^ 5 + 23 * A x y ^ 7 := by ring
  · simp [D1, A_of_s_eq_zero h]

/-- `A ≥ 1` on the punctured closed unit disc. -/
lemma one_le_A {x y : ℝ} (h : 0 < s x y) (h1 : s x y ≤ 1) : 1 ≤ A x y := by
  have := le_A_sq (R := 1) h (by simpa using h1)
  nlinarith [A_nonneg x y]

lemma A_of_s_eq_one {x y : ℝ} (h : s x y = 1) : A x y = 1 := by
  unfold A; rw [h, Real.one_rpow]

/-- `u₀ = y` on the unit circle. -/
lemma u₀_of_s_eq_one {x y : ℝ} (h : s x y = 1) : u₀ x y = y := by
  unfold u₀; rw [A_of_s_eq_one h, mul_one]

/-- `|u₀| ≤ 1` on the closed unit disc. -/
lemma u₀_sq_le_one {x y : ℝ} (h1 : s x y ≤ 1) : u₀ x y ^ 2 ≤ 1 := by
  rcases s_pos_or_zero x y with h | h
  · have hA := one_le_A h h1
    have h8 := A_pow_eight h
    have hA2 : A x y ^ 2 ≤ A x y ^ 8 := pow_le_pow_right₀ hA (by norm_num)
    have hy : y ^ 2 ≤ s x y := by unfold s; nlinarith [sq_nonneg x]
    unfold u₀
    calc (y * A x y) ^ 2 = y ^ 2 * A x y ^ 2 := by ring
      _ ≤ s x y * A x y ^ 8 := by gcongr
      _ = 1 := by rw [mul_comm]; exact h8
  · simp [u₀, A_of_s_eq_zero h]

end Funktor.Open.P104
