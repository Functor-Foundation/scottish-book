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
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Group.Constructions

/-!
# The base configuration for Problem 41, finite-dimensional variant

Points `V⁰ k = (cos θ k, sin θ k)` on the unit circle with angles `θ k = 2 ^ k / 2 ^ m`
(`k < m`). The determinants `det (V⁰ k, V⁰ l) = sin (θ l - θ k)` are nonzero off the diagonal and
have pairwise distinct absolute values on distinct unordered pairs, because the differences
`2 ^ l - 2 ^ k` (`k < l`) are pairwise distinct.
-/

namespace ScottishBook41.Fin

open Real

/-- Distinct differences of powers of two. -/
theorem two_pow_add_eq {k l p q : ℕ} (hkl : k < l) (hpq : p < q)
    (h : 2 ^ l + 2 ^ p = 2 ^ q + 2 ^ k) : k = p ∧ l = q := by
  have key : ∀ {k l p q : ℕ}, k < l → p < q → k < p → 2 ^ l + 2 ^ p ≠ 2 ^ q + 2 ^ k := by
    intro k l p q hkl hpq hkp h
    obtain ⟨a, rfl⟩ : ∃ a, l = k + (a + 1) := ⟨l - k - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b, p = k + (b + 1) := ⟨p - k - 1, by omega⟩
    obtain ⟨c, rfl⟩ : ∃ c, q = k + (c + 1) := ⟨q - k - 1, by omega⟩
    simp only [pow_add, pow_succ] at h
    have h2 : 2 ^ k * (2 * 2 ^ a + 2 * 2 ^ b) = 2 ^ k * (2 * 2 ^ c + 1) := by linarith
    have h3 := Nat.eq_of_mul_eq_mul_left (by positivity) h2
    omega
  rcases lt_trichotomy k p with hkp | rfl | hpk
  · exact absurd h (key hkl hpq hkp)
  · exact ⟨rfl, Nat.pow_right_injective le_rfl (Nat.add_right_cancel h)⟩
  · exact absurd h.symm (key hpq hkl hpk)

variable (m : ℕ)

/-- The base angles. -/
noncomputable def θ (k : Fin m) : ℝ := 2 ^ (k : ℕ) / 2 ^ m

/-- The base points on the unit circle. -/
noncomputable def V₀ (k : Fin m) : Fin 2 → ℝ := ![cos (θ m k), sin (θ m k)]

/-- The determinant of two vectors of the plane. -/
def det2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 1 - x 1 * y 0

variable {m}

theorem det2_V₀ (k l : Fin m) : det2 (V₀ m k) (V₀ m l) = sin (θ m l - θ m k) := by
  simp only [det2, V₀, Matrix.cons_val_zero, Matrix.cons_val_one, sin_sub]
  ring

theorem θ_pos (k : Fin m) : 0 < θ m k := by unfold θ; positivity

theorem θ_le (k : Fin m) : θ m k ≤ 1 / 2 := by
  unfold θ
  rw [div_le_iff₀ (by positivity)]
  have : (2 : ℝ) ^ (k : ℕ) * 2 ≤ 2 ^ m := by
    rw [← pow_succ]; exact pow_le_pow_right₀ (by norm_num) k.2
  linarith

theorem abs_sub_θ_le (k l : Fin m) : |θ m l - θ m k| ≤ 1 / 2 := by
  rw [abs_le]; constructor <;> linarith [θ_pos k, θ_pos l, θ_le k, θ_le l]

theorem abs_det2_V₀ (k l : Fin m) : |det2 (V₀ m k) (V₀ m l)| = sin |θ m l - θ m k| := by
  rw [det2_V₀]
  have hpi : 1 / 2 < π := by linarith [two_le_pi]
  rcases le_total 0 (θ m l - θ m k) with h | h
  · rw [abs_of_nonneg h, abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi h (by
      linarith [abs_sub_θ_le k l, le_abs_self (θ m l - θ m k)]))]
  · have hs := sin_nonneg_of_nonneg_of_le_pi (x := -(θ m l - θ m k)) (by linarith)
      (by linarith [abs_sub_θ_le k l, neg_abs_le (θ m l - θ m k)])
    rw [sin_neg] at hs
    rw [abs_of_nonpos h, sin_neg, abs_of_nonpos (by linarith)]

theorem θ_sub_ne {k l : Fin m} (hkl : k ≠ l) : θ m l - θ m k ≠ 0 := by
  intro h
  apply hkl
  have : (2 : ℝ) ^ (l : ℕ) = 2 ^ (k : ℕ) := by
    unfold θ at h
    rw [← sub_div, div_eq_zero_iff] at h
    rcases h with h | h
    · linarith
    · exact absurd h (by positivity)
  exact Fin.ext (Nat.pow_right_injective le_rfl (by exact_mod_cast this.symm))

theorem abs_det2_V₀_pos {k l : Fin m} (hkl : k ≠ l) : 0 < |det2 (V₀ m k) (V₀ m l)| := by
  rw [abs_pos, det2_V₀]
  intro h
  have h1 : -π < θ m l - θ m k := by
    linarith [abs_sub_θ_le k l, neg_abs_le (θ m l - θ m k), two_le_pi]
  have h2 : θ m l - θ m k < π := by
    linarith [abs_sub_θ_le k l, le_abs_self (θ m l - θ m k), two_le_pi]
  exact θ_sub_ne hkl ((sin_eq_zero_iff_of_lt_of_lt h1 h2).1 h)

theorem abs_θ_sub (k l : Fin m) :
    |θ m l - θ m k| = |(2 : ℝ) ^ (l : ℕ) - 2 ^ (k : ℕ)| / 2 ^ m := by
  unfold θ
  rw [← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ m)]

theorem two_pow_sub_inj {a b c d : Fin m} (hab : a < b) (hcd : c < d)
    (h : |(2 : ℝ) ^ (b : ℕ) - 2 ^ (a : ℕ)| = |(2 : ℝ) ^ (d : ℕ) - 2 ^ (c : ℕ)|) :
    a = c ∧ b = d := by
  have pos : ∀ {x y : Fin m}, x < y → (0 : ℝ) < 2 ^ (y : ℕ) - 2 ^ (x : ℕ) := fun hxy =>
    sub_pos.2 (pow_lt_pow_right₀ (by norm_num) hxy)
  rw [abs_of_pos (pos hab), abs_of_pos (pos hcd)] at h
  have h' : (2 : ℝ) ^ (b : ℕ) + 2 ^ (c : ℕ) = 2 ^ (d : ℕ) + 2 ^ (a : ℕ) := by linarith
  have h'' : 2 ^ (b : ℕ) + 2 ^ (c : ℕ) = 2 ^ (d : ℕ) + 2 ^ (a : ℕ) := by exact_mod_cast h'
  obtain ⟨h1, h2⟩ := two_pow_add_eq hab hcd h''
  exact ⟨Fin.ext h1, Fin.ext h2⟩

/-- The absolute values of the base determinants are distinct on distinct unordered pairs. -/
theorem abs_det2_V₀_inj {k l p q : Fin m} (hkl : k ≠ l) (hpq : p ≠ q)
    (h : |det2 (V₀ m k) (V₀ m l)| = |det2 (V₀ m p) (V₀ m q)|) :
    (k = p ∧ l = q) ∨ (k = q ∧ l = p) := by
  rw [abs_det2_V₀, abs_det2_V₀] at h
  have hmem : ∀ x y : Fin m, |θ m y - θ m x| ∈ Set.Icc (-(π / 2)) (π / 2) := fun x y =>
    ⟨by linarith [abs_nonneg (θ m y - θ m x), pi_pos],
      by linarith [abs_sub_θ_le x y, one_le_pi_div_two]⟩
  have h1 := injOn_sin (hmem k l) (hmem p q) h
  rw [abs_θ_sub, abs_θ_sub, div_left_inj' (by positivity)] at h1
  rcases lt_or_gt_of_ne hkl with hkl' | hkl' <;> rcases lt_or_gt_of_ne hpq with hpq' | hpq'
  · exact Or.inl (two_pow_sub_inj hkl' hpq' h1)
  · rw [abs_sub_comm (2 ^ (q : ℕ) : ℝ)] at h1
    obtain ⟨e1, e2⟩ := two_pow_sub_inj hkl' hpq' h1
    exact Or.inr ⟨e1, e2⟩
  · rw [abs_sub_comm (2 ^ (l : ℕ) : ℝ)] at h1
    obtain ⟨e1, e2⟩ := two_pow_sub_inj hkl' hpq' h1
    exact Or.inr ⟨e2, e1⟩
  · rw [abs_sub_comm (2 ^ (l : ℕ) : ℝ), abs_sub_comm (2 ^ (q : ℕ) : ℝ)] at h1
    obtain ⟨e1, e2⟩ := two_pow_sub_inj hkl' hpq' h1
    exact Or.inl ⟨e2, e1⟩

/-- A linear map of the plane multiplies `det2` by its determinant `det2 (T e₀) (T e₁)`. -/
theorem det2_map (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) (x y : Fin 2 → ℝ) :
    det2 (T x) (T y) = det2 (T ![1, 0]) (T ![0, 1]) * det2 x y := by
  have hx : x = x 0 • ![1, 0] + x 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hy : y = y 0 • ![1, 0] + y 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hx, hy]
  simp only [map_add, map_smul, det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem abs_coord_le_norm (x : Fin 2 → ℝ) (i : Fin 2) : |x i| ≤ ‖x‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm x i

/-- `det2` is Lipschitz on bounded sets (sup norm). -/
theorem abs_det2_sub_le (x y x' y' : Fin 2 → ℝ) :
    |det2 x y - det2 x' y'| ≤ 2 * (‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖) := by
  have e : det2 x y - det2 x' y' =
      ((x 0 - x' 0) * y 1 - (x 1 - x' 1) * y 0) + (x' 0 * (y 1 - y' 1) - x' 1 * (y 0 - y' 0)) := by
    simp only [det2]; ring
  rw [e]
  have a0 := abs_coord_le_norm (x - x') 0
  have a1 := abs_coord_le_norm (x - x') 1
  have b0 := abs_coord_le_norm y 0
  have b1 := abs_coord_le_norm y 1
  have c0 := abs_coord_le_norm x' 0
  have c1 := abs_coord_le_norm x' 1
  have d0 := abs_coord_le_norm (y - y') 0
  have d1 := abs_coord_le_norm (y - y') 1
  simp only [Pi.sub_apply] at a0 a1 d0 d1
  calc |((x 0 - x' 0) * y 1 - (x 1 - x' 1) * y 0) + (x' 0 * (y 1 - y' 1) - x' 1 * (y 0 - y' 0))|
      ≤ |x 0 - x' 0| * |y 1| + |x 1 - x' 1| * |y 0| + (|x' 0| * |y 1 - y' 1| +
          |x' 1| * |y 0 - y' 0|) := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans ?_) ((abs_sub _ _).trans ?_))
        · rw [abs_mul, abs_mul]
        · rw [abs_mul, abs_mul]
    _ ≤ ‖x - x'‖ * ‖y‖ + ‖x - x'‖ * ‖y‖ + (‖x'‖ * ‖y - y'‖ + ‖x'‖ * ‖y - y'‖) := by
        gcongr
    _ = 2 * (‖x - x'‖ * ‖y‖ + ‖x'‖ * ‖y - y'‖) := by ring

end ScottishBook41.Fin
