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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: quadratic functionals on `ℝ`, Case I

We consider `F x = c + A x + B x x` on `ℝ`, where `A` is additive and `B` is symmetric and
biadditive. Put `d v = B v v + B 1 1 * v ^ 2 - 2 * v * B 1 v`. If `d v ≠ 0` for some `v`, then for
rational `pₙ` with `|pₙ - n v| < 1 / (n + 1)` and `xₙ = pₙ - n v` we have
`F (xₙ + y) = n² d v + O(n)` for every `y`, hence `|F (xₙ + y)| → ∞`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

/-- An additive map on `ℝ` is `ℚ`-linear: its value on `p - n v` with `p` rational. -/
theorem map_comb (f : ℝ →+ ℝ) (p : ℚ) (n : ℕ) (v : ℝ) :
    f ((p : ℝ) - n * v) = p * f 1 - n * f v := by
  rw [map_sub]
  congr 1
  · have h := map_ratCast_smul f ℝ ℝ p (1 : ℝ)
    simpa using h
  · have h := map_nsmul f n v
    simpa [nsmul_eq_mul] using h

/-- A lower bound `|d| n² - C (n + 1)` tends to infinity. -/
theorem tendsto_of_quadratic_lower_bound {u : ℕ → ℝ} {d C : ℝ} (hd : d ≠ 0) (hC : 0 ≤ C)
    (h : ∀ n : ℕ, |d| * (n : ℝ) ^ 2 - C * ((n : ℝ) + 1) ≤ |u n|) :
    Tendsto (fun n ↦ |u n|) atTop atTop := by
  have hd' : 0 < |d| := abs_pos.mpr hd
  refine tendsto_atTop.mpr fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (⌈(2 * C + |b|) / |d|⌉₊ + 1)] with n hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ n := le_trans (Nat.le_add_left 1 _) hn
    exact_mod_cast this
  have hn2 : (2 * C + |b|) / |d| ≤ n := by
    have h1 : (2 * C + |b|) / |d| ≤ ⌈(2 * C + |b|) / |d|⌉₊ := Nat.le_ceil _
    have h2 : ((⌈(2 * C + |b|) / |d|⌉₊ : ℕ) : ℝ) ≤ n := by
      have : ⌈(2 * C + |b|) / |d|⌉₊ ≤ n := le_trans (Nat.le_add_right _ 1) hn
      exact_mod_cast this
    linarith
  have hn3 : 2 * C + |b| ≤ |d| * n := by
    rw [div_le_iff₀ hd'] at hn2
    linarith
  have hb : b ≤ |b| := le_abs_self b
  have hb0 : 0 ≤ |b| := abs_nonneg b
  nlinarith [h n, mul_le_mul_of_nonneg_right hn3 (by linarith : (0 : ℝ) ≤ n)]

/-- Case I: if `d v ≠ 0` for some `v`, the quadratic functional has a blow-up sequence. -/
theorem case_I (A : ℝ →+ ℝ) (B : ℝ →+ ℝ →+ ℝ) (hB : ∀ x y, B x y = B y x) (c v : ℝ)
    (hd : B v v + B 1 1 * v ^ 2 - 2 * v * B 1 v ≠ 0) :
    HasBlowUpSequence fun x ↦ c + A x + B x x := by
  have key : ∀ n : ℕ, ∃ p : ℚ, |(p : ℝ) - n * v| < 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    obtain ⟨p, h1, h2⟩ := exists_rat_btwn
      (show (n : ℝ) * v - 1 / ((n : ℝ) + 1) < n * v + 1 / ((n : ℝ) + 1) by linarith)
    exact ⟨p, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose p hp using key
  refine ⟨fun n ↦ (p n : ℝ) - n * v, ?_, fun y ↦ ?_⟩
  · apply squeeze_zero_norm (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (hp n).le
  · set d := B v v + B 1 1 * v ^ 2 - 2 * v * B 1 v with hd_def
    set e1 := v * A 1 - A v with he1
    set e2 := v * B 1 y - B v y with he2
    set e3 := v * B 1 1 - B 1 v with he3
    set k0 := c + A y + B y y with hk0
    refine tendsto_of_quadratic_lower_bound (d := d)
      (C := |e1| + 2 * |e2| + 2 * |e3| + |k0| + |A 1| + 2 * |B 1 y| + |B 1 1|) hd (by positivity)
      fun n ↦ ?_
    set δ := (p n : ℝ) - n * v with hδ
    have hδ1 : |δ| ≤ 1 := by
      have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
      exact (hp n).le.trans h1
    have hpn : (p n : ℝ) = n * v + δ := by rw [hδ]; ring
    -- the values of `A` and `B` on `δ`
    have hA : A δ = n * e1 + δ * A 1 := by
      rw [hδ, map_comb A, he1, hpn]; ring
    have hBy : B δ y = n * e2 + δ * B 1 y := by
      have h := map_comb (B.flip y) (p n) n v
      simp only [AddMonoidHom.flip_apply] at h
      rw [hδ, h, he2, hpn]; ring
    have hB1 : B 1 δ = (p n : ℝ) * B 1 1 - n * B 1 v := by
      rw [hδ, map_comb (B 1)]
    have hBv : B v δ = (p n : ℝ) * B 1 v - n * B v v := by
      rw [hδ, map_comb (B v), hB v 1]
    have hBδ : B δ δ = (n : ℝ) ^ 2 * d + 2 * n * (δ * e3) + δ ^ 2 * B 1 1 := by
      have h := map_comb (B.flip δ) (p n) n v
      simp only [AddMonoidHom.flip_apply] at h
      rw [← hδ] at h
      rw [h, hB1, hBv, hd_def, he3, hpn]; ring
    have hF : c + A (δ + y) + B (δ + y) (δ + y) =
        (n : ℝ) ^ 2 * d + (n * e1 + 2 * (n * e2) + 2 * (n * (δ * e3)) + k0 + δ * A 1 +
          2 * (δ * B 1 y) + δ ^ 2 * B 1 1) := by
      have e : B (δ + y) (δ + y) = B δ δ + B δ y + B y δ + B y y := by
        simp only [map_add, AddMonoidHom.add_apply]
        ring
      rw [e, map_add, hB y δ, hA, hBy, hBδ, hk0]
      ring
    change _ ≤ |c + A (δ + y) + B (δ + y) (δ + y)|
    rw [hF]
    -- bounds for the lower-order terms
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have b1 := abs_le.mp (le_refl |e1|)
    have b2 := abs_le.mp (le_refl |e2|)
    have b3 : |δ * e3| ≤ |e3| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1
    have b3' := abs_le.mp b3
    have b4 : |δ * A 1| ≤ |A 1| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1
    have b4' := abs_le.mp b4
    have b5 : |δ * B 1 y| ≤ |B 1 y| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hδ1
    have b5' := abs_le.mp b5
    have b6 : |δ ^ 2 * B 1 1| ≤ |B 1 1| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hδ1)
    have b6' := abs_le.mp b6
    have b0 := abs_le.mp (le_refl |k0|)
    have hR : |n * e1 + 2 * (n * e2) + 2 * (n * (δ * e3)) + k0 + δ * A 1 +
          2 * (δ * B 1 y) + δ ^ 2 * B 1 1| ≤
        (|e1| + 2 * |e2| + 2 * |e3| + |k0| + |A 1| + 2 * |B 1 y| + |B 1 1|) * ((n : ℝ) + 1) := by
      have m1 := mul_le_mul_of_nonneg_left b1.2 hn0
      have m1' := mul_le_mul_of_nonneg_left b1.1 hn0
      have m2 := mul_le_mul_of_nonneg_left b2.2 hn0
      have m2' := mul_le_mul_of_nonneg_left b2.1 hn0
      have m3 := mul_le_mul_of_nonneg_left b3'.2 hn0
      have m3' := mul_le_mul_of_nonneg_left b3'.1 hn0
      have a2 := abs_nonneg e2
      have a3 := abs_nonneg e3
      have a4 := abs_nonneg (A 1)
      have a5 := abs_nonneg (B 1 y)
      have a6 := abs_nonneg (B 1 1)
      have a0 := abs_nonneg k0
      have a1 := abs_nonneg e1
      have q0 := mul_nonneg a0 hn0
      have q4 := mul_nonneg a4 hn0
      have q5 := mul_nonneg a5 hn0
      have q6 := mul_nonneg a6 hn0
      rw [abs_le]
      constructor <;> linarith
    have hmain := abs_sub_abs_le_abs_sub ((n : ℝ) ^ 2 * d)
      (-(n * e1 + 2 * (n * e2) + 2 * (n * (δ * e3)) + k0 + δ * A 1 +
          2 * (δ * B 1 y) + δ ^ 2 * B 1 1))
    rw [sub_neg_eq_add, abs_neg, abs_mul, abs_pow, abs_of_nonneg hn0] at hmain
    linarith

end Funktor.Open.P56

#print axioms Funktor.Open.P56.case_I
