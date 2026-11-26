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
import FormalConjectures.ScottishBook.«130»
import Funktor.P130.Moments
import Funktor.P130.NonSidon

/-!
# Scottish Book Problem 130: proof (a lacunary bounded orthonormal system without the Sidon property)

The system `f_{pair(j,k)}(x) = 2 cos (2π N_{2j} x) cos (2π N_{2k+1} x)` with very fast growing `N`
(`N` in `Funktor.P130.CosProd`, the system in `Funktor.P130.System`) is continuous, bounded by `2`
and orthonormal on `[0, 1]`. Its even moments satisfy `∫₀¹ (∑ c_n f_n)^{2s} ≤ K_s (∑ c_n²)^s`
(`Funktor.P130.Moments`: for first indices `j ≥ s/2` dissociation transfers the moments to a
decoupled function on `[0, 1]²`, bounded by Riesz products in each variable; the finitely many
small `j` are handled by the second family alone), which by homogeneity gives `Λ(p)` for every
`p > 2`. With the coefficients of a Sylvester–Hadamard matrix of size `M = 2^q` the sum is at most
`2 M^{3/2}` while `∑ |c_n| = M²` (`Funktor.P130.NonSidon`), so there is no Sidon constant. Written
independently, not Rudin's original example, which we did not read. We give no source for the
idea (an order-two chaos with Hadamard coefficients, i.e. the product of two dissociated families)
and did not search the literature for this exact system.
-/

namespace Funktor.ScottishBook130

open Real MeasureTheory Set Finset Funktor.P130

theorem isBoundedONS : _root_.ScottishBook130.IsBoundedONS f 2 :=
  ⟨fun n ↦ (continuous_f n).continuousOn, fun n t _ ↦ abs_f_le n t, integral_f_mul_f⟩

/-- `Λ(p)` from the `2s`-th moment, `2s ≥ p` (we take `s = ⌈p⌉₊`), by homogeneity. -/
theorem isLacunary : _root_.ScottishBook130.IsLacunary f := by
  intro p hp
  set s := ⌈p⌉₊
  have hps : p ≤ 2 * s := by
    have := Nat.le_ceil p
    linarith
  have hs : 0 < s := Nat.ceil_pos.2 (by linarith)
  have hp0 : 0 < p := by linarith
  have hK : 0 ≤ K s := by
    unfold K; have := C1_nonneg s; positivity
  refine ⟨(1 + K s) ^ (1 / p), fun n c ↦ ?_⟩
  set F : ℝ → ℝ := fun t ↦ ∑ k ∈ range n, c k * f k t
  have hFc : Continuous F := continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_f k)
  set σ2 := ∑ k ∈ range n, c k ^ 2
  have hσ0 : 0 ≤ σ2 := sum_nonneg fun _ _ ↦ sq_nonneg _
  have hcont : Continuous fun t ↦ |F t| ^ p :=
    hFc.abs.rpow_const fun _ ↦ Or.inr hp0.le
  rcases hσ0.eq_or_lt with h0 | hpos
  · have hc : ∀ k ∈ range n, c k = 0 := fun k hk ↦
      pow_eq_zero_iff two_ne_zero |>.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h0.symm k hk
    have hF : ∀ t, F t = 0 := fun t ↦ sum_eq_zero fun k hk ↦ by rw [hc k hk, zero_mul]
    simp only [F] at hF
    simp_rw [hF, abs_zero, Real.zero_rpow hp0.ne', intervalIntegral.integral_zero,
      Real.zero_rpow (one_div_pos.2 hp0).ne']
    positivity
  set σ := σ2 ^ (1 / 2 : ℝ)
  have hσ : 0 < σ := Real.rpow_pos_of_pos hpos _
  have hσs : σ2 ^ s = σ ^ ((2 * s : ℕ) : ℝ) := by
    rw [Real.rpow_natCast, pow_mul, ← Real.rpow_natCast σ 2, ← Real.rpow_mul hσ0]
    norm_num
  have hmom := integral_pow_sum_f_le hs (range n) c
  have hpt : ∀ t, |F t| ^ p ≤ σ ^ p + σ ^ (p - 2 * s) * F t ^ (2 * s) := by
    intro t
    have hσp : 0 ≤ σ ^ (p - 2 * s) := (Real.rpow_pos_of_pos hσ _).le
    rcases le_or_gt |F t| σ with hle | hlt
    · have := Real.rpow_le_rpow (abs_nonneg _) hle hp0.le
      have : 0 ≤ σ ^ (p - 2 * s) * F t ^ (2 * s) :=
        mul_nonneg hσp (by rw [← (even_two_mul s).pow_abs]; positivity)
      linarith
    · have hF0 : 0 < |F t| := hσ.trans hlt
      have e : |F t| ^ p = |F t| ^ ((2 * s : ℕ) : ℝ) * |F t| ^ (p - 2 * s) := by
        rw [← Real.rpow_add hF0]; congr 1; push_cast; ring
      have h1 : |F t| ^ (p - 2 * s) ≤ σ ^ (p - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos hσ hlt.le (by linarith)
      have h2 : |F t| ^ ((2 * s : ℕ) : ℝ) = F t ^ (2 * s) := by
        rw [Real.rpow_natCast, (even_two_mul s).pow_abs]
      rw [e, h2]
      have : 0 ≤ F t ^ (2 * s) := by rw [← (even_two_mul s).pow_abs]; positivity
      nlinarith [Real.rpow_nonneg hσ.le p]
  have hint : ∫ t in (0 : ℝ)..1, |F t| ^ p ≤ (1 + K s) * σ ^ p := by
    calc _ ≤ ∫ t in (0 : ℝ)..1, σ ^ p + σ ^ (p - 2 * s) * F t ^ (2 * s) :=
          intervalIntegral.integral_mono_on (by norm_num) (hcont.intervalIntegrable _ _)
            (Continuous.intervalIntegrable (continuous_const.add
              (continuous_const.mul (hFc.pow _))) _ _) fun t _ ↦ hpt t
      _ = σ ^ p + σ ^ (p - 2 * s) * ∫ t in (0 : ℝ)..1, F t ^ (2 * s) := by
          rw [intervalIntegral.integral_add (by simp)
            (by exact (continuous_const.mul (hFc.pow _)).intervalIntegrable _ _),
            intervalIntegral.integral_const_mul]
          simp
      _ ≤ σ ^ p + σ ^ (p - 2 * s) * (K s * σ2 ^ s) := by
          gcongr
      _ = (1 + K s) * σ ^ p := by
          rw [hσs, mul_left_comm, ← Real.rpow_add hσ]
          have : p - 2 * s + ((2 * s : ℕ) : ℝ) = p := by push_cast; ring
          rw [this]; ring
  have hI0 : 0 ≤ ∫ t in (0 : ℝ)..1, |F t| ^ p :=
    intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  calc (∫ t in (0 : ℝ)..1, |F t| ^ p) ^ (1 / p) ≤ ((1 + K s) * σ ^ p) ^ (1 / p) :=
        Real.rpow_le_rpow hI0 hint (by positivity)
    _ = (1 + K s) ^ (1 / p) * σ := by
        rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hσ.le _), one_div,
          Real.rpow_rpow_inv hσ.le hp0.ne']

theorem scottish_book_130 : type_of% _root_.ScottishBook130.scottish_book_130 := by
  intro h
  obtain ⟨γ, hγ, hS⟩ := h f 2 isBoundedONS isLacunary
  obtain ⟨n, c, hc⟩ := not_sidon hγ
  obtain ⟨t, -, ht⟩ := hS n c
  exact absurd ht (not_le.2 (hc t))

end Funktor.ScottishBook130
