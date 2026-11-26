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
import Funktor.Open.P56.Generator

/-!
# Scottish Book Problem 56: blow-up sequences from a generator

With the notation of `Funktor.Open.P56.Generator`: if `dGen b r v ≠ 0` or `piGen G b r v` is not
identically zero, then `F` has a blow-up sequence. The sequence is
`xₖ = pₖ • v - k² • (r • v) + (1 / (k + 1)) • θ` with rational `pₖ ≈ k² r`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem sq_ge_self_nat (k : ℕ) : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · simp [h]
  · have : (1 : ℝ) ≤ k := by exact_mod_cast h
    nlinarith

theorem strong_of_generator (b : E → E → ℝ) (hsymm : ∀ u v, b u v = b v u)
    (hadd : ∀ u u' v, b (u + u') v = b u v + b u' v) (F : E → ℝ) (c : ℝ) (G : E →+ ℝ)
    (hF : ∀ x, F x = c + G x + b x x / 2) (r : ℝ) (v : E)
    (h : dGen b r v ≠ 0 ∨ ∃ y₀, piGen G b r v y₀ ≠ 0) : HasBlowUpSequence F := by
  obtain ⟨θ, hθ⟩ : ∃ θ : E, ellGen b r v θ ≠ 0 ∨ ∀ z, ellGen b r v z = 0 := by
    by_cases hℓ : ∃ θ, ellGen b r v θ ≠ 0
    · obtain ⟨θ, h'⟩ := hℓ
      exact ⟨θ, Or.inl h'⟩
    · push Not at hℓ
      exact ⟨0, Or.inr hℓ⟩
  have key : ∀ k : ℕ, ∃ p : ℚ,
      |(p : ℝ) - ((k ^ 2 : ℕ) : ℝ) * r| ≤ 1 / ((((k ^ 2 : ℕ)) : ℝ) + 1) := by
    intro k
    obtain ⟨q, hq⟩ := exists_rat_near (((k ^ 2 : ℕ) : ℝ) * r)
      (show (0 : ℝ) < 1 / ((((k ^ 2 : ℕ)) : ℝ) + 1) by positivity)
    exact ⟨q, by rw [abs_sub_comm]; exact hq.le⟩
  choose p hp using key
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℚ, ∀ k, s k = 1 / ((k : ℚ) + 1) := ⟨_, fun _ ↦ rfl⟩
  have hsR : ∀ k, (s k : ℝ) = 1 / ((k : ℝ) + 1) := fun k ↦ by rw [hs]; push_cast; ring
  have hs0 : ∀ k, 0 < (s k : ℝ) := fun k ↦ by rw [hsR]; positivity
  have hs1 : ∀ k, |(s k : ℝ)| ≤ 1 := by
    intro k
    rw [abs_of_pos (hs0 k), hsR, div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨fun k ↦ (p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ, ?_, fun y ↦ ?_⟩
  · -- the sequence tends to zero
    have hbound : ∀ k : ℕ, ‖(p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ‖ ≤
        (‖v‖ + ‖θ‖) * (1 / ((k : ℝ) + 1)) := by
      intro k
      have e : (p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ =
          ((p k : ℝ) - ((k ^ 2 : ℕ) : ℝ) * r) • v + (s k : ℝ) • θ := by module
      rw [e]
      have h1 : ‖((p k : ℝ) - ((k ^ 2 : ℕ) : ℝ) * r) • v‖ ≤ 1 / ((k : ℝ) + 1) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have h2 : (1 : ℝ) / ((((k ^ 2 : ℕ)) : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
          apply one_div_le_one_div_of_le (by positivity)
          push_cast
          linarith [sq_ge_self_nat k]
        exact mul_le_mul_of_nonneg_right ((hp k).trans h2) (norm_nonneg _)
      have h3 : ‖(s k : ℝ) • θ‖ = 1 / ((k : ℝ) + 1) * ‖θ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hs0 k), hsR]
      have := norm_add_le (((p k : ℝ) - ((k ^ 2 : ℕ) : ℝ) * r) • v) ((s k : ℝ) • θ)
      rw [h3] at this
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ (‖v‖ + ‖θ‖) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖v‖ + ‖θ‖)
      simpa using this
    exact squeeze_zero_norm hbound hlim
  · -- blow-up at every `y`
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = |r * b v v - b v (r • v)| + |F y| + |G v| + |G θ| + |b v y| +
        |b θ y| + (|b v v| + 2 * |b v θ| + |b θ θ|) / 2 := ⟨_, rfl⟩
    have hkb : ∀ k : ℕ, |F ((p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ + y) -
        ((((k ^ 2 : ℕ)) : ℝ) ^ 2 / 2 * dGen b r v +
          ((k ^ 2 : ℕ) : ℝ) * (piGen G b r v y + s k * ellGen b r v θ))| ≤ C := by
      intro k
      rw [hC]
      exact key_bound b hsymm hadd F c G hF r v θ y (k ^ 2) (p k) (s k) (hp k) (hs1 k)
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = dGen b r v := ⟨_, rfl⟩
    obtain ⟨π, hπ⟩ : ∃ π : ℝ, π = piGen G b r v y := ⟨_, rfl⟩
    obtain ⟨l, hl⟩ : ∃ l : ℝ, l = ellGen b r v θ := ⟨_, rfl⟩
    rw [← hd, ← hπ, ← hl] at hkb
    -- lower bound by the main term
    have hmain : ∀ k : ℕ, |((k : ℝ) ^ 2) ^ 2 / 2 * d + (k : ℝ) ^ 2 * (π + s k * l)| - C ≤
        |F ((p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ + y)| := by
      intro k
      have h1 := hkb k
      push_cast at h1
      have h2 := abs_sub_abs_le_abs_sub (((k : ℝ) ^ 2) ^ 2 / 2 * d + (k : ℝ) ^ 2 * (π + s k * l))
        (F ((p k : ℝ) • v - ((k ^ 2 : ℕ) : ℝ) • (r • v) + (s k : ℝ) • θ + y))
      rw [abs_sub_comm] at h2
      push_cast at h2 ⊢
      linarith
    by_cases hd0 : d = 0
    · -- first-order case
      have hy₀ : ∃ y₀, piGen G b r v y₀ ≠ 0 := by
        rcases h with h | h
        · exact absurd (hd ▸ hd0) h
        · exact h
      obtain ⟨y₀, hy₀⟩ := hy₀
      by_cases hπ0 : π = 0
      · -- then `l ≠ 0`
        have hl0 : l ≠ 0 := by
          rcases hθ with hθ | hθ
          · rw [hl]; exact hθ
          · exfalso
            apply hy₀
            have e1 : piGen G b r v y₀ = piGen G b r v y := by
              unfold piGen
              rw [hθ y₀, hθ y]
            rw [e1, ← hπ, hπ0]
        refine tendsto_of_eventually_linear (a := |l|) (C := |l| + C) (abs_pos.mpr hl0)
          (Eventually.of_forall fun k ↦ ?_)
        have h1 := hmain k
        rw [hd0, hπ0, mul_zero, zero_add, zero_add] at h1
        have h2 : |(k : ℝ) ^ 2 * (s k * l)| = (k : ℝ) ^ 2 / ((k : ℝ) + 1) * |l| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2),
            abs_of_pos (hs0 k), hsR]
          ring
        have h3 : (k : ℝ) - 1 ≤ (k : ℝ) ^ 2 / ((k : ℝ) + 1) := by
          rw [le_div_iff₀ (by positivity)]
          nlinarith
        have h4 := mul_le_mul_of_nonneg_right h3 (abs_nonneg l)
        rw [h2] at h1
        linarith
      · -- `π ≠ 0`: eventually `|s l| ≤ |π| / 2`
        have hπpos : 0 < |π| := abs_pos.mpr hπ0
        refine tendsto_of_eventually_linear (a := |π| / 2) (C := C) (by positivity) ?_
        filter_upwards [eventually_ge_atTop ⌈2 * |l| / |π|⌉₊] with k hk
        have hk' : 2 * |l| / |π| ≤ (k : ℝ) := by
          have h1 : 2 * |l| / |π| ≤ (⌈2 * |l| / |π|⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : ((⌈2 * |l| / |π|⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
          linarith
        have hsl : |(s k : ℝ) * l| ≤ |π| / 2 := by
          rw [abs_mul, abs_of_pos (hs0 k), hsR, div_mul_eq_mul_div, one_mul,
            div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ hπpos] at hk'
          nlinarith [abs_nonneg l]
        have h2 : |π| / 2 ≤ |π + s k * l| := by
          have := abs_sub_abs_le_abs_sub π (-(s k * l))
          rw [sub_neg_eq_add, abs_neg] at this
          linarith
        have h1 := hmain k
        rw [hd0, mul_zero, zero_add, abs_mul,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) ^ 2)] at h1
        have h3 : (k : ℝ) * (|π| / 2) ≤ (k : ℝ) ^ 2 * |π + s k * l| :=
          mul_le_mul (sq_ge_self_nat k) h2 (by positivity) (by positivity)
        linarith
    · -- leading case
      have hdpos : 0 < |d| := abs_pos.mpr hd0
      obtain ⟨A, hA⟩ : ∃ A : ℝ, A = |π| + |l| := ⟨_, rfl⟩
      have hA0 : 0 ≤ A := by rw [hA]; positivity
      refine tendsto_of_eventually_linear (a := 1) (C := C) one_pos ?_
      filter_upwards [eventually_ge_atTop (⌈2 * (A + 1) / |d|⌉₊ + 1)] with k hk
      have hk1 : (1 : ℝ) ≤ k := by
        have : 1 ≤ k := le_trans (Nat.le_add_left 1 _) hk
        exact_mod_cast this
      have hk2 : 2 * (A + 1) / |d| ≤ (k : ℝ) := by
        have h1 : 2 * (A + 1) / |d| ≤ (⌈2 * (A + 1) / |d|⌉₊ : ℝ) := Nat.le_ceil _
        have h2 : ((⌈2 * (A + 1) / |d|⌉₊ : ℕ) : ℝ) ≤ k := by
          have : ⌈2 * (A + 1) / |d|⌉₊ ≤ k := le_trans (Nat.le_add_right _ 1) hk
          exact_mod_cast this
        linarith
      rw [div_le_iff₀ hdpos] at hk2
      obtain ⟨K, hK⟩ : ∃ K : ℝ, K = (k : ℝ) ^ 2 := ⟨_, rfl⟩
      have hKk : (k : ℝ) ≤ K := by rw [hK]; exact sq_ge_self_nat k
      have hK0 : 0 ≤ K := by rw [hK]; positivity
      have ht : |π + s k * l| ≤ A := by
        have h1 := abs_add_le π (s k * l)
        have h2 : |(s k : ℝ) * l| ≤ |l| := by
          rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) (hs1 k)
        rw [hA]; linarith
      have h1 := hmain k
      rw [← hK] at h1
      have h2 := abs_sub_abs_le_abs_sub (K ^ 2 / 2 * d) (-(K * (π + s k * l)))
      rw [sub_neg_eq_add, abs_neg, abs_mul, abs_mul, abs_of_nonneg hK0,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ K ^ 2 / 2)] at h2
      have h3 : K * |π + s k * l| ≤ K * A := mul_le_mul_of_nonneg_left ht hK0
      have h4 : A + 1 ≤ |d| / 2 * K := by nlinarith
      have h5 : K * (A + 1) ≤ K * (|d| / 2 * K) := mul_le_mul_of_nonneg_left h4 hK0
      nlinarith

end Funktor.Open.P56

#print axioms Funktor.Open.P56.strong_of_generator
