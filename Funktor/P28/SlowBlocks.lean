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
import Funktor.P28.DenseWindows

/-!
# Slowly growing blocks ending at positive terms

`exists_slow_blocks`: if the positive terms of `x` are dense and `Φ` is a nonnegative monotone
`o(k)` sequence, there are block ends `q 0 < q 1 < ⋯` such that every `x (q (j + 1))` is positive,
the block lengths `L j = q (j + 1) - q j` are `o(q j)`, and `Φ (q (j + 1)) = o(L j)`.

The blocks are chosen greedily: `q (j + 1)` is the first positive term at or after
`q j + 1 + g (q j)`, where `g k = k √ψ(k)` with `ψ k = Φ (2 k + 2) / k → 0`, so that
`Φ(2k + 2) = o(g k)` and `g k = o(k)`.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- **Slow blocks.** Block ends at positive terms with lengths `o(q j)` and
`Φ (q (j+1)) = o(L j)`. -/
theorem exists_slow_blocks {x : ℕ → ℝ} (hpos : PosDense x) {Φ : ℕ → ℝ} (hΦmono : Monotone Φ)
    (hΦ0 : ∀ k, 0 ≤ Φ k) (hΦ : Tendsto (fun k : ℕ ↦ Φ k / k) atTop (𝓝 0)) :
    ∃ q : ℕ → ℕ, StrictMono q ∧ (∀ j, 0 < x (q (j + 1))) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, Φ (q (j + 1)) ≤ ε * ((q (j + 1) : ℝ) - q j)) ∧
      (∀ ε > 0, ∀ᶠ j in atTop, ((q (j + 1) : ℝ) - q j) ≤ ε * q j) := by
  -- positive terms beyond any bound
  have hex : ∀ B : ℕ, ∃ i, B ≤ i ∧ 0 < x i := by
    intro B
    obtain ⟨N₀, hN₀⟩ := hpos 1 one_pos
    obtain ⟨k, hk1, -, hk3⟩ := hN₀ (max N₀ B) (le_max_left _ _) (2 * max N₀ B) (by
      push_cast
      linarith)
    exact ⟨k, (le_max_right _ _).trans hk1.le, hk3⟩
  set ψ : ℕ → ℝ := fun k ↦ Φ (2 * k + 2) / k with hψ
  have hψ0 : ∀ k, 0 ≤ ψ k := fun k ↦ div_nonneg (hΦ0 _) (Nat.cast_nonneg _)
  have hψt : Tendsto ψ atTop (𝓝 0) := by
    have h1 : Tendsto (fun k : ℕ ↦ Φ (2 * k + 2) / ((2 * k + 2 : ℕ) : ℝ)) atTop (𝓝 0) :=
      hΦ.comp (tendsto_atTop_mono (fun k ↦ by simp only [id]; omega) tendsto_id)
    have h2 : Tendsto (fun k : ℕ ↦ ((2 * k + 2 : ℕ) : ℝ) / k) atTop (𝓝 2) := by
      have : Tendsto (fun k : ℕ ↦ 2 + 2 / (k : ℝ)) atTop (𝓝 (2 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat 2)
      rw [add_zero] at this
      refine this.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      have : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      push_cast
      field_simp
    have := h1.mul h2
    rw [zero_mul] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [hψ]
    field_simp
  set g : ℕ → ℝ := fun k ↦ k * Real.sqrt (ψ k) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k ↦ mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  classical
  set q : ℕ → ℕ := fun j ↦ Nat.rec 0 (fun _ k ↦ Nat.find (hex (k + 1 + ⌈g k⌉₊))) j with hq
  have hqs : ∀ j, q (j + 1) = Nat.find (hex (q j + 1 + ⌈g (q j)⌉₊)) := fun j ↦ rfl
  have hq1 : ∀ j, q j + 1 + ⌈g (q j)⌉₊ ≤ q (j + 1) := fun j ↦ by
    rw [hqs]
    exact (Nat.find_spec (hex _)).1
  have hqx : ∀ j, 0 < x (q (j + 1)) := fun j ↦ by
    rw [hqs]
    exact (Nat.find_spec (hex _)).2
  have hmono : StrictMono q := strictMono_nat_of_lt_succ fun j ↦ by have := hq1 j; omega
  have hqt : Tendsto q atTop atTop := hmono.tendsto_atTop
  have hsq : Tendsto (fun j ↦ Real.sqrt (ψ (q j))) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp (hψt.comp hqt)
    rwa [Real.sqrt_zero] at this
  -- lower bound for the block length
  have hLlow : ∀ j, 1 + g (q j) ≤ (q (j + 1) : ℝ) - q j := fun j ↦ by
    have h := hq1 j
    have : (q j : ℝ) + 1 + ⌈g (q j)⌉₊ ≤ q (j + 1) := by exact_mod_cast h
    have := Nat.le_ceil (g (q j))
    linarith
  -- upper bound for the block length
  have hB : ∀ ε > 0, ∀ᶠ j in atTop, ((q (j + 1) : ℝ) - q j) ≤ ε * q j := by
    intro ε hε
    set η := min ε 1 / 2 with hη
    have hη0 : 0 < η := by positivity
    have hηε : η ≤ ε / 2 := by rw [hη]; linarith [min_le_left ε 1]
    have hη1 : η ≤ 1 / 2 := by rw [hη]; linarith [min_le_right ε 1]
    obtain ⟨N₀, hN₀⟩ := hpos η hη0
    have ev1 : ∀ᶠ j in atTop, N₀ + 1 ≤ q j := hqt.eventually_ge_atTop _
    have ev2 : ∀ᶠ j in atTop, Real.sqrt (ψ (q j)) ≤ η / 8 :=
      hsq.eventually (ge_mem_nhds (by positivity))
    have ev3 : ∀ᶠ j in atTop, (24 / η : ℝ) ≤ q j :=
      (tendsto_natCast_atTop_atTop.comp hqt).eventually_ge_atTop _
    filter_upwards [ev1, ev2, ev3] with j h1 h2 h3
    set B := q j + 1 + ⌈g (q j)⌉₊ with hBdef
    obtain ⟨k, hk1, hk2, hk3⟩ := hN₀ (B - 1) (by omega) ⌈(1 + η) * ((B - 1 : ℕ) : ℝ)⌉₊
      (Nat.le_ceil _)
    have hqk : q (j + 1) ≤ k := by
      rw [hqs]
      exact Nat.find_min' _ ⟨by omega, hk3⟩
    have hkM : (k : ℝ) < (1 + η) * ((B - 1 : ℕ) : ℝ) + 1 := by
      have : (k : ℝ) < ⌈(1 + η) * ((B - 1 : ℕ) : ℝ)⌉₊ := by exact_mod_cast hk2
      linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 + η) * ((B - 1 : ℕ) : ℝ) by positivity)]
    have hB1 : ((B - 1 : ℕ) : ℝ) = q j + ⌈g (q j)⌉₊ := by
      rw [hBdef, show q j + 1 + ⌈g (q j)⌉₊ - 1 = q j + ⌈g (q j)⌉₊ by omega]
      push_cast
      ring
    have hgc : (⌈g (q j)⌉₊ : ℝ) < g (q j) + 1 := Nat.ceil_lt_add_one (hg0 _)
    have hq0 : (0 : ℝ) ≤ q j := Nat.cast_nonneg _
    have hgq : g (q j) ≤ η / 8 * q j := by
      simp only [hg]
      nlinarith
    have hqk' : (q (j + 1) : ℝ) ≤ k := by exact_mod_cast hqk
    have h3' : 24 ≤ η * q j := by rwa [div_le_iff₀ hη0, mul_comm] at h3
    rw [hB1] at hkM
    nlinarith
  refine ⟨q, hmono, hqx, fun ε hε ↦ ?_, hB⟩
  filter_upwards [hB 1 one_pos, hsq.eventually (ge_mem_nhds hε), hqt.eventually_ge_atTop 1]
    with j h1 h2 h3
  have hq2 : q (j + 1) ≤ 2 * q j + 2 := by
    have : (q (j + 1) : ℝ) ≤ 2 * q j + 2 := by linarith
    exact_mod_cast this
  have hqpos : (0 : ℝ) < q j := by exact_mod_cast h3
  have hΦeq : Φ (2 * q j + 2) = q j * ψ (q j) := by
    simp only [hψ]
    rw [mul_div_cancel₀ _ hqpos.ne']
  have hL := hLlow j
  simp only [hg] at hL
  have hs0 := Real.sqrt_nonneg (ψ (q j))
  calc Φ (q (j + 1)) ≤ Φ (2 * q j + 2) := hΦmono hq2
    _ = q j * Real.sqrt (ψ (q j)) * Real.sqrt (ψ (q j)) := by
      rw [hΦeq, mul_assoc, Real.mul_self_sqrt (hψ0 _)]
    _ ≤ q j * Real.sqrt (ψ (q j)) * ε := by gcongr
    _ ≤ ε * (1 + q j * Real.sqrt (ψ (q j))) := by nlinarith
    _ ≤ ε * ((q (j + 1) : ℝ) - q j) := by gcongr

end Funktor.P28
