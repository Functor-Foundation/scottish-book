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
import Mathlib

/-!
# Cesàro means of partial sums and the rearrangement set

`cesaroMean a N` is the mean of the first `N` partial sums of `∑ a n`, and `rearrSums a` is the set
of limits of these means over all rearrangements of the series (the set `R` of Scottish Book
Problem 28). Basic facts:
* `rearrSums_comp`: `R` does not change when the series is rearranged;
* `tendsto_cesaroMean_of_tendsto`: a convergent series is `C₁`-summable to its sum;
* `tendsto_partialSum_div`: for a `C₁`-summable series, `s_N / N → 0`;
* `rearrSums_add_of_summable`: adding an absolutely convergent series `b` translates `R` by `∑ b`.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- The mean of the first `N` partial sums `s_M = a 0 + ⋯ + a M` (`M < N`). -/
noncomputable def cesaroMean (a : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ M ∈ range N, ∑ n ∈ range (M + 1), a n) / N

/-- The set of `C₁`-sums of rearrangements of `∑ a n`. -/
def rearrSums (a : ℕ → ℝ) : Set ℝ :=
  {σ | ∃ π : Equiv.Perm ℕ, Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 σ)}

variable {a b : ℕ → ℝ}

theorem rearrSums_comp (a : ℕ → ℝ) (π : Equiv.Perm ℕ) : rearrSums (a ∘ π) = rearrSums a := by
  ext σ
  constructor
  · rintro ⟨τ, hτ⟩
    exact ⟨π * τ, by simpa [Equiv.Perm.coe_mul, Function.comp_assoc] using hτ⟩
  · rintro ⟨τ, hτ⟩
    refine ⟨π⁻¹ * τ, ?_⟩
    have : a ∘ π ∘ ⇑(π⁻¹ * τ) = a ∘ τ := by
      ext n; simp [Equiv.Perm.coe_mul]
    rw [Function.comp_assoc, this]; exact hτ

theorem cesaroMean_add (a b : ℕ → ℝ) (N : ℕ) :
    cesaroMean (a + b) N = cesaroMean a N + cesaroMean b N := by
  simp only [cesaroMean, Pi.add_apply, sum_add_distrib, add_div]

/-- A convergent series is `C₁`-summable to its sum. -/
theorem tendsto_cesaroMean_of_tendsto {s : ℝ}
    (h : Tendsto (fun M ↦ ∑ n ∈ range (M + 1), a n) atTop (𝓝 s)) :
    Tendsto (cesaroMean a) atTop (𝓝 s) := by
  have := h.cesaro
  refine this.congr fun N ↦ ?_
  rw [cesaroMean, div_eq_inv_mul]

lemma sum_range_partialSum_eq (a : ℕ → ℝ) (N : ℕ) :
    ∑ M ∈ range N, ∑ n ∈ range (M + 1), a n = N * cesaroMean a N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · rw [cesaroMean, mul_div_cancel₀ _ (by exact_mod_cast hN.ne')]

/-- For a `C₁`-summable series the partial sums are `o(N)`. -/
theorem tendsto_partialSum_div {σ : ℝ} (h : Tendsto (cesaroMean a) atTop (𝓝 σ)) :
    Tendsto (fun N : ℕ ↦ (∑ n ∈ range (N + 1), a n) / N) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ cesaroMean a (N + 1)) atTop (𝓝 σ) :=
    h.comp (tendsto_add_atTop_nat 1)
  have h2 : Tendsto (fun N : ℕ ↦ cesaroMean a (N + 1) / N) atTop (𝓝 0) :=
    h1.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun N ↦ cesaroMean a (N + 1) + cesaroMean a (N + 1) / N - cesaroMean a N)
      atTop (𝓝 0) := by
    simpa using (h1.add h2).sub h
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hs : ∑ n ∈ range (N + 1), a n
      = ((N + 1 : ℕ) : ℝ) * cesaroMean a (N + 1) - N * cesaroMean a N := by
    rw [← sum_range_partialSum_eq, ← sum_range_partialSum_eq,
      sum_range_succ (fun M ↦ ∑ n ∈ range (M + 1), a n) N]
    ring
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  rw [hs]
  field_simp
  push_cast
  ring

/-- The `C₁`-means of a rearranged absolutely convergent series tend to its sum. -/
lemma tendsto_cesaroMean_comp_of_summable (hb : Summable b) (π : Equiv.Perm ℕ) :
    Tendsto (cesaroMean (b ∘ π)) atTop (𝓝 (∑' n, b n)) := by
  have hs : HasSum (b ∘ π) (∑' n, b n) := (Equiv.hasSum_iff π).2 hb.hasSum
  exact tendsto_cesaroMean_of_tendsto (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1))

/-- Adding an absolutely convergent series translates the rearrangement set by its sum. -/
theorem rearrSums_add_of_summable (hb : Summable b) :
    rearrSums (a + b) = (fun σ ↦ σ + ∑' n, b n) '' rearrSums a := by
  ext τ
  constructor
  · rintro ⟨π, hπ⟩
    refine ⟨τ - ∑' n, b n, ⟨π, ?_⟩, by ring⟩
    have := hπ.sub (tendsto_cesaroMean_comp_of_summable hb π)
    refine this.congr fun N ↦ ?_
    rw [show (a + b) ∘ π = a ∘ π + b ∘ π from rfl, cesaroMean_add]; ring
  · rintro ⟨σ, ⟨π, hπ⟩, rfl⟩
    refine ⟨π, ?_⟩
    rw [show (a + b) ∘ π = a ∘ π + b ∘ π from rfl]
    exact (hπ.add (tendsto_cesaroMean_comp_of_summable hb π)).congr fun N ↦
      (cesaroMean_add _ _ N).symm

end Funktor.P28
