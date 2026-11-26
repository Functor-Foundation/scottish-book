/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesForMathlib.Data.Set.Density

/-!
# Natural density: complements and lacunary sets

* `Nat.partialDensity_univ`: on `ℕ`, the partial density is `#(S ∩ [0, N)) / N`;
* `Set.HasDensity.compl`: if `S ⊆ ℕ` has natural density `α`, its complement has density `1 - α`;
* `Nat.exists_gt_of_hasDensity`: a set of nonzero natural density is unbounded;
* `Nat.ncard_range_inter_Iio_le_log`, `Nat.hasDensity_zero_range_of_pow_le`: if `b ^ j ≤ k j` for
  some `b > 1` and all `j` (a lacunary sequence), then at most `log_b N + 1` values of `k` lie
  below `N`, so the range of `k` has natural density `0`;
* `Nat.hasDensity_one_compl_range_of_pow_le`: the complement of a lacunary range has density `1`.
-/

@[expose] public section

open Filter Topology

namespace Nat

open Set

/-- On `ℕ`, the partial density (relative to `univ`) is `#(S ∩ [0, N)) / N`. -/
@[simp]
theorem partialDensity_univ (S : Set ℕ) (N : ℕ) :
    S.partialDensity univ N = ((S ∩ Iio N).ncard : ℝ) / N := by
  simp [partialDensity]

/-- A set of natural numbers with nonzero natural density is unbounded. -/
theorem exists_gt_of_hasDensity {S : Set ℕ} {α : ℝ} (h : S.HasDensity α) (hα : α ≠ 0) (B : ℕ) :
    ∃ n ∈ S, B < n :=
  (infinite_of_hasDensity_pos h hα).exists_gt B

/-- If `b ^ j ≤ k j` for all `j`, then at most `log_b N + 1` values of `k` lie below `N`. -/
theorem ncard_range_inter_Iio_le_log {b : ℕ} (hb : 1 < b) {k : ℕ → ℕ} (hk : ∀ j, b ^ j ≤ k j)
    (N : ℕ) : (range k ∩ Iio N).ncard ≤ Nat.log b N + 1 := by
  have hsub : range k ∩ Iio N ⊆ k '' Iio (Nat.log b N + 1) := by
    rintro _ ⟨⟨j, rfl⟩, hj⟩
    refine ⟨j, ?_, rfl⟩
    simp only [mem_Iio] at hj ⊢
    have := Nat.le_log_of_pow_le hb ((hk j).trans hj.le)
    omega
  calc (range k ∩ Iio N).ncard ≤ (k '' Iio (Nat.log b N + 1)).ncard :=
        ncard_le_ncard hsub ((finite_Iio _).image _)
    _ ≤ (Iio (Nat.log b N + 1)).ncard := ncard_image_le (finite_Iio _)
    _ = Nat.log b N + 1 := by simp

/-- `(log_b N + 1) / N → 0`. -/
theorem tendsto_log_add_one_div_atTop {b : ℕ} (hb : 1 < b) :
    Tendsto (fun N : ℕ ↦ ((Nat.log b N + 1 : ℕ) : ℝ) / N) atTop (𝓝 0) := by
  have hlogb : 0 < Real.log b := Real.log_pos (by exact_mod_cast hb)
  have h1 : Tendsto (fun N : ℕ ↦ Real.log N / N) atTop (𝓝 0) := by
    have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp
      tendsto_natCast_atTop_atTop
    refine this.congr fun N ↦ ?_
    simp
  have h2 : Tendsto (fun N : ℕ ↦ (Real.log N / Real.log b + 1) / N) atTop (𝓝 0) := by
    have := (h1.div_const (Real.log b)).add tendsto_one_div_atTop_nhds_zero_nat
    simp only [zero_div, add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hN
    field_simp
  refine squeeze_zero' (Eventually.of_forall fun N ↦ by positivity) ?_ h2
  filter_upwards [eventually_gt_atTop 0] with N hN
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  push_cast
  have : (Nat.log b N : ℝ) * Real.log b ≤ Real.log N := by
    have hp : ((b ^ Nat.log b N : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.pow_log_le_self b hN.ne'
    have := Real.log_le_log (by positivity) hp
    rwa [Nat.cast_pow, Real.log_pow] at this
  have : (Nat.log b N : ℝ) ≤ Real.log N / Real.log b := by rwa [le_div_iff₀ hlogb]
  linarith

/-- The range of a lacunary sequence (`b ^ j ≤ k j` with `b > 1`) has natural density `0`. -/
theorem hasDensity_zero_range_of_pow_le {b : ℕ} (hb : 1 < b) {k : ℕ → ℕ}
    (hk : ∀ j, b ^ j ≤ k j) : (range k).HasDensity 0 := by
  unfold HasDensity
  simp only [partialDensity_univ]
  refine squeeze_zero (fun N ↦ by positivity) (fun N ↦ ?_) (tendsto_log_add_one_div_atTop hb)
  exact div_le_div_of_nonneg_right (by exact_mod_cast ncard_range_inter_Iio_le_log hb hk N)
    (Nat.cast_nonneg _)

end Nat

namespace Set.HasDensity

/-- If `S ⊆ ℕ` has natural density `α`, then its complement has natural density `1 - α`. -/
theorem compl {S : Set ℕ} {α : ℝ} (h : S.HasDensity α) : Sᶜ.HasDensity (1 - α) := by
  unfold HasDensity at h ⊢
  simp only [Nat.partialDensity_univ] at h ⊢
  refine (tendsto_const_nhds.sub h).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hc := ncard_inter_add_ncard_sdiff_eq_ncard (Iio N) S (finite_Iio N)
  rw [show (Iio N).ncard = N by simp] at hc
  have e1 : Sᶜ ∩ Iio N = Iio N \ S := by ext x; simp [and_comm]
  have e2 : S ∩ Iio N = Iio N ∩ S := inter_comm _ _
  rw [e1, e2]
  have hc' : ((Iio N \ S).ncard : ℝ) = N - (Iio N ∩ S).ncard := by
    have := congrArg (Nat.cast : ℕ → ℝ) hc
    push_cast at this
    linarith
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [hc']
  field_simp

end Set.HasDensity

namespace Nat

/-- The complement of the range of a lacunary sequence has natural density `1`. -/
theorem hasDensity_one_compl_range_of_pow_le {b : ℕ} (hb : 1 < b) {k : ℕ → ℕ}
    (hk : ∀ j, b ^ j ≤ k j) : (Set.range k)ᶜ.HasDensity 1 := by
  simpa using (hasDensity_zero_range_of_pow_le hb hk).compl

end Nat
