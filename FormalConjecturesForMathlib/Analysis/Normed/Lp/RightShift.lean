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

public import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# The right shift on `ℓᵖ(ℕ, E)`

* `lp.rightShift 𝕜 E p`: the right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` on `ℓᵖ(ℕ, E)`, as a
  `𝕜`-linear isometry (for `1 ≤ p ≤ ∞`);
* `lp.eq_zero_of_forall_apply_eq`: for `p < ∞`, a constant sequence in `ℓᵖ(ℕ, E)` is zero.
-/

@[expose] public section

open scoped ENNReal

namespace lp

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- The underlying function of the right shift. -/
def rightShiftFun (x : ℕ → E) : ℕ → E
  | 0 => 0
  | n + 1 => x n

@[simp] lemma rightShiftFun_zero (x : ℕ → E) : rightShiftFun x 0 = 0 := rfl

@[simp] lemma rightShiftFun_succ (x : ℕ → E) (n : ℕ) : rightShiftFun x (n + 1) = x n := rfl

lemma memℓp_rightShiftFun [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ E) p) :
    Memℓp (rightShiftFun ⇑x) p := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖x‖, ?_⟩
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n => exact norm_apply_le_norm hp0 x n
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    refine memℓp_gen ?_
    rw [← summable_nat_add_iff 1]
    simpa using (lp.memℓp x).summable hpr

lemma norm_rightShiftFun [Fact (1 ≤ p)] (x : lp (fun _ : ℕ ↦ E) p) :
    ‖(⟨rightShiftFun ⇑x, memℓp_rightShiftFun x⟩ : lp (fun _ : ℕ ↦ E) p)‖ = ‖x‖ := by
  set y : lp (fun _ : ℕ ↦ E) p := ⟨rightShiftFun ⇑x, memℓp_rightShiftFun x⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'
  rcases eq_or_ne p ∞ with rfl | hp
  · refine le_antisymm (norm_le_of_forall_le (norm_nonneg' x) fun n ↦ ?_)
      (norm_le_of_forall_le (norm_nonneg' y) fun n ↦ ?_)
    · cases n with
      | zero => simp [y]
      | succ n => exact norm_apply_le_norm hp0 x n
    · exact norm_apply_le_norm hp0 y (n + 1)
  · have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
    rw [norm_eq_tsum_rpow hpr, norm_eq_tsum_rpow hpr,
      ((lp.memℓp y).summable hpr).tsum_eq_zero_add]
    simp [y, Real.zero_rpow hpr.ne']

end lp

namespace lp

variable (𝕜 E : Type*) (p : ℝ≥0∞) [NormedRing 𝕜] [NormedAddCommGroup E] [Module 𝕜 E]
  [IsBoundedSMul 𝕜 E] [Fact (1 ≤ p)]

/-- The right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)` on `ℓᵖ(ℕ, E)` is a linear isometry. -/
def rightShift : lp (fun _ : ℕ ↦ E) p →ₗᵢ[𝕜] lp (fun _ : ℕ ↦ E) p where
  toFun x := ⟨rightShiftFun ⇑x, memℓp_rightShiftFun x⟩
  map_add' x y := by
    ext n
    cases n with
    | zero => exact (add_zero 0).symm
    | succ n => rfl
  map_smul' c x := by
    ext n
    cases n with
    | zero => exact (smul_zero c).symm
    | succ n => rfl
  norm_map' := norm_rightShiftFun

variable {𝕜 E p}

@[simp] lemma rightShift_apply_zero (x : lp (fun _ : ℕ ↦ E) p) : rightShift 𝕜 E p x 0 = 0 := rfl

@[simp] lemma rightShift_apply_succ (x : lp (fun _ : ℕ ↦ E) p) (n : ℕ) :
    rightShift 𝕜 E p x (n + 1) = x n := rfl

end lp

namespace lp

variable {E : Type*} [NormedAddCommGroup E] {p : ℝ≥0∞}

/-- For `p < ∞`, a constant sequence in `ℓᵖ(ℕ, E)` is zero. -/
theorem eq_zero_of_forall_apply_eq (hp0 : p ≠ 0) (hp : p ≠ ∞) {x : lp (fun _ : ℕ ↦ E) p}
    {c : E} (hx : ∀ n, x n = c) : x = 0 := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp
  have hlim := ((lp.memℓp x).summable hpr).tendsto_atTop_zero
  simp_rw [hx] at hlim
  have h0 : ‖c‖ ^ p.toReal = 0 := tendsto_nhds_unique tendsto_const_nhds hlim
  have hc : c = 0 := by simpa [Real.rpow_eq_zero_iff_of_nonneg (norm_nonneg c), hpr.ne'] using h0
  ext n
  simp [hx n, hc]

end lp
