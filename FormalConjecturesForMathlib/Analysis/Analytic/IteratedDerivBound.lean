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

public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# Cauchy bounds for the derivatives of an analytic function of one variable

If `f : 𝕜 → F` is analytic at `x`, then there are `C > 0` and `0 < ρ ≤ 1` with
`‖f⁽ⁿ⁾ x‖ ≤ C n! / ρⁿ` for every `n`: the derivatives are `n!` times the coefficients of the power
series, and those decay geometrically inside the radius of convergence.

## Main results

* `AnalyticAt.exists_norm_iteratedDeriv_le`.
-/

@[expose] public section

open scoped Nat NNReal ENNReal

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] [CompleteSpace F]

/-- **Cauchy bounds.** The derivatives at `x` of a function analytic at `x` grow at most like
`C n! / ρⁿ`; the radius `ρ` can be taken `≤ 1`. -/
theorem AnalyticAt.exists_norm_iteratedDeriv_le {f : 𝕜 → F} {x : 𝕜} (h : AnalyticAt 𝕜 f x) :
    ∃ C ρ : ℝ, 0 < C ∧ 0 < ρ ∧ ρ ≤ 1 ∧ ∀ n, ‖iteratedDeriv n f x‖ ≤ C * n ! / ρ ^ n := by
  obtain ⟨p, r, hp⟩ := h
  obtain ⟨ρ, hρ0, hρr⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp.r_pos
  set ρ' : ℝ≥0 := min ρ 1
  obtain ⟨C, hC, hCb⟩ := p.norm_mul_pow_le_of_lt_radius
    ((ENNReal.coe_le_coe.mpr (min_le_left ρ 1)).trans_lt (hρr.trans_le hp.r_le))
  have hρ'0 : 0 < (ρ' : ℝ) := NNReal.coe_pos.mpr (lt_min (by exact_mod_cast hρ0) one_pos)
  refine ⟨C, ρ', hC, hρ'0, NNReal.coe_le_one.mpr (min_le_right _ _), fun n ↦ ?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hp.factorial_smul 1 n, le_div_iff₀ (pow_pos hρ'0 n)]
  have h1 : ‖p n (fun _ ↦ (1 : 𝕜))‖ ≤ ‖p n‖ :=
    (p n).unit_le_opNorm (pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun _ ↦ norm_one.le)
  calc ‖n ! • p n (fun _ ↦ (1 : 𝕜))‖ * ρ' ^ n ≤ n ! * (‖p n‖ * ρ' ^ n) := by
        rw [← mul_assoc]; gcongr; exact norm_nsmul_le.trans (by gcongr)
    _ ≤ C * n ! := by rw [mul_comm C]; gcongr; exact hCb n
