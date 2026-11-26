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
import FormalConjectures.ScottishBook.«167»

/-!
# Scottish Book Problem 167: a counterexample with one function

On the unit sphere `S` of `ℓ²` let `T` be the right shift and `f x = ∑ 2⁻ᵏ xₖ²`. Then `f` is
continuous, positive on `S`, and `f (T x) = f x / 2`, so `f (T x) ≠ f x` for every `x ∈ S`.
-/

namespace Funktor.Open.P167

open ScottishBook167

/-- The right shift on sequences. -/
def shiftFun (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => x k

theorem hasSum_sq (x : Hilbert) : HasSum (fun i ↦ x i ^ 2) (‖x‖ ^ 2) := by
  have h := lp.hasSum_inner (𝕜 := ℝ) (G := fun _ : ℕ ↦ ℝ) x x
  simpa [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs] using h

theorem memℓp_shift (x : Hilbert) : Memℓp (shiftFun x) 2 := by
  apply memℓp_gen
  have h : Summable fun i ↦ ‖x i‖ ^ (2 : ENNReal).toReal := (lp.memℓp x).summable (by norm_num)
  rw [← summable_nat_add_iff 1]
  simpa [shiftFun] using h

/-- The right shift on `ℓ²`. -/
noncomputable def shift (x : Hilbert) : Hilbert := ⟨shiftFun x, memℓp_shift x⟩

@[simp] theorem shift_zero (x : Hilbert) : shift x 0 = 0 := rfl

@[simp] theorem shift_succ (x : Hilbert) (k : ℕ) : shift x (k + 1) = x k := rfl

theorem norm_shift (x : Hilbert) : ‖shift x‖ = ‖x‖ := by
  have h1 := hasSum_sq (shift x)
  have h2 := hasSum_sq x
  have h3 : HasSum (fun i ↦ shift x i ^ 2) (‖x‖ ^ 2) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using h2
  have h4 := h1.unique h3
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h4

theorem shift_sub (x y : Hilbert) : shift (x - y) = shift x - shift y := by
  ext k
  cases k <;> simp

theorem continuous_shift : Continuous shift := by
  apply Isometry.continuous
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← shift_sub, norm_shift]

abbrev S : Type := Metric.sphere (0 : Hilbert) 1

theorem norm_eq_one (p : S) : ‖(p : Hilbert)‖ = 1 := by simp

/-- The shift as a map of the unit sphere into itself. -/
noncomputable def T (p : S) : S := ⟨shift p, by simp [norm_shift]⟩

theorem continuous_T : Continuous T :=
  (continuous_shift.comp continuous_subtype_val).subtype_mk _

/-- The terms of the series defining `f`. -/
noncomputable def term (k : ℕ) (x : Hilbert) : ℝ := (1 / 2 : ℝ) ^ k * x k ^ 2

theorem term_nonneg (k : ℕ) (x : Hilbert) : 0 ≤ term k x := by unfold term; positivity

theorem term_le (k : ℕ) (p : S) : term k p ≤ (1 / 2 : ℝ) ^ k := by
  have h : ‖(p : Hilbert) k‖ ≤ 1 := by
    simpa [norm_eq_one] using lp.norm_apply_le_norm (by norm_num) (p : Hilbert) k
  have h2 : (p : Hilbert) k ^ 2 ≤ 1 := by
    rw [Real.norm_eq_abs] at h
    nlinarith [abs_nonneg ((p : Hilbert) k), sq_abs ((p : Hilbert) k)]
  unfold term
  nlinarith [show (0 : ℝ) < (1 / 2 : ℝ) ^ k by positivity]

theorem summable_term (p : S) : Summable fun k ↦ term k p :=
  Summable.of_nonneg_of_le (fun k ↦ term_nonneg k p) (fun k ↦ term_le k p)
    summable_geometric_two

/-- The function `f x = ∑ 2⁻ᵏ xₖ²` on the sphere. -/
noncomputable def f (p : S) : ℝ := ∑' k, term k p

theorem continuous_f : Continuous f := by
  refine continuous_tsum (u := fun k ↦ (1 / 2 : ℝ) ^ k) (fun k ↦ ?_) summable_geometric_two
    fun k p ↦ ?_
  · have hc : Continuous fun p : S ↦ (p : Hilbert) k :=
      (lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 2 k).continuous.comp continuous_subtype_val
    unfold term
    fun_prop
  · rw [Real.norm_of_nonneg (term_nonneg k p)]
    exact term_le k p

theorem f_pos (p : S) : 0 < f p := by
  obtain ⟨k, hk⟩ : ∃ k, (p : Hilbert) k ≠ 0 := by
    by_contra h
    have h0 : (p : Hilbert) = 0 := by
      ext k
      by_contra hk
      exact h ⟨k, hk⟩
    have := norm_eq_one p
    rw [h0, norm_zero] at this
    norm_num at this
  refine (summable_term p).tsum_pos (fun k ↦ term_nonneg k p) k ?_
  unfold term
  positivity

theorem f_T (p : S) : f (T p) = f p / 2 := by
  unfold f
  rw [(summable_term (T p)).tsum_eq_zero_add, ← tsum_div_const]
  have h0 : term 0 (T p) = 0 := by simp [term, T]
  rw [h0, zero_add]
  congr 1
  ext k
  simp only [term, T, shift_succ]
  ring

/-- Scottish Book Problem 167, as stated in `FormalConjectures/ScottishBook/167.lean`. -/
theorem main : type_of% scottish_book_167 := by
  intro h
  obtain ⟨p, hp⟩ := h 1 (fun _ ↦ f) (fun _ ↦ continuous_f) T continuous_T
  have h1 := hp 0
  rw [f_T] at h1
  have := f_pos p
  linarith

end Funktor.Open.P167

#print axioms Funktor.Open.P167.main
