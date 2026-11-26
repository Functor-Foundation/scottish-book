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
import FormalConjectures.ScottishBook.«174»
import Funktor.Open.P174.Complex
import Mathlib

/-!
# Scottish Book Problem 174 in a space with a continuous norm

If the quasinilpotent operator `V` of `Funktor/Open/P174/Complex.lean` is injective, then
`f ↦ ‖f 0‖` is a continuous norm on the inverse limit `invLim V`. The instance is the two-sided
weighted shift `(V a) n = a (n + 1) / (|n| + 1)` on bounded sequences indexed by `ℤ`, with
entries in `𝕜 = ℝ` or `ℂ`:
`(V ^ k a) n = a (n + k) / ∏ i < k, (|n + i| + 1)`, and the product is at least `(k / 2)!`, so
`‖V ^ k‖ ≤ 1 / (k / 2)!`. The sequence `f k = k ! • e k` is a nonzero element of the inverse limit.
-/

namespace Funktor.Open.P174

open ScottishBook174 Filter Topology
open scoped BoundedContinuousFunction Nat

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [NormedAddCommGroup B]
  [NormedSpace 𝕜 B]

/-- If `V` is injective, an element of the inverse limit is determined by its coordinate `0`. -/
theorem eq_zero_of_apply_zero {V : B →L[𝕜] B} (hV : Function.Injective V) (f : invLim V)
    (h : (f : ℕ → B) 0 = 0) : f = 0 := by
  apply Subtype.ext
  funext k
  show (f : ℕ → B) k = 0
  induction k with
  | zero => exact h
  | succ k ih =>
    apply hV
    rw [← f.2 k, ih, map_zero]

/-- The seminorm `f ↦ ‖f 0‖` on the inverse limit. -/
noncomputable def norm0 (V : B →L[𝕜] B) : Seminorm 𝕜 (invLim V) :=
  (normSeminorm 𝕜 B).comp ((LinearMap.proj 0 : (ℕ → B) →ₗ[𝕜] B).comp (invLim V).subtype)

theorem norm0_apply (V : B →L[𝕜] B) (f : invLim V) : norm0 V f = ‖(f : ℕ → B) 0‖ := rfl

theorem continuous_norm0 (V : B →L[𝕜] B) : Continuous (norm0 V) := by
  have : (norm0 V : invLim V → ℝ) = fun f : invLim V => ‖(f : ℕ → B) 0‖ := rfl
  rw [this]
  exact continuous_norm.comp ((continuous_apply 0).comp continuous_subtype_val)

end General

/-- The product of the denominators of `k` consecutive weights starting at `n`. -/
def wprod (n : ℤ) (k : ℕ) : ℕ := ∏ i ∈ Finset.range k, ((n + i).natAbs + 1)

theorem wprod_pos (n : ℤ) (k : ℕ) : 0 < wprod n k := Finset.prod_pos fun _ _ => Nat.succ_pos _

theorem wprod_succ (n : ℤ) (k : ℕ) : wprod n (k + 1) = wprod n k * ((n + k).natAbs + 1) :=
  Finset.prod_range_succ _ _

theorem wprod_add_two (n : ℤ) (k : ℕ) :
    wprod n (k + 2) = (n.natAbs + 1) * wprod (n + 1) k * ((n + k + 1).natAbs + 1) := by
  unfold wprod
  rw [Finset.prod_range_succ, Finset.prod_range_succ']
  have h1 : ∀ i : ℕ, (n + ((i + 1 : ℕ) : ℤ)).natAbs = (n + 1 + (i : ℤ)).natAbs := fun i => by
    congr 1; push_cast; ring
  have h2 : (n + ((0 : ℕ) : ℤ)).natAbs = n.natAbs := by simp
  have h3 : (n + 1 + (k : ℤ)).natAbs = (n + k + 1).natAbs := by congr 1; ring
  simp only [h1]
  rw [h2, h3]
  ring

theorem factorial_half_le_wprod (k : ℕ) : ∀ n : ℤ, (k / 2)! ≤ wprod n k := by
  induction k using Nat.twoStepInduction with
  | zero => intro n; simp [wprod]
  | one => intro n; simp [wprod]
  | more k ih _ =>
    intro n
    rw [wprod_add_two, show (k + 2) / 2 = k / 2 + 1 by omega, Nat.factorial_succ]
    have h := ih (n + 1)
    have h4 : k / 2 + 1 ≤ (n.natAbs + 1) * ((n + k + 1).natAbs + 1) := by
      have h5 : k + 1 ≤ n.natAbs + (n + k + 1).natAbs := by omega
      have h6 : k / 2 ≤ k := Nat.div_le_self k 2
      nlinarith [Nat.zero_le (n.natAbs * (n + k + 1).natAbs)]
    calc (k / 2 + 1) * (k / 2)!
        ≤ ((n.natAbs + 1) * ((n + k + 1).natAbs + 1)) * wprod (n + 1) k := Nat.mul_le_mul h4 h
      _ = (n.natAbs + 1) * wprod (n + 1) k * ((n + k + 1).natAbs + 1) := by ring

section Example

variable {𝕜 : Type*} [RCLike 𝕜]

theorem wshift2_bound (a : ℤ →ᵇ 𝕜) (n : ℤ) : ‖a (n + 1) / ((n.natAbs : 𝕜) + 1)‖ ≤ ‖a‖ := by
  rw [norm_div]
  have h1 : ‖(n.natAbs : 𝕜) + 1‖ = (n.natAbs : ℝ) + 1 := by
    rw [← Nat.cast_succ, RCLike.norm_natCast, Nat.cast_succ]
  rw [h1]
  exact (div_le_self (norm_nonneg _) (by linarith [n.natAbs.cast_nonneg (α := ℝ)])).trans
    (a.norm_coe_le_norm _)

/-- The two-sided weighted shift `(V a) n = a (n + 1) / (|n| + 1)` on bounded sequences. -/
noncomputable def wshift2 (𝕜 : Type*) [RCLike 𝕜] : (ℤ →ᵇ 𝕜) →L[𝕜] (ℤ →ᵇ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun a => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℤ => a (n + 1) / ((n.natAbs : 𝕜) + 1)) ‖a‖ (wshift2_bound a)
      map_add' := fun a b => by
        ext n
        simp [add_div]
      map_smul' := fun c a => by
        ext n
        simp [mul_div_assoc] }
    1 fun a => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (wshift2_bound a)

theorem wshift2_apply (a : ℤ →ᵇ 𝕜) (n : ℤ) :
    wshift2 𝕜 a n = a (n + 1) / ((n.natAbs : 𝕜) + 1) := rfl

theorem wshift2_pow_apply (k : ℕ) (a : ℤ →ᵇ 𝕜) (n : ℤ) :
    (wshift2 𝕜 ^ k) a n = a (n + k) / (wprod n k : 𝕜) := by
  induction k generalizing a with
  | zero => simp [wprod]
  | succ k ih =>
    rw [pow_succ]
    change (wshift2 𝕜 ^ k) (wshift2 𝕜 a) n = _
    have e : n + ((k + 1 : ℕ) : ℤ) = n + k + 1 := by push_cast; ring
    rw [ih, wshift2_apply, e, wprod_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_div]
    congr 1
    ring

theorem norm_wshift2_pow_le (k : ℕ) : ‖wshift2 𝕜 ^ k‖ ≤ 1 / (((k / 2)! : ℕ) : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  rw [wshift2_pow_apply, norm_div, RCLike.norm_natCast]
  have hw : (0 : ℝ) < ((wprod n k : ℕ) : ℝ) := Nat.cast_pos.mpr (wprod_pos n k)
  have hf : (0 : ℝ) < (((k / 2)! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : (((k / 2)! : ℕ) : ℝ) ≤ ((wprod n k : ℕ) : ℝ) :=
    Nat.cast_le.mpr (factorial_half_le_wprod k n)
  calc ‖a (n + k)‖ / ((wprod n k : ℕ) : ℝ) ≤ ‖a‖ / ((wprod n k : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (a.norm_coe_le_norm _) hw.le
    _ ≤ ‖a‖ / (((k / 2)! : ℕ) : ℝ) := div_le_div_of_nonneg_left (norm_nonneg _) hf hle
    _ = 1 / (((k / 2)! : ℕ) : ℝ) * ‖a‖ := by ring

theorem wshift2_quasinilpotent (r : ℝ) :
    Tendsto (fun k : ℕ => ‖wshift2 𝕜 ^ k‖ * r ^ k) atTop (𝓝 0) := by
  set s : ℝ := max |r| 1 with hs
  have hs1 : 1 ≤ s := le_max_right _ _
  have hrs : |r| ≤ s := le_max_left _ _
  have hhalf : Tendsto (fun k : ℕ => k / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨2 * b, fun k hk => by omega⟩
  have h1 : Tendsto (fun k : ℕ => s * ((s ^ 2) ^ (k / 2) / (((k / 2)! : ℕ) : ℝ))) atTop (𝓝 0) := by
    have := ((FloorSemiring.tendsto_pow_div_factorial_atTop (s ^ 2)).comp hhalf).const_mul s
    simpa using this
  refine squeeze_zero_norm (fun k => ?_) h1
  rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_pow]
  have hk : |r| ^ k ≤ s * (s ^ 2) ^ (k / 2) := by
    calc |r| ^ k ≤ s ^ k := pow_le_pow_left₀ (abs_nonneg r) hrs k
      _ ≤ s ^ (2 * (k / 2) + 1) := pow_le_pow_right₀ hs1 (by omega)
      _ = s * (s ^ 2) ^ (k / 2) := by rw [pow_succ, pow_mul]; ring
  have hf : (0 : ℝ) < (((k / 2)! : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  calc ‖wshift2 𝕜 ^ k‖ * |r| ^ k ≤ 1 / (((k / 2)! : ℕ) : ℝ) * (s * (s ^ 2) ^ (k / 2)) :=
        mul_le_mul (norm_wshift2_pow_le (𝕜 := 𝕜) k) hk (by positivity) (by positivity)
    _ = s * ((s ^ 2) ^ (k / 2) / (((k / 2)! : ℕ) : ℝ)) := by ring

theorem wshift2_injective : Function.Injective (wshift2 𝕜) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  ext n
  have h : wshift2 𝕜 a (n - 1) = 0 := by rw [ha]; rfl
  rw [wshift2_apply, sub_add_cancel] at h
  have hne : (((n - 1).natAbs : 𝕜) + 1) ≠ 0 := by
    rw [← Nat.cast_succ]
    exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  exact (div_eq_zero_iff.mp h).resolve_right hne

/-- A nonzero element of the inverse limit: `f k = k ! • e k`. -/
noncomputable def witness2 (𝕜 : Type*) [RCLike 𝕜] : ℕ → (ℤ →ᵇ 𝕜) := fun k =>
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ => if n = (k : ℤ) then ((k ! : ℕ) : 𝕜) else 0) (k ! : ℕ) fun n => by
      split_ifs
      · simp
      · simp

theorem witness2_mem : witness2 𝕜 ∈ invLim (wshift2 𝕜) := by
  intro k
  ext n
  rw [wshift2_apply]
  simp only [witness2, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete]
  by_cases h : n = (k : ℤ)
  · subst h
    have h1 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [if_pos rfl, if_pos h1, Nat.factorial_succ, Int.natAbs_natCast]
    push_cast
    have : ((k : 𝕜) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr k.succ_ne_zero
    field_simp
  · have h1 : ¬ (n + 1 = ((k + 1 : ℕ) : ℤ)) := by push_cast; omega
    rw [if_neg h, if_neg h1, zero_div]

theorem witness2_ne_zero : (⟨witness2 𝕜, witness2_mem⟩ : invLim (wshift2 𝕜)) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : invLim (wshift2 𝕜) => (f : ℕ → (ℤ →ᵇ 𝕜)) 0 0) h
  simp [witness2] at h1

end Example

/-- Problem 174 in a space with a continuous norm, over `ℝ` and over `ℂ`, with the type of the
statement file. -/
theorem with_continuous_norm : type_of% scottish_book_174.variants.continuous_norm := fun 𝕜 _ =>
  ⟨invLim (wshift2 𝕜), shift (wshift2 𝕜), isClosed_invLim (wshift2 𝕜), ⟨_, witness2_ne_zero⟩,
    ⟨norm0 (wshift2 𝕜), continuous_norm0 (wshift2 𝕜), fun x hx =>
      eq_zero_of_apply_zero wshift2_injective x (norm_eq_zero.mp hx)⟩,
    (general (wshift2 𝕜) wshift2_quasinilpotent).1, (general (wshift2 𝕜) wshift2_quasinilpotent).2⟩

end Funktor.Open.P174

#print axioms Funktor.Open.P174.with_continuous_norm
