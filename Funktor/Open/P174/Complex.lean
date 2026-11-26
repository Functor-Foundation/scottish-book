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
import Mathlib

/-!
# Scottish Book Problem 174 over the complex numbers

Let `V` be a quasinilpotent operator on a Banach space `B` over a nontrivially normed field `𝕜`
(the general part of this file does not use that the scalars are complex), let
`X = {f : ℕ → B | ∀ k, f k = V (f (k + 1))}` (the inverse limit of `B ← B ← ⋯` along `V`, a closed
subspace of the countable product `ℕ → B`) and let `U` be the shift `(U f) k = f (k + 1)`. Then

* `1 - c • U` is a continuous linear equivalence of `X` for every `c : ℂ`: for `c ≠ 0` the operator
  `V - c` has an inverse `W` on `B`, and the inverse of `1 - c • U` is `f ↦ (W (V (f k)))ₖ`;
* for `c ≠ 0` and `x ≠ 0` the Neumann series `∑ c ^ k • U ^ k x` diverges: otherwise
  `c ^ k • x (j + k) → 0` for every `j`, and `x j = V ^ k (x (j + k))` gives
  `‖x j‖ ≤ ‖V ^ k‖ * ‖c‖⁻¹ ^ k * ‖c ^ k • x (j + k)‖ → 0`.

The concrete instance is the weighted backward shift `(V a) n = a (n + 1) / (n + 1)` on bounded
sequences, with `‖V ^ k‖ ≤ 1 / k !`; the sequence `f k = k ! • e k` is a nonzero element of `X`.
-/

namespace Funktor.Open.P174

open ScottishBook174 Filter Topology
open scoped BoundedContinuousFunction Nat

section General

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {B : Type*} [NormedAddCommGroup B]
  [NormedSpace 𝕜 B]

/-- The inverse limit of `B ← B ← ⋯` along `V`, as a subspace of the product. -/
def invLim (V : B →L[𝕜] B) : Submodule 𝕜 (ℕ → B) where
  carrier := {f | ∀ k, f k = V (f (k + 1))}
  add_mem' := fun {f g} hf hg k => by
    show f k + g k = V (f (k + 1) + g (k + 1))
    rw [map_add, ← hf k, ← hg k]
  zero_mem' := fun k => by simp
  smul_mem' := fun c f hf k => by
    show c • f k = V (c • f (k + 1))
    rw [map_smul, ← hf k]

theorem mem_invLim {V : B →L[𝕜] B} {f : ℕ → B} : f ∈ invLim V ↔ ∀ k, f k = V (f (k + 1)) :=
  Iff.rfl

theorem isClosed_invLim (V : B →L[𝕜] B) : IsClosed (invLim V : Set (ℕ → B)) := by
  have : (invLim V : Set (ℕ → B)) = ⋂ k, {f | f k = V (f (k + 1))} := by
    ext f
    simp [mem_invLim]
  rw [this]
  exact isClosed_iInter fun k =>
    isClosed_eq (continuous_apply k) (V.continuous.comp (continuous_apply (k + 1)))

/-- The shift on the inverse limit. -/
noncomputable def shift (V : B →L[𝕜] B) : invLim V →L[𝕜] invLim V :=
  ((ContinuousLinearMap.pi fun k : ℕ =>
      (ContinuousLinearMap.proj (k + 1) : (ℕ → B) →L[𝕜] B)).comp
    (invLim V).subtypeL).codRestrict (invLim V) fun f k => f.2 (k + 1)

theorem shift_apply (V : B →L[𝕜] B) (f : invLim V) (k : ℕ) :
    (shift V f : ℕ → B) k = (f : ℕ → B) (k + 1) := rfl

theorem shift_pow_apply (V : B →L[𝕜] B) (j : ℕ) (f : invLim V) (k : ℕ) :
    ((shift V ^ j) f : ℕ → B) k = (f : ℕ → B) (k + j) := by
  induction j generalizing f with
  | zero => simp
  | succ j ih =>
    rw [pow_succ]
    change ((shift V ^ j) (shift V f) : ℕ → B) k = _
    rw [ih, shift_apply, add_assoc]

theorem eq_pow_apply {V : B →L[𝕜] B} (f : invLim V) (j k : ℕ) :
    (f : ℕ → B) j = (V ^ k) ((f : ℕ → B) (j + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ih, pow_succ, ← add_assoc]
    change _ = (V ^ k) (V ((f : ℕ → B) (j + k + 1)))
    rw [← f.2 (j + k)]

/-- For a quasinilpotent `V` and `c ≠ 0`, `V - c` has a two-sided inverse commuting with `V`. -/
theorem exists_inverse [CompleteSpace B] (V : B →L[𝕜] B)
    (hV : ∀ r : ℝ, Tendsto (fun k : ℕ => ‖V ^ k‖ * r ^ k) atTop (𝓝 0)) (c : 𝕜) (hc : c ≠ 0) :
    ∃ W : B →L[𝕜] B, W * (V - c • 1) = 1 ∧ (V - c • 1) * W = 1 ∧ W * V = V * W := by
  set T : B →L[𝕜] B := c⁻¹ • V with hT
  have hnorm : ∀ k : ℕ, ‖T ^ k‖ = ‖V ^ k‖ * ‖c⁻¹‖ ^ k := fun k => by
    rw [hT, smul_pow, norm_smul, norm_pow c⁻¹ k, mul_comm]
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ‖T ^ m‖ < 1 := by
    have := (hV ‖c⁻¹‖).eventually (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨m, hm⟩ := this.exists
    exact ⟨m, by rw [hnorm]; exact hm⟩
  set u : (B →L[𝕜] B)ˣ := Units.oneSub (T ^ m) hm with hu
  set S : B →L[𝕜] B := ∑ i ∈ Finset.range m, T ^ i with hS
  have h1 : (1 - T) * (S * ↑u⁻¹) = 1 := by
    rw [← mul_assoc, hS, mul_neg_geom_sum]
    exact u.mul_inv
  have h2 : (↑u⁻¹ * S) * (1 - T) = 1 := by
    rw [mul_assoc, hS, geom_sum_mul_neg]
    exact u.inv_mul
  have h3 : ↑u⁻¹ * S = S * ↑u⁻¹ := left_inv_eq_right_inv h2 h1
  rw [h3] at h2
  set P : B →L[𝕜] B := S * ↑u⁻¹ with hP
  have hVT : V - c • (1 : B →L[𝕜] B) = (-c) • (1 - T) := by
    rw [hT, smul_sub, smul_smul, neg_mul, mul_inv_cancel₀ hc]
    simp
    abel
  have hPT : P * T = T * P := by
    have e1 : P * T = P - 1 := by
      have : P * (1 - T) = 1 := h2
      rw [mul_sub, mul_one] at this
      rw [← this]; abel
    have e2 : T * P = P - 1 := by
      have : (1 - T) * P = 1 := h1
      rw [sub_mul, one_mul] at this
      rw [← this]; abel
    rw [e1, e2]
  refine ⟨(-c)⁻¹ • P, ?_, ?_, ?_⟩
  · rw [hVT, smul_mul_smul_comm, inv_mul_cancel₀ (neg_ne_zero.mpr hc), one_smul, h2]
  · rw [hVT, smul_mul_smul_comm, mul_inv_cancel₀ (neg_ne_zero.mpr hc), one_smul, h1]
  · have hVc : V = c • T := by rw [hT, smul_smul, mul_inv_cancel₀ hc, one_smul]
    rw [hVc, smul_mul_smul_comm, smul_mul_smul_comm, hPT, mul_comm]

/-- The candidate inverse of `1 - c • shift V`. -/
noncomputable def resolv (V W : B →L[𝕜] B) (hWV : W * V = V * W) : invLim V →L[𝕜] invLim V :=
  ((ContinuousLinearMap.pi fun k : ℕ =>
      (W * V).comp (ContinuousLinearMap.proj k : (ℕ → B) →L[𝕜] B)).comp
    (invLim V).subtypeL).codRestrict (invLim V) fun f k => by
      show W (V ((f : ℕ → B) k)) = V (W (V ((f : ℕ → B) (k + 1))))
      rw [← f.2 k]
      exact DFunLike.congr_fun hWV _

theorem resolv_apply (V W : B →L[𝕜] B) (hWV : W * V = V * W) (f : invLim V) (k : ℕ) :
    (resolv V W hWV f : ℕ → B) k = W (V ((f : ℕ → B) k)) := rfl

/-- The general statement: on the inverse limit of a quasinilpotent operator, `1 - c • shift` is
invertible for every `c`, and the Neumann series diverges at every nonzero point. -/
theorem general [CompleteSpace B] (V : B →L[𝕜] B)
    (hV : ∀ r : ℝ, Tendsto (fun k : ℕ => ‖V ^ k‖ * r ^ k) atTop (𝓝 0)) :
    (∀ c : 𝕜, ∃ e : invLim V ≃L[𝕜] invLim V, ∀ x, e x = x - c • shift V x) ∧
      ∀ c : 𝕜, c ≠ 0 → ∀ x : invLim V, x ≠ 0 → ¬ ∃ y : invLim V,
        Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, c ^ k • (shift V ^ k) x) atTop (𝓝 y) := by
  refine ⟨fun c => ?_, fun c hc x hx ⟨y, hy⟩ => hx ?_⟩
  · by_cases hc : c = 0
    · exact ⟨ContinuousLinearEquiv.refl 𝕜 _, fun x => by simp [hc]⟩
    obtain ⟨W, hW1, hW2, hWV⟩ := exists_inverse V hV c hc
    have hWb : ∀ b : B, W (V b - c • b) = b := fun b => by
      have := DFunLike.congr_fun hW1 b
      simpa using this
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.id 𝕜 (invLim V) - c • shift V) (resolv V W hWV) ?_ ?_, fun x => rfl⟩
    · intro x
      apply Subtype.ext
      funext k
      show W (V ((x : ℕ → B) k - c • (x : ℕ → B) (k + 1))) = (x : ℕ → B) k
      rw [map_sub, map_smul, ← x.2 k, hWb]
    · intro x
      apply Subtype.ext
      funext k
      show W (V ((x : ℕ → B) k)) - c • W (V ((x : ℕ → B) (k + 1))) = (x : ℕ → B) k
      rw [← x.2 k, ← map_smul, ← map_sub, hWb]
  · apply Subtype.ext
    funext j
    show (x : ℕ → B) j = 0
    -- the `j`-th coordinates of the partial sums converge
    have hcont : Continuous fun f : invLim V => (f : ℕ → B) j :=
      (continuous_apply j).comp continuous_subtype_val
    have hS : Tendsto (fun N : ℕ => ∑ k ∈ Finset.range N, c ^ k • (x : ℕ → B) (j + k)) atTop
        (𝓝 ((y : ℕ → B) j)) := by
      refine ((hcont.tendsto y).comp hy).congr fun N => ?_
      simp only [Function.comp_apply, Submodule.coe_sum, Finset.sum_apply, Submodule.coe_smul,
        Pi.smul_apply, shift_pow_apply]
    -- so the terms tend to zero
    have hterm : Tendsto (fun k : ℕ => c ^ k • (x : ℕ → B) (j + k)) atTop (𝓝 0) := by
      have h2 := (hS.comp (tendsto_add_atTop_nat 1)).sub hS
      rw [sub_self] at h2
      refine h2.congr fun N => ?_
      simp only [Function.comp_apply, Finset.sum_range_succ, add_sub_cancel_left]
    have hbound : ∀ k : ℕ, ‖(x : ℕ → B) j‖ ≤
        ‖V ^ k‖ * ‖c‖⁻¹ ^ k * ‖c ^ k • (x : ℕ → B) (j + k)‖ := by
      intro k
      have hck : ‖c‖ ^ k ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hc)
      calc ‖(x : ℕ → B) j‖ = ‖(V ^ k) ((x : ℕ → B) (j + k))‖ := by rw [← eq_pow_apply]
        _ ≤ ‖V ^ k‖ * ‖(x : ℕ → B) (j + k)‖ := (V ^ k).le_opNorm _
        _ = ‖V ^ k‖ * ‖c‖⁻¹ ^ k * ‖c ^ k • (x : ℕ → B) (j + k)‖ := by
          rw [norm_smul, norm_pow c k, inv_pow]
          field_simp
    have hlim := (hV ‖c‖⁻¹).mul hterm.norm
    rw [norm_zero, mul_zero] at hlim
    have := ge_of_tendsto' hlim hbound
    exact norm_le_zero_iff.mp this

end General

theorem wshift_bound (a : ℕ →ᵇ ℂ) (n : ℕ) : ‖a (n + 1) / ((n : ℂ) + 1)‖ ≤ ‖a‖ := by
  rw [norm_div]
  have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
    rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
  rw [h1]
  exact (div_le_self (norm_nonneg _) (by linarith [n.cast_nonneg (α := ℝ)])).trans
    (a.norm_coe_le_norm _)

/-- The weighted backward shift `(V a) n = a (n + 1) / (n + 1)` on bounded sequences. -/
noncomputable def wshift : (ℕ →ᵇ ℂ) →L[ℂ] (ℕ →ᵇ ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun a => BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
        (fun n : ℕ => a (n + 1) / ((n : ℂ) + 1)) ‖a‖ (wshift_bound a)
      map_add' := fun a b => by
        ext n
        simp [add_div]
      map_smul' := fun c a => by
        ext n
        simp [mul_div_assoc] }
    1 fun a => by
      rw [one_mul]
      exact (BoundedContinuousFunction.norm_le (norm_nonneg _)).2 (wshift_bound a)

theorem wshift_apply (a : ℕ →ᵇ ℂ) (n : ℕ) : wshift a n = a (n + 1) / ((n : ℂ) + 1) := rfl

theorem norm_wshift_pow_apply (k : ℕ) (a : ℕ →ᵇ ℂ) (n : ℕ) :
    ‖(wshift ^ k) a n‖ ≤ ‖a‖ * n ! / (n + k)! := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero, add_zero]
    have hn : ((n ! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [mul_div_assoc, div_self hn, mul_one]
    exact a.norm_coe_le_norm n
  | succ k ih =>
    rw [pow_succ']
    change ‖wshift ((wshift ^ k) a) n‖ ≤ _
    rw [wshift_apply, norm_div]
    have h1 : ‖(n : ℂ) + 1‖ = (n : ℝ) + 1 := by
      rw [← Nat.cast_succ, Complex.norm_natCast, Nat.cast_succ]
    rw [h1]
    have h2 := ih (n + 1)
    have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [div_le_iff₀ hpos]
    refine h2.trans (le_of_eq ?_)
    have e : n + 1 + k = n + (k + 1) := by ring
    rw [e, Nat.factorial_succ]
    push_cast
    have hf : (((n + (k + 1))! : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp

theorem norm_wshift_pow_le (k : ℕ) : ‖wshift ^ k‖ ≤ 1 / k ! := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun a => ?_
  rw [BoundedContinuousFunction.norm_le (by positivity)]
  intro n
  refine (norm_wshift_pow_apply k a n).trans ?_
  have hk : (0 : ℝ) < (k ! : ℕ) := Nat.cast_pos.mpr k.factorial_pos
  have hnk : (0 : ℝ) < ((n + k)! : ℕ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hle : ((n ! * k ! : ℕ) : ℝ) ≤ ((n + k)! : ℕ) :=
    Nat.cast_le.mpr (Nat.le_of_dvd (Nat.factorial_pos _)
      (Nat.factorial_mul_factorial_dvd_factorial_add n k))
  push_cast at hle
  rw [div_le_iff₀ hnk, one_div, inv_mul_eq_div, div_mul_eq_mul_div, le_div_iff₀ hk]
  nlinarith [norm_nonneg a, mul_le_mul_of_nonneg_left hle (norm_nonneg a)]

theorem wshift_quasinilpotent (r : ℝ) :
    Tendsto (fun k : ℕ => ‖wshift ^ k‖ * r ^ k) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun k => ?_) (FloorSemiring.tendsto_pow_div_factorial_atTop |r|)
  rw [norm_mul, norm_norm, Real.norm_eq_abs, abs_pow]
  calc ‖wshift ^ k‖ * |r| ^ k ≤ 1 / k ! * |r| ^ k :=
        mul_le_mul_of_nonneg_right (norm_wshift_pow_le k) (by positivity)
    _ = |r| ^ k / k ! := by ring

/-- A nonzero element of the inverse limit: `f k = k ! • e k`. -/
noncomputable def witness : ℕ → (ℕ →ᵇ ℂ) := fun k =>
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℕ => if n = k then ((k ! : ℕ) : ℂ) else 0) (k ! : ℕ) fun n => by
      split_ifs
      · simp
      · simp

theorem witness_mem : witness ∈ invLim wshift := by
  intro k
  ext n
  rw [wshift_apply]
  simp only [witness, BoundedContinuousFunction.coe_ofNormedAddCommGroupDiscrete, add_left_inj]
  split_ifs with h
  · subst h
    rw [Nat.factorial_succ]
    push_cast
    have : ((n : ℂ) + 1) ≠ 0 := by
      rw [← Nat.cast_succ]; exact Nat.cast_ne_zero.mpr n.succ_ne_zero
    field_simp
  · simp

theorem witness_ne_zero : (⟨witness, witness_mem⟩ : invLim wshift) ≠ 0 := by
  intro h
  have h1 := congrArg (fun f : invLim wshift => (f : ℕ → (ℕ →ᵇ ℂ)) 0 0) h
  simp [witness] at h1

/-- Problem 174 over `ℂ`, with the type of the statement file. -/
theorem complex : type_of% scottish_book_174.variants.complex :=
  ⟨invLim wshift, shift wshift, isClosed_invLim wshift, ⟨_, witness_ne_zero⟩,
    (general wshift wshift_quasinilpotent).1, (general wshift wshift_quasinilpotent).2⟩

end Funktor.Open.P174

#print axioms Funktor.Open.P174.complex
