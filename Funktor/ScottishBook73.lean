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
import FormalConjectures.ScottishBook.«73»
import FormalConjecturesForMathlib.Analysis.Normed.Module.Multilinear.Polarization

/-!
# Scottish Book Problem 73: the polarization constant is `nⁿ / n!`

Proof of `ScottishBook73.scottish_book_73` and of its variant `normed` (Martin's bound and the
`ℓ¹` example of the commentary), details in our words. Completeness is never used, and `n = 0`
(constant maps) is direct.

* Upper bound (library, `ContinuousMultilinearMap.opNorm_le_of_forall_norm_apply_diag_le`): the
  polarization identity
  `Σ_ε ε₁⋯εₙ F(Σ εⱼ xⱼ, …, Σ εⱼ xⱼ) = 2ⁿ n! F(x₁, …, xₙ)` over `ε ∈ {±1}ⁿ` (expand by
  multilinearity; the coefficient of `F(x ∘ f)` vanishes unless `f` is a permutation, by flipping
  a sign outside the range of `f`). With `‖xⱼ‖ ≤ 1` each `‖Σ εⱼ xⱼ‖ ≤ n`, which gives
  `‖F(x₁, …, xₙ)‖ ≤ nⁿ / n! · M`.
* Lower bound: on `ℓ¹ⁿ` the symmetrization `G(v₁, …, vₙ) = Σ_σ Π_i (vᵢ)_{σ i}` has
  `G(x, …, x) = n! Π xᵢ`, at most `n! / nⁿ` on the unit ball by AM-GM, while `G(e₁, …, eₙ) = 1`.
-/

open ScottishBook73

namespace Funktor.ScottishBook73

open Finset

variable {n : ℕ}

/-- Martin's bound for every `n`; the case `n = 0` (constant maps) is direct. -/
theorem opNorm_le_of_forall_norm_apply_diag_le {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) : ‖F‖ ≤ (n : ℝ) ^ n / n.factorial * M := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ‖F (fun _ ↦ 0)‖ ≤ M := hM 0 (by simp)
    refine F.opNorm_le_bound (by simpa using (norm_nonneg _).trans h0) fun m ↦ ?_
    simpa [Subsingleton.elim m (fun _ ↦ 0)] using h0
  · exact ContinuousMultilinearMap.opNorm_le_of_forall_norm_apply_diag_le hn F hF hM

lemma mem_polarizationConstants : (n : ℝ) ^ n / n.factorial ∈ polarizationConstants n :=
  fun _ _ _ _ _ _ _ _ F hF _ hM ↦ opNorm_le_of_forall_norm_apply_diag_le F hF hM

/-- The coordinate space `ℓ¹ⁿ`. -/
abbrev L1 (n : ℕ) := PiLp 1 (fun _ : Fin n ↦ ℝ)

/-- The symmetrization of `x₁ ⋯ xₙ` on `ℓ¹ⁿ`. -/
noncomputable def G (n : ℕ) : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ L1 n) ℝ :=
  ∑ σ : Equiv.Perm (Fin n),
    (ContinuousMultilinearMap.mkPiAlgebra ℝ (Fin n) ℝ).compContinuousLinearMap
      fun i ↦ PiLp.proj 1 (fun _ : Fin n ↦ ℝ) (σ i)

lemma G_apply (v : Fin n → L1 n) : G n v = ∑ σ : Equiv.Perm (Fin n), ∏ i, v i (σ i) := by
  simp [G, ContinuousMultilinearMap.mkPiAlgebra_apply]

lemma G_symm (τ : Equiv.Perm (Fin n)) (v : Fin n → L1 n) : G n (v ∘ τ) = G n v := by
  rw [G_apply, G_apply]
  have h : ∀ σ : Equiv.Perm (Fin n), ∏ i, (v ∘ τ) i (σ i) = ∏ j, v j ((σ * τ⁻¹) j) := by
    intro σ
    rw [← Equiv.prod_comp τ (fun j ↦ v j ((σ * τ⁻¹) j))]
    refine prod_congr rfl fun i _ ↦ ?_
    simp
  rw [sum_congr rfl fun σ _ ↦ h σ]
  exact Equiv.sum_comp (Equiv.mulRight τ⁻¹) (fun σ ↦ ∏ j, v j (σ j))

lemma G_diag (x : L1 n) : G n (fun _ ↦ x) = n.factorial * ∏ i, x i := by
  rw [G_apply]
  have h : ∀ σ : Equiv.Perm (Fin n), ∏ i, x (σ i) = ∏ i, x i := fun σ ↦ Equiv.prod_comp σ _
  rw [sum_congr rfl fun σ _ ↦ h σ, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul]

lemma G_basis : G n (fun i ↦ PiLp.single 1 i (1 : ℝ)) = 1 := by
  rw [G_apply, sum_eq_single 1]
  · simp
  · intro σ _ hσ
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ i := by
      by_contra h
      push Not at h
      exact hσ (Equiv.ext h)
    exact prod_eq_zero (mem_univ i) (PiLp.single_eq_of_ne 1 hi 1)
  · simp

/-- AM-GM on the unit ball of `ℓ¹ⁿ`. -/
lemma abs_prod_le (x : L1 n) (hx : ‖x‖ ≤ 1) : |∏ i, x i| ≤ 1 / (n : ℝ) ^ n := by
  have hsum : ∑ i, |x i| ≤ 1 := by simpa [PiLp.norm_eq_of_L1] using hx
  rw [abs_prod, one_div, ← inv_pow]
  refine (Real.prod_le_pow_sum_div_card _ fun i ↦ abs_nonneg _).trans ?_
  rw [Fintype.card_fin, div_eq_mul_inv, mul_comm]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (by positivity) hsum) n

/-- The `ℓ¹ⁿ` example: no constant below `nⁿ / n!` works for `G`. -/
lemma le_of_forall_G {c : ℝ}
    (hc : ∀ M : ℝ, (∀ x : L1 n, ‖x‖ ≤ 1 → ‖G n (fun _ ↦ x)‖ ≤ M) → ‖G n‖ ≤ c * M) :
    (n : ℝ) ^ n / n.factorial ≤ c := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  have hbd : ∀ x : L1 n, ‖x‖ ≤ 1 → ‖G n (fun _ ↦ x)‖ ≤ n.factorial / (n : ℝ) ^ n := by
    intro x hx
    rw [G_diag, Real.norm_eq_abs, abs_mul, abs_of_pos hfac, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (abs_prod_le x hx) hfac.le
  have h1 : (1 : ℝ) ≤ ‖G n‖ := by
    have := (G n).le_opNorm fun i ↦ PiLp.single 1 i (1 : ℝ)
    rw [G_basis, norm_one] at this
    simpa [PiLp.norm_single] using this
  have h2 := h1.trans (hc _ hbd)
  rw [mul_div_assoc', le_div_iff₀ (by exact_mod_cast Nat.pow_self_pos)] at h2
  rwa [div_le_iff₀ hfac, ← one_mul ((n : ℝ) ^ n)]

theorem scottish_book_73 : type_of% ScottishBook73.scottish_book_73 :=
  fun _ ↦ ⟨mem_polarizationConstants, fun _ hc ↦ le_of_forall_G (hc _ ℝ (G _) G_symm)⟩

theorem scottish_book_73_normed : type_of% ScottishBook73.scottish_book_73.variants.normed :=
  fun _ ↦ ⟨fun _ _ _ _ _ _ F hF _ hM ↦ opNorm_le_of_forall_norm_apply_diag_le F hF hM,
    fun _ hc ↦ le_of_forall_G (hc _ ℝ (G _) G_symm)⟩

end Funktor.ScottishBook73
