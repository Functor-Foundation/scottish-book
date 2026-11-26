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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.Data.Fintype.Perm

/-!
# Polarization for symmetric multilinear maps

For a symmetric continuous `n`-linear map `F` between real normed spaces,
`Σ_{ε ∈ {±1}ⁿ} ε₁ ⋯ εₙ F(Σ εⱼ xⱼ, …, Σ εⱼ xⱼ) = 2ⁿ n! F(x₁, …, xₙ)`.
Expanding by multilinearity, the coefficient of `F(x ∘ f)` for `f : Fin n → Fin n` is
`Σ_ε Π εᵢ Π ε_{f i}`: it is `2ⁿ` for a permutation and `0` otherwise (flipping a sign outside the
range of `f` is an involution changing the sign of each term). As a consequence (R. S. Martin,
1932) a symmetric map bounded by `M` on the diagonal of the unit ball has norm at most
`nⁿ / n! · M`; the constant is optimal (Scottish Book, Problem 73).

## Main statements

* `ContinuousMultilinearMap.sum_boolSign_smul_apply_diag`: the polarization identity. It uses
  `ContinuousMultilinearMap.apply_sum_smul_diag` (expansion of `F` on the diagonal at a linear
  combination), `ContinuousMultilinearMap.sum_boolSign_mul_prod` (the coefficient of `F (x ∘ f)`)
  and `Fintype.sum_surjective_eq_sum_perm` (a sum over surjective self-maps of a finite type is a
  sum over permutations). The vanishing of the coefficient of a non-surjective map,
  `ContinuousMultilinearMap.sum_boolSign_mul_prod_eq_zero`, flips a sign outside the range:
  `ContinuousMultilinearMap.involutive_update_not` (flipping one coordinate is an involution),
  `ContinuousMultilinearMap.prod_boolSign_update_not` (it changes the sign of `Π εᵢ`) and
  `ContinuousMultilinearMap.sum_eq_zero_of_update_not_eq_neg` (a sum that changes sign under the
  flip vanishes).
* `ContinuousMultilinearMap.opNorm_le_of_forall_norm_apply_diag_le`: Martin's bound. It goes
  through `ContinuousMultilinearMap.opNorm_le_of_forall_norm_le_one` (a bound on the product of
  the unit balls bounds the operator norm, by rescaling with
  `ContinuousMultilinearMap.norm_apply_le_of_forall_norm_le_one`) and
  `ContinuousMultilinearMap.norm_apply_le_of_norm_le_one` (the bound on the unit ball),
  which uses `ContinuousMultilinearMap.nonneg_of_forall_norm_apply_diag_le` (the bound `M` is
  nonnegative), `ContinuousMultilinearMap.norm_sum_boolSign_smul_le` (a signed sum of `n` vectors
  of the unit ball has norm `≤ n`) and
  `ContinuousMultilinearMap.norm_sum_boolSign_smul_apply_diag_le` (the left side of the
  polarization identity is at most `2ⁿ M nⁿ`).
-/

@[expose] public section

open Finset in
/-- A product over the surjective self-maps of a finite type is a product over its
permutations. -/
@[to_additive /-- A sum over the surjective self-maps of a finite type is a sum over its
permutations. -/]
theorem Fintype.prod_surjective_eq_prod_perm {α M : Type*} [Fintype α] [DecidableEq α]
    [CommMonoid M] (g : (α → α) → M) :
    ∏ f with Function.Surjective f, g f = ∏ σ : Equiv.Perm α, g σ := by
  have hmap : univ.filter (fun f : α → α ↦ Function.Surjective f) =
      univ.map ⟨fun σ : Equiv.Perm α ↦ ⇑σ, DFunLike.coe_injective⟩ := by
    ext f
    simp only [mem_filter, mem_univ, true_and, mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun hs ↦ ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hs, hs⟩, rfl⟩,
      by rintro ⟨σ, rfl⟩; exact σ.surjective⟩
  rw [hmap, prod_map]
  rfl

namespace ContinuousMultilinearMap

open Finset

/-- The sign `1` or `-1` of a boolean. -/
def boolSign (b : Bool) : ℝ := if b then 1 else -1

lemma boolSign_mul_self (b : Bool) : boolSign b * boolSign b = 1 := by
  cases b <;> norm_num [boolSign]

lemma boolSign_not (b : Bool) : boolSign (!b) = -boolSign b := by cases b <;> norm_num [boolSign]

lemma norm_boolSign (b : Bool) : ‖boolSign b‖ = 1 := by cases b <;> norm_num [boolSign]

/-- The coefficient of a permutation in the polarization identity. -/
lemma sum_boolSign_mul_prod_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ∑ ε : Fin n → Bool, (∏ i, boolSign (ε i)) * ∏ i, boolSign (ε (σ i)) = 2 ^ n := by
  have h : ∀ ε : Fin n → Bool, (∏ i, boolSign (ε i)) * ∏ i, boolSign (ε (σ i)) = 1 := by
    intro ε
    rw [Equiv.prod_comp σ (fun i ↦ boolSign (ε i)), ← prod_mul_distrib]
    exact prod_eq_one fun i _ ↦ boolSign_mul_self _
  rw [sum_congr rfl fun ε _ ↦ h ε, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]
  simp

/-- Flipping one coordinate of a boolean function is an involution. -/
lemma involutive_update_not {α : Type*} [DecidableEq α] (j : α) :
    Function.Involutive fun ε : α → Bool ↦ Function.update ε j (!ε j) := by
  intro ε
  ext k
  by_cases hk : k = j
  · subst hk
    simp
  · simp [Function.update_of_ne hk]

/-- Flipping one coordinate of a boolean function changes the sign of the product of the signs. -/
lemma prod_boolSign_update_not {α : Type*} [Fintype α] [DecidableEq α] (ε : α → Bool) (j : α) :
    ∏ i, boolSign (Function.update ε j (!ε j) i) = -∏ i, boolSign (ε i) := by
  rw [Fintype.prod_eq_mul_prod_compl j, Fintype.prod_eq_mul_prod_compl j (fun i ↦ boolSign (ε i)),
    Function.update_self, boolSign_not, neg_mul]
  congr 2
  refine prod_congr rfl fun i hi ↦ ?_
  rw [Function.update_of_ne (by simpa using hi)]

/-- A sum over boolean functions vanishes if the summand changes sign when one coordinate is
flipped. -/
lemma sum_eq_zero_of_update_not_eq_neg {α : Type*} [DecidableEq α] [Fintype α] (j : α)
    (g : (α → Bool) → ℝ) (hg : ∀ ε, g (Function.update ε j (!ε j)) = -g ε) :
    ∑ ε, g ε = 0 := by
  have key := Equiv.sum_comp (involutive_update_not j).toPerm g
  simp only [Function.Involutive.coe_toPerm, hg, sum_neg_distrib] at key
  linarith

/-- The coefficient of a non-surjective map in the polarization identity vanishes. -/
lemma sum_boolSign_mul_prod_eq_zero {n : ℕ} (f : Fin n → Fin n) (hf : ¬ Function.Surjective f) :
    ∑ ε : Fin n → Bool, (∏ i, boolSign (ε i)) * ∏ i, boolSign (ε (f i)) = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, ∀ i, f i ≠ j := by
    by_contra h
    push Not at h
    exact hf fun k ↦ (h k).imp fun _ hi ↦ hi
  refine sum_eq_zero_of_update_not_eq_neg j _ fun ε ↦ ?_
  rw [prod_boolSign_update_not, neg_mul]
  congr 2
  exact prod_congr rfl fun i _ ↦ by rw [Function.update_of_ne (hj i)]

/-- The coefficient of `F (x ∘ f)` in the polarization identity: `2ⁿ` if `f` is surjective (that
is, a permutation) and `0` otherwise. -/
lemma sum_boolSign_mul_prod {n : ℕ} (f : Fin n → Fin n) :
    ∑ ε : Fin n → Bool, (∏ i, boolSign (ε i)) * ∏ i, boolSign (ε (f i)) =
      if Function.Surjective f then 2 ^ n else 0 := by
  split_ifs with hs
  · exact sum_boolSign_mul_prod_perm
      (Equiv.ofBijective f ⟨Finite.injective_iff_surjective.2 hs, hs⟩)
  · exact sum_boolSign_mul_prod_eq_zero f hs

variable {n : ℕ} {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Expansion of a multilinear map on the diagonal at a linear combination:
`F (Σ cⱼ xⱼ, …, Σ cⱼ xⱼ) = Σ_f (Π cₖ for k = f i) F (x ∘ f)`, the sum over all `f : ι → κ`. -/
lemma apply_sum_smul_diag {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : ContinuousMultilinearMap ℝ (fun _ : ι ↦ X) Y) (c : κ → ℝ) (x : κ → X) :
    F (fun _ ↦ ∑ j, c j • x j) = ∑ f : ι → κ, (∏ i, c (f i)) • F (x ∘ f) := by
  rw [F.map_sum]
  exact sum_congr rfl fun f _ ↦ F.map_smul_univ (fun i ↦ c (f i)) (fun i ↦ x (f i))

/-- The polarization identity for symmetric multilinear maps. -/
theorem sum_boolSign_smul_apply_diag (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) (x : Fin n → X) :
    ∑ ε : Fin n → Bool, (∏ i, boolSign (ε i)) • F (fun _ ↦ ∑ j, boolSign (ε j) • x j) =
      ((2 : ℝ) ^ n * n.factorial) • F x := by
  simp_rw [apply_sum_smul_diag, smul_sum, smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul, sum_boolSign_mul_prod, ite_smul, zero_smul]
  rw [← sum_filter, Fintype.sum_surjective_eq_sum_perm]
  simp_rw [hF]
  rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_comm]

/-- Homogeneity of the diagonal: a bound on the unit ball scales with `‖y‖ ^ n`. -/
lemma norm_apply_diag_le (hn : 1 ≤ n) (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) (y : X) :
    ‖F (fun _ ↦ y)‖ ≤ M * ‖y‖ ^ n := by
  by_cases hy : y = 0
  · subst hy
    rw [F.map_coord_zero ⟨0, hn⟩ rfl, norm_zero, norm_zero, zero_pow (by omega), mul_zero]
  · have hy' : 0 < ‖y‖ := norm_pos_iff.2 hy
    have hu : ‖‖y‖⁻¹ • y‖ ≤ 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hy'.ne']
    have hyu : (fun _ : Fin n ↦ y) = fun _ ↦ ‖y‖ • (‖y‖⁻¹ • y) := by
      funext
      rw [smul_inv_smul₀ hy'.ne']
    rw [hyu, F.map_smul_univ (fun _ ↦ ‖y‖) (fun _ ↦ ‖y‖⁻¹ • y), prod_const, card_univ,
      Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity), mul_comm]
    exact mul_le_mul_of_nonneg_right (hM _ hu) (by positivity)

/-- A bound `M` for `F` on the diagonal of the unit ball is nonnegative (for `n ≥ 1`). -/
lemma nonneg_of_forall_norm_apply_diag_le (hn : 1 ≤ n)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) : 0 ≤ M := by
  have := hM 0 (by simp)
  rwa [F.map_coord_zero ⟨0, hn⟩ rfl, norm_zero] at this

/-- A signed sum `Σ ±uⱼ` of `n` vectors of the unit ball has norm at most `n`. -/
lemma norm_sum_boolSign_smul_le (ε : Fin n → Bool) {u : Fin n → X} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ j, boolSign (ε j) • u j‖ ≤ n := by
  refine (norm_sum_le _ _).trans ?_
  calc ∑ j, ‖boolSign (ε j) • u j‖ ≤ ∑ _j : Fin n, (1 : ℝ) :=
        sum_le_sum fun j _ ↦ by rw [norm_smul, norm_boolSign, one_mul]; exact hu j
    _ = n := by simp

/-- If `F` is bounded by `M` on the diagonal of the unit ball, the left side of the polarization
identity at a point `u` of the unit ball has norm at most `2ⁿ · M · nⁿ`. -/
lemma norm_sum_boolSign_smul_apply_diag_le (hn : 1 ≤ n)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) {u : Fin n → X} (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖∑ ε : Fin n → Bool, (∏ i, boolSign (ε i)) • F (fun _ ↦ ∑ j, boolSign (ε j) • u j)‖ ≤
      2 ^ n * (M * (n : ℝ) ^ n) := by
  have h : ∀ ε : Fin n → Bool,
      ‖(∏ i, boolSign (ε i)) • F (fun _ ↦ ∑ j, boolSign (ε j) • u j)‖ ≤ M * (n : ℝ) ^ n := by
    intro ε
    rw [norm_smul, norm_prod, prod_eq_one fun i _ ↦ norm_boolSign _, one_mul]
    exact (norm_apply_diag_le hn F hM _).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_boolSign_smul_le ε hu) n)
      (nonneg_of_forall_norm_apply_diag_le hn F hM))
  refine (norm_sum_le _ _).trans ((sum_le_sum fun ε _ ↦ h ε).trans_eq ?_)
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Martin's bound on arguments in the unit ball. -/
lemma norm_apply_le_of_norm_le_one (hn : 1 ≤ n)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) (u : Fin n → X) (hu : ∀ i, ‖u i‖ ≤ 1) :
    ‖F u‖ ≤ (n : ℝ) ^ n / n.factorial * M := by
  have hpol := congrArg norm (sum_boolSign_smul_apply_diag F hF u)
  rw [norm_smul, Real.norm_of_nonneg (by positivity)] at hpol
  have hbound := norm_sum_boolSign_smul_apply_diag_le hn F hM hu
  rw [hpol] at hbound
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_mul_eq_mul_div, le_div_iff₀ hfac]
  nlinarith [norm_nonneg (F u), pow_pos (two_pos : (0 : ℝ) < 2) n]


/- ### Operator norm from the unit ball -/

section UnitBall

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)]

/-- If a continuous multilinear map is bounded by `C` on the product of the unit balls, then
`‖F m‖ ≤ C · Π ‖mᵢ‖` at every point `m` with nonzero coordinates. -/
lemma norm_apply_le_of_forall_norm_le_one (F : ContinuousMultilinearMap ℝ E Y) {C : ℝ}
    (hC : ∀ u : (i : ι) → E i, (∀ i, ‖u i‖ ≤ 1) → ‖F u‖ ≤ C) {m : (i : ι) → E i}
    (hm : ∀ i, m i ≠ 0) : ‖F m‖ ≤ C * ∏ i, ‖m i‖ := by
  have hpos : ∀ i, 0 < ‖m i‖ := fun i ↦ norm_pos_iff.2 (hm i)
  have hu : ∀ i, ‖‖m i‖⁻¹ • m i‖ ≤ 1 := fun i ↦ by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hpos i).ne']
  have hm' : m = fun i ↦ ‖m i‖ • (‖m i‖⁻¹ • m i) := by
    funext i
    rw [smul_inv_smul₀ (hpos i).ne']
  rw [hm', F.map_smul_univ, norm_smul, Real.norm_of_nonneg (prod_nonneg fun i _ ↦ (hpos i).le),
    ← hm', mul_comm]
  exact mul_le_mul_of_nonneg_right (hC _ hu) (prod_nonneg fun i _ ↦ (hpos i).le)

/-- A continuous multilinear map bounded by `C ≥ 0` on the product of the unit balls has
operator norm at most `C`. -/
lemma opNorm_le_of_forall_norm_le_one (F : ContinuousMultilinearMap ℝ E Y) {C : ℝ}
    (hC0 : 0 ≤ C) (hC : ∀ u : (i : ι) → E i, (∀ i, ‖u i‖ ≤ 1) → ‖F u‖ ≤ C) : ‖F‖ ≤ C := by
  refine F.opNorm_le_bound hC0 fun m ↦ ?_
  by_cases h0 : ∃ i, m i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [F.map_coord_zero i hi, norm_zero]
    positivity
  · push Not at h0
    exact norm_apply_le_of_forall_norm_le_one F hC h0

end UnitBall

/-- **Martin's bound**: a symmetric continuous `n`-linear map bounded by `M` on the diagonal of the
unit ball has norm at most `nⁿ / n! · M`. -/
theorem opNorm_le_of_forall_norm_apply_diag_le (hn : 1 ≤ n)
    (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y)
    (hF : ∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) {M : ℝ}
    (hM : ∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) : ‖F‖ ≤ (n : ℝ) ^ n / n.factorial * M := by
  have hM0 := nonneg_of_forall_norm_apply_diag_le hn F hM
  exact opNorm_le_of_forall_norm_le_one F (by positivity)
    (norm_apply_le_of_norm_le_one hn F hF hM)

end ContinuousMultilinearMap
