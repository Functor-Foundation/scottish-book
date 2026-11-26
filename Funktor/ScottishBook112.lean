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
import FormalConjectures.ScottishBook.«112»

/-!
# Scottish Book Problem 112: a class-preserving outer automorphism

Proof of `ScottishBook112.scottish_book_112` with an infinite group (a standard example, simpler to
check than the finite ones of Burnside and Wall): `G` is the group of permutations of `ℕ` with
finite support, and `φ` is conjugation by the involution `π` exchanging `2k` and `2k + 1`. For
`g ∈ G`, the permutation `σ` that exchanges `2k` and `2k + 1` only for the pairs meeting the
support of `g` has finite support and `σ g σ = π g π`, so `φ g` is conjugate to `g` in `G`. If
`φ` were conjugation by `h ∈ G`, then `h⁻¹ π` would commute with every transposition, hence
be the identity, and `π = h` would have finite support.
-/

open ScottishBook112

namespace Funktor.ScottishBook112

open Equiv Set

/-- Permutations of `ℕ` with finite support. -/
def FS : Subgroup (Perm ℕ) where
  carrier := {σ | {x | σ x ≠ x}.Finite}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    refine (ha.union hb).subset fun x hx ↦ ?_
    by_contra h
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at h
    exact hx (by simp [Perm.mul_apply, h.2, h.1])
  inv_mem' := by
    intro a ha
    exact ha.subset fun x hx h ↦ hx (Perm.inv_eq_iff_eq.2 h.symm)

/-- The involution exchanging `2k` and `2k + 1`. -/
def swapPair (n : ℕ) : ℕ := if n % 2 = 0 then n + 1 else n - 1

lemma swapPair_involutive : Function.Involutive swapPair := by
  intro n
  unfold swapPair
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · simp [h, Nat.add_mod]
  · have hn : 1 ≤ n := by omega
    have : (n - 1) % 2 = 0 := by omega
    simp [h, this]; omega

@[simp] lemma swapPair_swapPair (n : ℕ) : swapPair (swapPair n) = n := swapPair_involutive n

lemma swapPair_div (n : ℕ) : swapPair n / 2 = n / 2 := by
  unfold swapPair; split_ifs <;> omega

lemma swapPair_ne (n : ℕ) : swapPair n ≠ n := by
  unfold swapPair; split_ifs <;> omega

/-- `π` as a permutation. -/
def π : Perm ℕ := swapPair_involutive.toPerm _

lemma π_apply (n : ℕ) : π n = swapPair n := rfl

lemma π_inv : π⁻¹ = π := by
  ext n; rw [Perm.inv_eq_iff_eq]; exact (swapPair_involutive n).symm

/-- The partial pair exchange on a set `K` of pair indices. -/
def σK (K : Set ℕ) [DecidablePred (· ∈ K)] (n : ℕ) : ℕ := if n / 2 ∈ K then swapPair n else n

lemma σK_involutive (K : Set ℕ) [DecidablePred (· ∈ K)] : Function.Involutive (σK K) := by
  intro n
  unfold σK
  by_cases h : n / 2 ∈ K
  · rw [if_pos h, if_pos (by rwa [swapPair_div]), swapPair_involutive]
  · rw [if_neg h, if_neg h]

lemma conj_mem {g : Perm ℕ} (hg : g ∈ FS) : π * g * π⁻¹ ∈ FS := by
  have hfin : (π '' {y | g y ≠ y}).Finite := Set.Finite.image _ hg
  refine hfin.subset fun x hx ↦ ⟨π⁻¹ x, fun h ↦ hx ?_, by simp⟩
  show π (g (π⁻¹ x)) = x
  rw [h]; simp

/-- Conjugation by `π`, restricted to `FS`. -/
def φ : FS ≃* FS where
  toFun g := ⟨π * g * π⁻¹, conj_mem g.2⟩
  invFun g := ⟨π * g * π⁻¹, conj_mem g.2⟩
  left_inv g := by ext n; simp [π_inv, Perm.mul_apply, π_apply]
  right_inv g := by ext n; simp [π_inv, Perm.mul_apply, π_apply]
  map_mul' a b := by ext n; simp [Perm.mul_apply, π_inv, π_apply]

lemma isConj_φ (g : FS) : IsConj (φ g) g := by
  classical
  set S := {y | (g : Perm ℕ) y ≠ y}
  have hS : S.Finite := g.2
  set K : Set ℕ := (· / 2) '' S
  let σ : Perm ℕ := (σK_involutive K).toPerm _
  have hσ_fin : σ ∈ FS := by
    have : {x | σ x ≠ x} ⊆ (· / 2) ⁻¹' K := by
      intro x hx
      by_contra h
      exact hx (if_neg h)
    refine Set.Finite.subset ?_ this
    refine Set.Finite.subset
      ((hS.image (· / 2)).biUnion fun k _ ↦ (Set.finite_Icc (2 * k) (2 * k + 1)))
      fun x hx ↦ mem_biUnion (x := x / 2) hx (by constructor <;> omega)
  have hσinv : σ⁻¹ = σ := by
    ext n; rw [Perm.inv_eq_iff_eq]; exact (σK_involutive K n).symm
  -- `σ g σ = π g π`
  have key : σ * (g : Perm ℕ) * σ⁻¹ = π * g * π⁻¹ := by
    ext x
    rw [hσinv, π_inv]
    simp only [Perm.mul_apply]
    show σK K ((g : Perm ℕ) (σK K x)) = swapPair ((g : Perm ℕ) (swapPair x))
    by_cases hx : x / 2 ∈ K
    · have h1 : σK K x = swapPair x := if_pos hx
      rw [h1]
      by_cases hg : (g : Perm ℕ) (swapPair x) = swapPair x
      · rw [hg, σK, if_pos (by rwa [swapPair_div])]
      · have hmem : (g : Perm ℕ) (swapPair x) ∈ S := by
          intro h
          exact hg ((g : Perm ℕ).injective h)
        exact if_pos ⟨_, hmem, rfl⟩
    · have h1 : σK K x = x := if_neg hx
      have hxS : x ∉ S := fun h ↦ hx ⟨x, h, rfl⟩
      have hpxS : swapPair x ∉ S := fun h ↦ hx ⟨_, h, swapPair_div x⟩
      simp only [S, mem_ofPred_eq, not_not] at hxS hpxS
      rw [h1, hxS, hpxS, swapPair_involutive, σK, if_neg hx]
  refine ((isConj_iff).2 ⟨⟨σ, hσ_fin⟩, ?_⟩).symm
  ext n
  have := congrArg (fun p : Perm ℕ ↦ p n) key
  simpa [φ] using this

lemma swap_mem (a b : ℕ) : swap a b ∈ FS :=
  (Set.toFinite ({a, b} : Set ℕ)).subset fun x hx ↦ by
    by_contra h
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at h
    exact hx (swap_apply_of_ne_of_ne h.1 h.2)

/-- Scottish Book Problem 112 (Schreier): the negative answer. -/
theorem scottish_book_112 :
    ¬ ∀ (G : Type) [Group G] (φ : G ≃* G), (∀ g, IsConj (φ g) g) → ∃ h : G, φ = MulAut.conj h := by
  intro H
  obtain ⟨h, hh⟩ := H FS φ isConj_φ
  set τ : Perm ℕ := (h : Perm ℕ)⁻¹ * π
  -- `τ` commutes with every transposition
  have hcomm : ∀ a b : ℕ, swap (τ a) (τ b) = swap a b := by
    intro a b
    have h1 := congrArg (fun f : FS ≃* FS ↦ ((f ⟨swap a b, swap_mem a b⟩ : FS) : Perm ℕ)) hh
    simp only [φ, MulEquiv.coe_mk, Equiv.coe_fn_mk, MulAut.conj_apply, Subgroup.coe_mul,
      Subgroup.coe_inv] at h1
    rw [swap_apply_apply]
    simp only [τ]
    calc (h : Perm ℕ)⁻¹ * π * swap a b * ((h : Perm ℕ)⁻¹ * π)⁻¹
        = (h : Perm ℕ)⁻¹ * (π * swap a b * π⁻¹) * h := by group
      _ = (h : Perm ℕ)⁻¹ * ((h : Perm ℕ) * swap a b * (h : Perm ℕ)⁻¹) * h := by rw [h1]
      _ = swap a b := by group
  have hfix : ∀ a, τ a = a := by
    intro a
    have hmem : ∀ b, b ≠ a → τ a = a ∨ τ a = b := by
      intro b hb
      have := congrArg (fun p : Perm ℕ ↦ p (τ a)) (hcomm a b)
      simp only [swap_apply_left] at this
      by_contra hne
      push Not at hne
      rw [swap_apply_of_ne_of_ne hne.1 hne.2] at this
      exact hb (τ.injective this)
    rcases hmem (a + 1) (by omega) with h1 | h1
    · exact h1
    rcases hmem (a + 2) (by omega) with h2 | h2
    · exact h2
    · omega
  have hπ : π = h := by
    have : (h : Perm ℕ)⁻¹ * π = 1 := by ext a; exact hfix a
    calc π = (h : Perm ℕ) * ((h : Perm ℕ)⁻¹ * π) := by group
      _ = h := by rw [this, mul_one]
  have hfin : {x | π x ≠ x}.Finite := hπ ▸ h.2
  exact Set.infinite_univ (α := ℕ) (hfin.subset fun x _ ↦ swapPair_ne x)

end Funktor.ScottishBook112
