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
import FormalConjectures.ScottishBook.«47»
import FormalConjecturesForMathlib.Combinatorics.BackAndForth

/-!
# Scottish Book Problem 47: every permutation of `ℕ × ℕ` is a product of axial permutations

Proof of `ScottishBook47.scottish_book_47` (Nosarzewska proved it with five factors; we use six,
by our own argument).

* `BackAndForth.exists_bijective_labelling` (library): if every class of a partition `p` meets
  every class of a partition `q` of a countable set, there is a labelling `col` that is a
  bijection onto `ℕ` on every class of `p` and on every class of `q`.
* `three_axial`: if every row meets every set `τ⁻¹(row)`, then `τ` is a product of three axial
  permutations: with `col` for the partitions by `x.1` and by `(τ x).1`, the maps
  `x ↦ (x.1, col x)` and `x ↦ ((τ x).1, col x)` are bijections and
  `τ = (τ φ₂⁻¹) (φ₂ φ₁⁻¹) φ₁` with a row-, a column- and a row-preserving factor.
* `BackAndForth.exists_spread_labelling` (library): a labelling `d` such that every row and every
  set `σ⁻¹(row)` meets every label (greedy construction); a permutation `ρ` with
  `(ρ x).1 = d x` then makes both `ρ` and `σ ρ⁻¹` satisfy the hypothesis of `three_axial`.
-/

open ScottishBook47 BackAndForth

namespace Funktor.ScottishBook47

open Finset

section Main

/-- If every row meets every set `τ⁻¹(row)`, then `τ` is a product of three axial permutations. -/
theorem three_axial (τ : Equiv.Perm (ℕ × ℕ)) (h : ∀ a b, ∃ x : ℕ × ℕ, x.1 = a ∧ (τ x).1 = b) :
    ∃ l : List (Equiv.Perm (ℕ × ℕ)), (∀ σ ∈ l, IsAxial σ) ∧ l.prod = τ := by
  obtain ⟨col, h1, h2⟩ := exists_bijective_labelling (Nat.pairEquiv.symm : ℕ → ℕ × ℕ)
    Nat.pairEquiv.symm.surjective Prod.fst (fun x ↦ (τ x).1) h
  have hb1 : Function.Bijective fun x : ℕ × ℕ ↦ (x.1, col x) := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨a, c⟩ ↦ ?_⟩
    · rw [Prod.mk.injEq] at hxy
      exact (h1 x.1 (col x)).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · obtain ⟨x, ⟨hxa, hxc⟩, -⟩ := h1 a c
      exact ⟨x, show (x.1, col x) = (a, c) by rw [hxa, hxc]⟩
  have hb2 : Function.Bijective fun x : ℕ × ℕ ↦ ((τ x).1, col x) := by
    refine ⟨fun x y hxy ↦ ?_, fun ⟨a, c⟩ ↦ ?_⟩
    · rw [Prod.mk.injEq] at hxy
      exact (h2 (τ x).1 (col x)).unique ⟨rfl, rfl⟩ ⟨hxy.1.symm, hxy.2.symm⟩
    · obtain ⟨x, ⟨hxa, hxc⟩, -⟩ := h2 a c
      exact ⟨x, show ((τ x).1, col x) = (a, c) by rw [hxa, hxc]⟩
  set E₁ : Equiv.Perm (ℕ × ℕ) := Equiv.ofBijective _ hb1 with hE₁
  set E₂ : Equiv.Perm (ℕ × ℕ) := Equiv.ofBijective _ hb2 with hE₂
  have e1 : ∀ x, E₁ x = (x.1, col x) := fun x ↦ rfl
  have e2 : ∀ x, E₂ x = ((τ x).1, col x) := fun x ↦ rfl
  refine ⟨[τ * E₂⁻¹, E₂ * E₁⁻¹, E₁], ?_, ?_⟩
  · intro σ hσ
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hσ
    rcases hσ with rfl | rfl | rfl
    · left
      intro y
      rw [Equiv.Perm.mul_apply]
      calc (τ (E₂⁻¹ y)).1 = (E₂ (E₂⁻¹ y)).1 := by rw [e2]
        _ = y.1 := by simp
    · right
      intro y
      rw [Equiv.Perm.mul_apply]
      calc (E₂ (E₁⁻¹ y)).2 = col (E₁⁻¹ y) := by rw [e2]
        _ = (E₁ (E₁⁻¹ y)).2 := by rw [e1]
        _ = y.2 := by simp
    · left
      intro y
      rw [e1]
  · simp [mul_assoc]

theorem scottish_book_47 : type_of% ScottishBook47.scottish_book_47 := by
  intro σ
  have hrows : ∀ a, {x : ℕ × ℕ | x.1 = a}.Infinite := fun a ↦
    Set.infinite_of_injective_forall_mem (f := fun c : ℕ ↦ (a, c))
      (fun c c' h ↦ (Prod.mk.inj h).2) (fun c ↦ rfl)
  have hQ : ∀ b, {x : ℕ × ℕ | (σ x).1 = b}.Infinite := fun b ↦
    Set.infinite_of_injective_forall_mem (f := fun c : ℕ ↦ σ⁻¹ (b, c))
      (fun c c' h ↦ (Prod.mk.inj (σ⁻¹.injective h)).2) (fun c ↦ by simp)
  obtain ⟨d, hd1, hd2⟩ := exists_spread_labelling (Nat.pairEquiv.symm : ℕ → ℕ × ℕ)
    Nat.pairEquiv.symm.surjective Prod.fst (fun x ↦ (σ x).1) hrows hQ
  -- the fibres of `d` are countably infinite
  have hfib : ∀ r, Nonempty ({x : ℕ × ℕ // d x = r} ≃ ℕ) := by
    intro r
    have hinf : Infinite {x : ℕ × ℕ // d x = r} := by
      choose g hg1 hg2 using fun a ↦ hd1 a r
      refine Infinite.of_injective (fun a ↦ (⟨g a, hg2 a⟩ : {x // d x = r})) fun a a' h ↦ ?_
      have h' : g a = g a' := congrArg Subtype.val h
      rw [← hg1 a, ← hg1 a', h']
    obtain ⟨hden⟩ := nonempty_denumerable {x : ℕ × ℕ // d x = r}
    exact ⟨Denumerable.eqv _⟩
  set ρ : Equiv.Perm (ℕ × ℕ) := ((Equiv.sigmaFiberEquiv d).symm.trans
    (Equiv.sigmaCongrRight fun r ↦ (hfib r).some)).trans (Equiv.sigmaEquivProd ℕ ℕ) with hρdef
  have hρ : ∀ x, (ρ x).1 = d x := fun x ↦ rfl
  obtain ⟨l₁, hl₁, hp₁⟩ := three_axial ρ fun a b ↦ by
    obtain ⟨x, hx1, hx2⟩ := hd1 a b
    exact ⟨x, hx1, by rw [hρ, hx2]⟩
  obtain ⟨l₂, hl₂, hp₂⟩ := three_axial (σ * ρ⁻¹) fun a b ↦ by
    obtain ⟨x, hx1, hx2⟩ := hd2 b a
    refine ⟨ρ x, by rw [hρ, hx2], ?_⟩
    show (σ (ρ.symm (ρ x))).1 = b
    rw [Equiv.symm_apply_apply, hx1]
  refine ⟨l₂ ++ l₁, fun τ hτ ↦ ?_, ?_⟩
  · rcases List.mem_append.1 hτ with h | h
    exacts [hl₂ τ h, hl₁ τ h]
  · rw [List.prod_append, hp₂, hp₁, inv_mul_cancel_right]

end Main

end Funktor.ScottishBook47
