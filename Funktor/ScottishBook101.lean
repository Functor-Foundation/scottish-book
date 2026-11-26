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
import FormalConjectures.ScottishBook.«101»

/-!
# Scottish Book Problem 101: a proper infinitely transitive group

Proof of `ScottishBook101.scottish_book_101`. Let `piecewiseMonoSubgroup` be the group of
permutations `σ` of `ℕ` which are increasing on each fibre of some map `p : ℕ → ℕ` with finite
range (a finite partition); this is Ehrenfeucht's group (Mauldin 2015, p. 186). It is a subgroup, and it is infinitely transitive: given infinite coinfinite `A`, `B`, map `A`
increasingly onto `B` and `Aᶜ` increasingly onto `Bᶜ`. It is proper: the involution reversing each
block `[m², m² + 2m] = [m², (m + 1)² − 1]` is decreasing on `2m + 1` points, so it cannot be increasing on the fibres
of a map with fewer than `2m + 1` values.
-/

open ScottishBook101

namespace Funktor.ScottishBook101

open Set

/-- `σ` is increasing on every fibre of some `p : ℕ → ℕ` with finite range. -/
def PiecewiseMono (σ : Equiv.Perm ℕ) : Prop :=
  ∃ p : ℕ → ℕ, (range p).Finite ∧ ∀ x y, p x = p y → x < y → σ x < σ y

/-- Piecewise increasing permutations (finitely many pieces). -/
def piecewiseMonoSubgroup : Subgroup (Equiv.Perm ℕ) where
  carrier := {σ | PiecewiseMono σ}
  one_mem' := ⟨fun _ ↦ 0, finite_range_const, fun _ _ _ h ↦ h⟩
  mul_mem' := by
    rintro σ τ ⟨p, hp, hσ⟩ ⟨q, hq, hτ⟩
    refine ⟨fun x ↦ Nat.pair (q x) (p (τ x)),
      ((hq.prod hp).image fun z ↦ Nat.pair z.1 z.2).subset <|
      range_subset_iff.2 fun x ↦ ⟨(q x, p (τ x)), ⟨mem_range_self _, mem_range_self _⟩, rfl⟩,
      fun x y hxy hlt ↦ ?_⟩
    obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 hxy
    exact hσ _ _ h2 (hτ _ _ h1 hlt)
  inv_mem' := by
    rintro σ ⟨p, hp, hσ⟩
    refine ⟨fun x ↦ p (σ⁻¹ x), hp.subset (range_comp_subset_range _ _), fun x y hxy hlt ↦ ?_⟩
    by_contra! h
    obtain h | h := h.lt_or_eq
    · exact hlt.asymm (by simpa using hσ _ _ hxy.symm h)
    · exact hlt.ne (σ⁻¹.injective h.symm)

theorem isInfinitelyTransitive_piecewiseMonoSubgroup :
    IsInfinitelyTransitive piecewiseMonoSubgroup := by
  intro A B hA hAc hB hBc
  classical
  have := hA.to_subtype; have := hAc.to_subtype
  have := hB.to_subtype; have := hBc.to_subtype
  let eA : A ≃o B := (Nat.Subtype.orderIsoOfNat A).symm.trans (Nat.Subtype.orderIsoOfNat B)
  let eC : (Aᶜ : Set ℕ) ≃o (Bᶜ : Set ℕ) :=
    (Nat.Subtype.orderIsoOfNat (Aᶜ : Set ℕ)).symm.trans (Nat.Subtype.orderIsoOfNat (Bᶜ : Set ℕ))
  let f : Equiv.Perm ℕ := ((Equiv.Set.sumCompl A).symm.trans
    (Equiv.sumCongr eA.toEquiv eC.toEquiv)).trans (Equiv.Set.sumCompl B)
  have hfA : ∀ x (hx : x ∈ A), f x = eA ⟨x, hx⟩ := by
    intro x hx
    simp [f, Equiv.Set.sumCompl_symm_apply_of_mem hx]
  have hfC : ∀ x (hx : x ∉ A), f x = eC ⟨x, hx⟩ := by
    intro x hx
    simp [f, Equiv.Set.sumCompl_symm_apply_of_notMem hx]
  refine ⟨f, ⟨fun x ↦ if x ∈ A then 0 else 1, ?_, ?_⟩, ?_⟩
  · refine (finite_singleton 0 |>.insert 1).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : x ∈ A <;> simp [hx]
  · intro x y hxy hlt
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;>
      simp only [hx, hy, if_true, if_false, zero_ne_one, one_ne_zero] at hxy
    · rw [hfA x hx, hfA y hy]
      exact eA.strictMono (show (⟨x, hx⟩ : A) < ⟨y, hy⟩ from hlt)
    · rw [hfC x hx, hfC y hy]
      exact eC.strictMono (show (⟨x, hx⟩ : (Aᶜ : Set ℕ)) < ⟨y, hy⟩ from hlt)
  · ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hfA x hx]
      exact (eA ⟨x, hx⟩).2
    · intro hb
      refine ⟨eA.symm ⟨b, hb⟩, (eA.symm ⟨b, hb⟩).2, ?_⟩
      rw [hfA _ (eA.symm ⟨b, hb⟩).2]
      simp

/-- Reversal of each block `[s², s² + 2s]`, where `s = ⌊√x⌋`. -/
def rev (x : ℕ) : ℕ := 2 * Nat.sqrt x ^ 2 + 2 * Nat.sqrt x - x

lemma sqrt_eq_of_mem_block {m x : ℕ} (h1 : m ^ 2 ≤ x) (h2 : x ≤ m ^ 2 + 2 * m) :
    Nat.sqrt x = m :=
  (Nat.eq_sqrt'.2 ⟨h1, by nlinarith⟩).symm

lemma rev_of_block {m x : ℕ} (h1 : m ^ 2 ≤ x) (h2 : x ≤ m ^ 2 + 2 * m) :
    rev x = 2 * m ^ 2 + 2 * m - x := by
  rw [rev, sqrt_eq_of_mem_block h1 h2]

lemma mem_block_sqrt (x : ℕ) : Nat.sqrt x ^ 2 ≤ x ∧ x ≤ Nat.sqrt x ^ 2 + 2 * Nat.sqrt x :=
  ⟨Nat.sqrt_le' x, by have := Nat.sqrt_le_add x; rw [sq]; omega⟩

lemma rev_rev : Function.Involutive rev := by
  intro x
  obtain ⟨h1, h2⟩ := mem_block_sqrt x
  set m := Nat.sqrt x
  have e1 : rev x = 2 * m ^ 2 + 2 * m - x := rev_of_block h1 h2
  rw [e1, rev_of_block (m := m) (by omega) (by omega)]
  omega

/-- The block reversal as a permutation. -/
def revPerm : Equiv.Perm ℕ := Function.Involutive.toPerm rev rev_rev

theorem revPerm_notMem_piecewiseMonoSubgroup : revPerm ∉ piecewiseMonoSubgroup := by
  rintro ⟨p, hp, hσ⟩
  set m := hp.toFinset.card
  obtain ⟨x, hx, y, hy, hne, hxy⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.Icc (m ^ 2) (m ^ 2 + 2 * m)) (t := hp.toFinset) (f := p)
    (by simp; omega) (fun z _ ↦ by simp)
  rw [Finset.mem_Icc] at hx hy
  have key : ∀ a b, m ^ 2 ≤ a → a ≤ m ^ 2 + 2 * m → m ^ 2 ≤ b → b ≤ m ^ 2 + 2 * m →
      p a = p b → a < b → False := by
    intro a b ha1 ha2 hb1 hb2 hab hlt
    have := hσ a b hab hlt
    change rev a < rev b at this
    rw [rev_of_block ha1 ha2, rev_of_block hb1 hb2] at this
    omega
  rcases lt_or_gt_of_ne hne with h | h
  · exact key x y hx.1 hx.2 hy.1 hy.2 hxy h
  · exact key y x hy.1 hy.2 hx.1 hx.2 hxy.symm h

/-- Scottish Book Problem 101 (Ulam): the negative answer. -/
theorem scottish_book_101 :
    ¬ ∀ U : Subgroup (Equiv.Perm ℕ), IsInfinitelyTransitive U → U = ⊤ := by
  intro H
  have h := H piecewiseMonoSubgroup isInfinitelyTransitive_piecewiseMonoSubgroup
  exact revPerm_notMem_piecewiseMonoSubgroup (h ▸ Subgroup.mem_top _)

/-- An injective code of subsets of `ℕ` by infinite coinfinite sets: `S ↦ 2S ∪ (4ℕ + 1)`. -/
def code (S : Set ℕ) : Set ℕ := (2 * ·) '' S ∪ range (fun n ↦ 4 * n + 1)

lemma preimage_code (S : Set ℕ) : (2 * ·) ⁻¹' code S = S := by
  ext n
  simp only [code, mem_preimage, mem_union, mem_image, mem_range, Nat.mul_left_cancel_iff two_pos,
    exists_eq_right]
  exact or_iff_left fun ⟨k, hk⟩ ↦ by omega

lemma code_injective : Function.Injective code := fun S T h ↦ by
  rw [← preimage_code S, h, preimage_code]

lemma code_infinite (S : Set ℕ) : (code S).Infinite :=
  (infinite_range_of_injective (fun a b h ↦ by simpa using h)).mono subset_union_right

lemma code_compl_infinite (S : Set ℕ) : (code S)ᶜ.Infinite := by
  refine (infinite_range_of_injective (f := fun n ↦ 4 * n + 3)
    (fun a b h ↦ by simpa using h)).mono ?_
  rintro _ ⟨n, rfl⟩
  simp only [code, mem_compl_iff, mem_union, mem_image, mem_range, not_or,
    not_exists, not_and]
  exact ⟨fun m _ ↦ by omega, fun k ↦ by omega⟩

/-- Variant: an infinitely transitive group has the cardinality of the continuum, since every
code `code S` is the image of `code ∅` under some element. -/
theorem scottish_book_101.variants.card (U : Subgroup (Equiv.Perm ℕ))
    (hU : IsInfinitelyTransitive U) : Cardinal.mk U = Cardinal.continuum := by
  refine le_antisymm ?_ ?_
  · calc Cardinal.mk U ≤ Cardinal.mk (Equiv.Perm ℕ) := Cardinal.mk_subtype_le _
      _ = Cardinal.continuum := by
        rw [Cardinal.mk_perm_eq_two_power, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  · choose g hg hgS using fun S : Set ℕ ↦ hU _ _ (code_infinite ∅) (code_compl_infinite ∅)
      (code_infinite S) (code_compl_infinite S)
    have hinj : Function.Injective fun S ↦ (⟨g S, hg S⟩ : U) := fun S T h ↦
      code_injective <| by rw [← hgS S, ← hgS T, show g S = g T from congrArg Subtype.val h]
    simpa [Cardinal.mk_set] using Cardinal.mk_le_of_injective hinj

/-- Every permutation moving finitely many points is piecewise increasing, so
`piecewiseMonoSubgroup` is a proper dense subgroup of `S∞`. -/
theorem mem_piecewiseMonoSubgroup_of_finite {σ : Equiv.Perm ℕ} (hσ : {x | σ x ≠ x}.Finite) :
    σ ∈ piecewiseMonoSubgroup := by
  classical
  refine ⟨fun x ↦ if σ x = x then 0 else x + 1, ?_, ?_⟩
  · refine ((hσ.image (· + 1)).insert 0).subset ?_
    rintro _ ⟨x, rfl⟩
    by_cases hx : σ x = x <;> simp [hx]
  · intro x y hxy hlt
    by_cases hx : σ x = x <;> by_cases hy : σ y = y <;> simp only [hx, hy, if_true, if_false]
      at hxy <;> omega

end Funktor.ScottishBook101
