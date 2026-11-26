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

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Logic.Denumerable

/-!
# Every permutation is a product of two involutions

For an arbitrary type `α` (no finiteness assumption) and `σ : Equiv.Perm α`, we write each cycle
of `σ` as `ZMod n` (with `ZMod 0 = ℤ` for infinite cycles) via `MulAction.orbitZPowersEquiv`, on
which `σ` acts as `c ↦ c + 1`. The reflections `c ↦ -c` and `c ↦ 1 - c` are involutions whose
product is `σ`.

## Main statements

* `Equiv.Perm.exists_involutive_mul`: `σ = i * j` with `i`, `j` involutions that preserve every
  cycle of `σ`;
* `Equiv.Perm.exists_involutive_mul_of_fixed`: the same, with `i` and `j` fixing every fixed point
  of `σ`;
* `Equiv.Perm.isConj_of_involutive`: two involutions of a linearly ordered type with
  equinumerous fixed-point sets and equinumerous sets of two-element cycles are conjugate;
* `Equiv.Perm.isConj_of_involutive_of_infinite`: the countable case with infinitely many
  fixed points and infinitely many two-element cycles.
-/

@[expose] public section

open MulAction Subgroup

namespace Equiv.Perm

variable {α : Type*}

/-- Reflection `y ↦ σ^(k - c) b` inside the `σ`-orbit of `b`, where `y = σ^c b`. -/
noncomputable def orbitReflect (σ : Perm α) (b : α) (k : ℤ) (x : orbit (zpowers σ) b) :
    orbit (zpowers σ) b :=
  (orbitZPowersEquiv σ b).symm ((k : ZMod _) - orbitZPowersEquiv σ b x)

lemma orbitReflect_orbitReflect (σ : Perm α) (b : α) (k : ℤ) (x : orbit (zpowers σ) b) :
    orbitReflect σ b k (orbitReflect σ b k x) = x := by
  simp [orbitReflect]

lemma coe_orbitZPowersEquiv_symm_intCast (σ : Perm α) (b : α) (k : ℤ) :
    (((orbitZPowersEquiv σ b).symm (k : ZMod _) : orbit (zpowers σ) b) : α) = (σ ^ k) b := by
  rw [orbitZPowersEquiv_symm_apply']
  simp
  rfl

lemma orbitReflect_one_zero (σ : Perm α) (b : α) (x : orbit (zpowers σ) b) :
    ((orbitReflect σ b 1 (orbitReflect σ b 0 x) : orbit (zpowers σ) b) : α) = σ x := by
  obtain ⟨c, rfl⟩ : ∃ c : ℤ, x = (orbitZPowersEquiv σ b).symm (c : ZMod _) :=
    ⟨(orbitZPowersEquiv σ b x).cast, by rw [ZMod.intCast_zmod_cast, Equiv.symm_apply_apply]⟩
  simp only [orbitReflect, Equiv.apply_symm_apply, Int.cast_one, Int.cast_zero, zero_sub,
    sub_neg_eq_add]
  rw [← Int.cast_one, ← Int.cast_add, coe_orbitZPowersEquiv_symm_intCast,
    coe_orbitZPowersEquiv_symm_intCast, zpow_add, zpow_one,
    Perm.mul_apply]

lemma orbitReflect_congr (σ : Perm α) {b b' : α} (e : b = b') (k : ℤ) (x : α)
    (hx : x ∈ orbit (zpowers σ) b) (hx' : x ∈ orbit (zpowers σ) b') :
    (orbitReflect σ b k ⟨x, hx⟩ : α) = orbitReflect σ b' k ⟨x, hx'⟩ := by
  subst e; rfl

/-- A chosen point of the `σ`-orbit of `x`, constant along orbits. -/
noncomputable def orbitRep (σ : Perm α) (x : α) : α :=
  (Quotient.mk (orbitRel (zpowers σ) α) x).out

lemma mem_orbit_orbitRep (σ : Perm α) (x : α) : x ∈ orbit (zpowers σ) (orbitRep σ x) :=
  mem_orbit_symm.1 (orbitRel_apply.1 (Quotient.exact (Quotient.out_eq _)))

lemma orbitRep_eq_of_mem {σ : Perm α} {x y : α} (h : y ∈ orbit (zpowers σ) x) :
    orbitRep σ y = orbitRep σ x :=
  congrArg Quotient.out (Quotient.sound (orbitRel_apply.2 h))

/-- The reflection `σ^c b ↦ σ^(k - c) b` on every orbit (`b` the chosen point). -/
noncomputable def orbitReflectAll (σ : Perm α) (k : ℤ) (x : α) : α :=
  orbitReflect σ (orbitRep σ x) k ⟨x, mem_orbit_orbitRep σ x⟩

lemma orbitReflectAll_mem_orbit (σ : Perm α) (k : ℤ) (x : α) :
    orbitReflectAll σ k x ∈ orbit (zpowers σ) x := by
  have h := (orbitReflect σ (orbitRep σ x) k ⟨x, mem_orbit_orbitRep σ x⟩).2
  have e := orbit_eq_iff.2 (mem_orbit_symm.1 (mem_orbit_orbitRep σ x))
  exact e ▸ h

lemma orbitReflectAll_def' (σ : Perm α) (k : ℤ) (x y : α) (hy : y ∈ orbit (zpowers σ) x) :
    orbitReflectAll σ k y =
      orbitReflect σ (orbitRep σ x) k ⟨y, orbitRep_eq_of_mem hy ▸ mem_orbit_orbitRep σ y⟩ :=
  orbitReflect_congr σ (orbitRep_eq_of_mem hy) k y _ _

lemma orbitReflectAll_involutive (σ : Perm α) (k : ℤ) :
    Function.Involutive (orbitReflectAll σ k) := by
  intro x
  rw [orbitReflectAll_def' σ k x _ (orbitReflectAll_mem_orbit σ k x)]
  exact congrArg Subtype.val
    (orbitReflect_orbitReflect σ (orbitRep σ x) k ⟨x, mem_orbit_orbitRep σ x⟩)

lemma orbitReflectAll_one_zero (σ : Perm α) (x : α) :
    orbitReflectAll σ 1 (orbitReflectAll σ 0 x) = σ x := by
  rw [orbitReflectAll_def' σ 1 x _ (orbitReflectAll_mem_orbit σ 0 x)]
  exact orbitReflect_one_zero σ (orbitRep σ x) ⟨x, mem_orbit_orbitRep σ x⟩

/-- Every permutation is a product of two involutions, each of which preserves every cycle of the
permutation (so in particular fixes its fixed points). -/
theorem exists_involutive_mul (σ : Perm α) :
    ∃ i j : Perm α, Function.Involutive i ∧ Function.Involutive j ∧ σ = i * j ∧
      ∀ x, σ.SameCycle x (i x) ∧ σ.SameCycle x (j x) := by
  refine ⟨(orbitReflectAll_involutive σ 1).toPerm _, (orbitReflectAll_involutive σ 0).toPerm _,
    orbitReflectAll_involutive σ 1, orbitReflectAll_involutive σ 0, ?_, fun x => ⟨?_, ?_⟩⟩
  · ext x; exact (orbitReflectAll_one_zero σ x).symm
  all_goals
    obtain ⟨⟨g, n, rfl⟩, hg⟩ := orbitReflectAll_mem_orbit σ _ x
    exact ⟨n, hg⟩

/-- The two involutions fix every fixed point of the permutation. -/
theorem exists_involutive_mul_of_fixed (σ : Perm α) :
    ∃ i j : Perm α, Function.Involutive i ∧ Function.Involutive j ∧ σ = i * j ∧
      ∀ x, σ x = x → i x = x ∧ j x = x := by
  obtain ⟨i, j, hi, hj, h, hc⟩ := exists_involutive_mul σ
  exact ⟨i, j, hi, hj, h, fun x hx =>
    ⟨((hc x).1.eq_of_left hx).symm, ((hc x).2.eq_of_left hx).symm⟩⟩

section Conjugacy

variable [LinearOrder α]

/-- Decomposition of `α` along an involution `i`: fixed points, and the two-element cycles
`{x, i x}` labelled by their smaller element and a bit telling which of the two points we are. -/
noncomputable def involutionDecomp (i : Perm α) (hi : Function.Involutive i) :
    α ≃ {x // i x = x} ⊕ ({x // x < i x} × Bool) where
  toFun x :=
    if h : i x = x then .inl ⟨x, h⟩
    else if h' : x < i x then .inr (⟨x, h'⟩, false)
    else .inr (⟨i x, by
      rw [hi x]; exact lt_of_le_of_ne (not_lt.1 h') h⟩, true)
  invFun
    | .inl y => y
    | .inr (r, false) => r
    | .inr (r, true) => i r
  left_inv x := by
    by_cases h : i x = x
    · simp [h]
    · by_cases h' : x < i x
      · simp [h, h']
      · simp [h, h', hi x]
  right_inv := by
    rintro (⟨y, hy⟩ | ⟨⟨r, hr⟩, _ | _⟩)
    · simp [hy]
    · simp [hr.ne', hr]
    · have h1 : r ≠ i r := hr.ne
      have h2 : ¬ i r < r := not_lt.2 hr.le
      simp [h1, h2, hi r]

lemma involutionDecomp_apply_inv (i : Perm α) (hi : Function.Involutive i) (x : α) :
    involutionDecomp i hi (i x) =
      Sum.map id (Prod.map id not) (involutionDecomp i hi x) := by
  by_cases h : i x = x
  · simp [involutionDecomp, h]
  · by_cases h' : x < i x
    · have h1 : x ≠ i x := h'.ne
      have h2 : ¬ i x < x := not_lt.2 h'.le
      simp [involutionDecomp, h, h', h1, h2, hi x]
    · have h1 : x ≠ i x := Ne.symm h
      have h2 : i x < x := lt_of_le_of_ne (not_lt.1 h') h
      simp [involutionDecomp, h, h', h1, h2, hi x]

/-- Two involutions of a linearly ordered type with equinumerous fixed-point sets and equinumerous
sets of two-element cycles are conjugate. -/
theorem isConj_of_involutive {i j : Perm α} (hi : Function.Involutive i)
    (hj : Function.Involutive j) (eF : {x // i x = x} ≃ {x // j x = x})
    (eR : {x // x < i x} ≃ {x // x < j x}) : IsConj i j := by
  let h : Perm α := (involutionDecomp i hi).trans
    ((Equiv.sumCongr eF (Equiv.prodCongr eR (Equiv.refl Bool))).trans
      (involutionDecomp j hj).symm)
  refine isConj_iff.2 ⟨h, ?_⟩
  rw [mul_inv_eq_iff_eq_mul]
  ext x
  simp only [Perm.mul_apply, h, Equiv.trans_apply, involutionDecomp_apply_inv]
  rw [Equiv.symm_apply_eq, involutionDecomp_apply_inv, Equiv.apply_symm_apply]
  rcases involutionDecomp i hi x with y | ⟨r, b⟩ <;> rfl

/-- Two involutions of a countable linearly ordered type, each with infinitely many fixed points
and infinitely many two-element cycles, are conjugate. -/
theorem isConj_of_involutive_of_infinite [Countable α] {i j : Perm α}
    (hi : Function.Involutive i) (hj : Function.Involutive j)
    (hFi : {x | i x = x}.Infinite) (hFj : {x | j x = x}.Infinite)
    (hRi : {x | x < i x}.Infinite) (hRj : {x | x < j x}.Infinite) :
    IsConj i j := by
  have := hFi.to_subtype; have := hFj.to_subtype; have := hRi.to_subtype; have := hRj.to_subtype
  exact isConj_of_involutive hi hj (nonempty_equiv_of_countable (α := {x | i x = x})
    (β := {x | j x = x})).some (nonempty_equiv_of_countable (α := {x | x < i x})
    (β := {x | x < j x})).some

end Conjugacy

end Equiv.Perm
