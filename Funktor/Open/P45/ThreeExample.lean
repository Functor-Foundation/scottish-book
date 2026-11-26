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
import FormalConjectures.ScottishBook.«45»

/-!
# Scottish Book Problem 45 for three homomorphisms: the hypotheses can be satisfied

The variants `three_baire_restricted`, `three_borel` and `three_baire_continuum` of Problem 45
concern complete metric groups in which every neighbourhood of the identity contains an open normal
subgroup. For separable groups they follow from the separable case of the problem and for nilpotent
groups from the nilpotent case, so the new content is about groups that are neither (and that have
no nilpotent normal subgroup of countable index, the case `nilpotent_by_countable…`; this file does
not prove that the examples below lie outside that last case).

This file shows that such groups exist: for a discrete group `Γ` the group `ℕ → Γ` of sequences,
with the metric `PiNat.metricSpace` (which induces the product topology), is a complete metric
group with small open normal subgroups; it is not separable if `Γ` is uncountable and not nilpotent
if `Γ` is not. For `Γ = Equiv.Perm ℝ` both happen (`exists_example`).

The group `ℕ → Equiv.Perm ℝ` has more than continuum many elements (this is not formalized), so it
is not an example for `three_baire_continuum`, which asks for at most continuum many elements. For
`Γ = Equiv.Perm ℕ` the group `ℕ → Γ` has at most continuum many elements and the same properties
(`exists_example_continuum`).

Not reviewed by a human.
-/

namespace Funktor.Open.P45.ThreeExample

open Set Topology TopologicalSpace

attribute [local instance] PiNat.metricSpace

section General

variable (Γ : Type*) [Group Γ]

/-- The sequences that are trivial in the first `m` coordinates. -/
def initialKer (m : ℕ) : Subgroup (ℕ → Γ) where
  carrier := PiNat.cylinder 1 m
  one_mem' := PiNat.self_mem_cylinder _ _
  mul_mem' := by
    intro x y hx hy
    rw [PiNat.mem_cylinder_iff] at *
    intro i hi
    simp [hx i hi, hy i hi]
  inv_mem' := by
    intro x hx
    rw [PiNat.mem_cylinder_iff] at *
    intro i hi
    simp [hx i hi]

theorem mem_initialKer {m : ℕ} {x : ℕ → Γ} : x ∈ initialKer Γ m ↔ ∀ i < m, x i = 1 :=
  PiNat.mem_cylinder_iff

instance initialKer_normal (m : ℕ) : (initialKer Γ m).Normal :=
  ⟨fun x hx g => by
    rw [mem_initialKer] at *
    intro i hi
    simp [hx i hi]⟩

variable [TopologicalSpace Γ] [DiscreteTopology Γ]

theorem isOpen_initialKer (m : ℕ) : IsOpen (initialKer Γ m : Set (ℕ → Γ)) :=
  PiNat.isOpen_cylinder _ _ _

/-- In the group of sequences in a discrete group every neighbourhood of the identity contains an
open normal subgroup. -/
theorem small_open_normal : ∀ O ∈ 𝓝 (1 : ℕ → Γ), ∃ N : Subgroup (ℕ → Γ),
    N.Normal ∧ IsOpen (N : Set (ℕ → Γ)) ∧ (N : Set (ℕ → Γ)) ⊆ O := by
  intro O hO
  obtain ⟨_, ⟨x, m, rfl⟩, h1, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => Γ)).mem_nhds_iff.1 hO
  have h : PiNat.cylinder x m = PiNat.cylinder (1 : ℕ → Γ) m :=
    (PiNat.mem_cylinder_iff_eq.1 h1).symm
  exact ⟨initialKer Γ m, inferInstance, isOpen_initialKer Γ m, fun y hy => hsub (h ▸ hy)⟩

omit [Group Γ] in
/-- The group of sequences in an uncountable discrete group is not separable. -/
theorem not_separableSpace [Uncountable Γ] : ¬ SeparableSpace (ℕ → Γ) := by
  intro h
  have hsurj : Function.Surjective fun x : ℕ → Γ => x 0 := fun k => ⟨fun _ => k, rfl⟩
  have hs : SeparableSpace Γ := hsurj.denseRange.separableSpace (continuous_apply (0 : ℕ))
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense Γ
  rw [dense_discrete.1 hsd] at hsc
  exact not_countable (countable_univ_iff.1 hsc)

omit [TopologicalSpace Γ] [DiscreteTopology Γ] in
/-- The group of sequences in a group that is not nilpotent is not nilpotent. -/
theorem not_isNilpotent (hΓ : ¬ Group.IsNilpotent Γ) : ¬ Group.IsNilpotent (ℕ → Γ) := fun _ =>
  hΓ (Group.nilpotent_of_surjective (Pi.evalMonoidHom (fun _ : ℕ => Γ) 0)
    fun k => ⟨fun _ => k, rfl⟩)

end General

/-- There is a complete metric group in which every neighbourhood of the identity contains an open
normal subgroup and which is neither separable nor nilpotent: the group of sequences of
permutations of `ℝ`, the group of permutations being discrete. So the hypotheses on the group in
`scottish_book_45.variants.three_baire_restricted` and `three_borel` are satisfied by a group to
which neither the separable nor the nilpotent case of Problem 45 applies. The statement does not
say whether the group has a nilpotent normal subgroup of countable index (the case
`nilpotent_by_countable…`). -/
theorem exists_example : ∃ (K : Type) (_ : Group K) (_ : MetricSpace K) (_ : IsTopologicalGroup K)
    (_ : CompleteSpace K),
    (∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O) ∧
      ¬ SeparableSpace K ∧ ¬ Group.IsNilpotent K := by
  let _ : TopologicalSpace (Equiv.Perm ℝ) := ⊥
  have : DiscreteTopology (Equiv.Perm ℝ) := ⟨rfl⟩
  have hinj : Function.Injective fun x : ℝ => Equiv.addLeft x := fun x y h => by
    have := congrArg (fun e : Equiv.Perm ℝ => e 0) h
    simpa using this
  have : Uncountable (Equiv.Perm ℝ) := hinj.uncountable
  have hnil : ¬ Group.IsNilpotent (Equiv.Perm ℝ) := fun _ =>
    Equiv.Perm.not_isSolvable ℝ (by rw [Cardinal.mk_real]; exact (Cardinal.nat_lt_continuum 5).le)
      inferInstance
  exact ⟨ℕ → Equiv.Perm ℝ, inferInstance, inferInstance, inferInstance, PiNat.completeSpace,
    small_open_normal _, not_separableSpace _, not_isNilpotent _ hnil⟩

/-- There is a complete metric group with at most continuum many elements in which every
neighbourhood of the identity contains an open normal subgroup and which is neither separable nor
nilpotent: the group of sequences of permutations of `ℕ`, the group of permutations being discrete.
So the hypotheses on the group in `scottish_book_45.variants.three_baire_continuum` (and in the
other two variants `three_…`) are satisfied by a group to which neither the separable nor the
nilpotent case of Problem 45 applies. The statement does not say whether the group has a nilpotent
normal subgroup of countable index (the case `nilpotent_by_countable…`). -/
theorem exists_example_continuum : ∃ (K : Type) (_ : Group K) (_ : MetricSpace K)
    (_ : IsTopologicalGroup K) (_ : CompleteSpace K), Cardinal.mk K ≤ Cardinal.continuum ∧
    (∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O) ∧
      ¬ SeparableSpace K ∧ ¬ Group.IsNilpotent K := by
  let _ : TopologicalSpace (Equiv.Perm ℕ) := ⊥
  have : DiscreteTopology (Equiv.Perm ℕ) := ⟨rfl⟩
  have hmk : Cardinal.mk (Equiv.Perm ℕ) = Cardinal.continuum := by
    rw [Cardinal.mk_perm_eq_two_power, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  have : Uncountable (Equiv.Perm ℕ) := by
    rw [← Cardinal.aleph0_lt_mk_iff, hmk]
    exact Cardinal.aleph0_lt_continuum
  have hnil : ¬ Group.IsNilpotent (Equiv.Perm ℕ) := fun _ =>
    Equiv.Perm.not_isSolvable ℕ
      (by rw [Cardinal.mk_nat]; exact (Cardinal.natCast_lt_aleph0 (n := 5)).le) inferInstance
  have hcard : Cardinal.mk (ℕ → Equiv.Perm ℕ) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_pi]
    simp [hmk, Cardinal.continuum_power_aleph0]
  exact ⟨ℕ → Equiv.Perm ℕ, inferInstance, inferInstance, inferInstance, PiNat.completeSpace, hcard,
    small_open_normal _, not_separableSpace _, not_isNilpotent _ hnil⟩

end Funktor.Open.P45.ThreeExample
