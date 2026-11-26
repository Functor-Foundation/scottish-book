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
import Funktor.Open.P45.ThreeExample
import Mathlib.GroupTheory.Solvable
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Scottish Book Problem 45 for nilpotent-by-countable groups: the hypotheses can be satisfied

The variants `nilpotent_by_countable`, `nilpotent_by_countable_borel`,
`nilpotent_by_countable_baire_restricted` and `nilpotent_by_countable_baire_continuum` of
Problem 45 concern complete metric groups with a nilpotent normal subgroup of countable index. For
separable groups they follow from the separable case of the problem and for nilpotent groups from
the nilpotent case, so the new content is about groups that are neither.

This file shows that such groups exist: for an uncountable discrete abelian group `A` and a finite
group `F` that is not nilpotent, the product `(ℕ → A) × F` is a complete metric group, it is not
discrete, not separable and not nilpotent, and the kernel of the second projection is a nilpotent
(in fact abelian) normal subgroup of countable (in fact finite) index. The theorem `exists_example`
states the existence of a group with these properties; its witness has `A` the additive group of
the reals with the discrete topology (`DiscreteReal`) and `F` the symmetric group on five letters.

This witness has small open normal subgroups, so for `n = 3` it is also covered by the variants
`three_borel`, `three_baire_restricted` and `three_baire_continuum`: this particular witness lies
beyond the earlier cases only for `n ≥ 4`. A witness without small open normal subgroups (the group
of the maps `x ↦ ±x + a` of a non-separable Banach space), which lies beyond the earlier cases
for `n = 3` as well, is in the file `NilpotentByCountableExample2.lean`.

Not reviewed by a human.
-/

namespace Funktor.Open.P45.NilpotentByCountableExample

open Set Topology TopologicalSpace

attribute [local instance] PiNat.metricSpace

section General

variable (X F : Type*) [CommGroup X] [Group F]

/-- The kernel of the second projection of `X × F` is nilpotent when `X` is abelian. -/
theorem isNilpotent_ker_snd : Group.IsNilpotent (MonoidHom.snd X F).ker := by
  refine Subgroup.isNilpotent_of_ker_le_center
    ((MonoidHom.fst X F).comp (MonoidHom.snd X F).ker.subtype) ?_
  rintro ⟨⟨x, f⟩, hx⟩ h
  rw [MonoidHom.mem_ker] at hx h
  simp only [MonoidHom.coe_snd] at hx
  simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply, MonoidHom.coe_fst]
    at h
  subst hx h
  exact one_mem _

/-- The kernel of the second projection of `X × F` has countable index when `F` is countable. -/
theorem countable_quotient_ker_snd [Countable F] : Countable ((X × F) ⧸ (MonoidHom.snd X F).ker) :=
  (QuotientGroup.quotientKerEquivRange (MonoidHom.snd X F)).injective.countable

/-- `X × F` is not nilpotent when `F` is not. -/
theorem not_isNilpotent_prod (hF : ¬ Group.IsNilpotent F) : ¬ Group.IsNilpotent (X × F) := fun _ =>
  hF (Group.nilpotent_of_surjective (MonoidHom.snd X F) fun f => ⟨(1, f), rfl⟩)

omit [CommGroup X] in
/-- `X × F` is not discrete when `X` is not. -/
theorem not_discreteTopology_prod [TopologicalSpace X] [TopologicalSpace F]
    (hX : ¬ DiscreteTopology X) : ¬ DiscreteTopology (X × F) := fun _ =>
  hX (discreteTopology_iff_isOpen_singleton.2 fun x => by
    have h := (isOpen_discrete ({(x, 1)} : Set (X × F))).preimage
      (Continuous.prodMk_left (1 : F))
    have e : (fun y : X => (y, (1 : F))) ⁻¹' {(x, 1)} = {x} := by
      ext y
      simp
    rwa [e] at h)

end General

/-- The group of sequences in a nontrivial discrete group is not discrete. -/
theorem not_discreteTopology_pi (A : Type*) [Group A] [Nontrivial A] [TopologicalSpace A]
    [DiscreteTopology A] : ¬ DiscreteTopology (ℕ → A) := fun _ => by
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hO : ({1} : Set (ℕ → A)) ∈ 𝓝 (1 : ℕ → A) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨_, ⟨x, m, rfl⟩, h1, hsub⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ => A)).mem_nhds_iff.1 hO
  have hy : Function.update (1 : ℕ → A) m a ∈ PiNat.cylinder x m := by
    rw [PiNat.mem_cylinder_iff] at h1 ⊢
    intro i hi
    rw [Function.update_of_ne hi.ne]
    exact h1 i hi
  have := congrFun (hsub hy) m
  rw [Function.update_self] at this
  exact ha this

/-- The additive group of the reals, written multiplicatively, as a type without a topology (it is
given the discrete topology below). -/
def DiscreteReal : Type := Multiplicative ℝ

noncomputable instance : CommGroup DiscreteReal := inferInstanceAs (CommGroup (Multiplicative ℝ))

instance : Uncountable DiscreteReal := inferInstanceAs (Uncountable ℝ)

instance : TopologicalSpace DiscreteReal := ⊥

instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

/-- There is a complete metric group with a nilpotent normal subgroup of countable index which is
neither separable nor nilpotent (and not discrete). The witness is the product of the group of
sequences in the discrete group of the reals with the symmetric group on five letters, with the
kernel of the second projection (abelian, of index `120`; this is not part of the statement). So
the hypotheses of `scottish_book_45.variants.nilpotent_by_countable` and of its Borel and Baire
property versions are satisfied by a group to which neither the separable nor the nilpotent case
of Problem 45 applies. For `n = 3` this witness is covered by the variants for groups with small
open normal subgroups. -/
theorem exists_example : ∃ (K : Type) (_ : Group K) (_ : MetricSpace K) (_ : IsTopologicalGroup K)
    (_ : CompleteSpace K) (N : Subgroup K), N.Normal ∧ Group.IsNilpotent N ∧ Countable (K ⧸ N) ∧
      ¬ SeparableSpace K ∧ ¬ Group.IsNilpotent K ∧ ¬ DiscreteTopology K := by
  let F : Type := Equiv.Perm (Fin 5)
  let _ : TopologicalSpace F := ⊥
  have : DiscreteTopology F := ⟨rfl⟩
  let _ : MetricSpace F := TopologicalSpace.metrizableSpaceMetric F
  have : CompleteSpace (ℕ → DiscreteReal) := PiNat.completeSpace
  have hF : ¬ Group.IsNilpotent F := fun _ => Equiv.Perm.not_isSolvable_fin_5 inferInstance
  have hsep : ¬ SeparableSpace ((ℕ → DiscreteReal) × F) := fun h =>
    ThreeExample.not_separableSpace DiscreteReal
      ((Prod.fst_surjective (α := ℕ → DiscreteReal) (β := F)).denseRange.separableSpace
        continuous_fst)
  exact ⟨(ℕ → DiscreteReal) × F, inferInstance, inferInstance, inferInstance, inferInstance,
    (MonoidHom.snd (ℕ → DiscreteReal) F).ker, inferInstance, isNilpotent_ker_snd _ _,
    countable_quotient_ker_snd _ _, hsep, not_isNilpotent_prod _ _ hF,
    not_discreteTopology_prod _ _ (not_discreteTopology_pi DiscreteReal)⟩

end Funktor.Open.P45.NilpotentByCountableExample
