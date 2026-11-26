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

public import Mathlib.Topology.Baire.BaireMeasurable
public import Mathlib.Topology.Algebra.Group.Pointwise

/-!
# Pettis' lemma

In a Baire topological group, if a set `A` has the Baire property and is not meagre, then
`A⁻¹ * A` is a neighbourhood of the identity.

## Main statements

* `Filter.EventuallyEq.nonempty_of_residual_of_not_isMeagre`: a set residually equal to a
  non-meagre set is nonempty.
* `Filter.EventuallyEq.nonempty_of_residual_of_isOpen`: in a Baire space, a set residually equal
  to a nonempty open set is nonempty.
* `BaireMeasurableSet.inv_mul_mem_nhds_one`: Pettis' lemma.
* `BaireMeasurableSet.neg_add_mem_nhds_zero`: the additive version.

## References

* B. J. Pettis, *On continuity and openness of homomorphisms in topological groups*,
  Ann. of Math. (2) 52 (1950), 293–308.
-/

@[expose] public section

open Filter Topology Set Pointwise

/- ### Residual equality and nonemptiness -/

/-- If `A` is residually equal to `O` and `A` is not meagre, then `O` is nonempty. -/
theorem Filter.EventuallyEq.nonempty_of_residual_of_not_isMeagre {X : Type*}
    [TopologicalSpace X] {A O : Set X} (h : A =ᵇ O) (hA : ¬ IsMeagre A) : O.Nonempty := by
  by_contra hO
  rw [Set.not_nonempty_iff_eq_empty] at hO
  subst hO
  exact hA (eventuallyEq_empty.1 h)

/-- In a Baire space, a set that is residually equal to a nonempty open set is nonempty. -/
theorem Filter.EventuallyEq.nonempty_of_residual_of_isOpen {X : Type*} [TopologicalSpace X]
    [BaireSpace X] {A U : Set X} (h : A =ᵇ U) (hU : IsOpen U) (hne : U.Nonempty) :
    A.Nonempty := by
  obtain ⟨y, hyU, hy⟩ := (dense_of_mem_residual h).inter_open_nonempty U hU hne
  have hy' : (y ∈ A) = (y ∈ U) := hy
  exact ⟨y, hy' ▸ hyU⟩

/- ### Pettis' lemma -/

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]

/-- **Pettis' lemma.** In a Baire topological group, if `A` has the Baire property and is not
meagre, then `A⁻¹ * A` is a neighbourhood of the identity. -/
@[to_additive /-- **Pettis' lemma** for additive groups: if `A` has the Baire property and is not
meagre, then `-A + A` is a neighbourhood of zero. -/]
theorem BaireMeasurableSet.inv_mul_mem_nhds_one {A : Set G} (hA : BaireMeasurableSet A)
    (hne : ¬ IsMeagre A) : A⁻¹ * A ∈ 𝓝 (1 : G) := by
  obtain ⟨O, hO, hAO⟩ := hA.residualEq_isOpen
  obtain ⟨x, hx⟩ := hAO.nonempty_of_residual_of_not_isMeagre hne
  have hc : Continuous fun g : G => x * g⁻¹ := by fun_prop
  refine mem_of_superset ((hO.preimage hc).mem_nhds (by simpa using hx)) ?_
  intro g hg
  have hB : {y | y * g⁻¹ ∈ A} =ᵇ {y | y * g⁻¹ ∈ O} :=
    hAO.comp_tendsto (Homeomorph.mulRight g⁻¹).residual_map_eq.le
  have hS : IsOpen (O ∩ {y | y * g⁻¹ ∈ O}) :=
    hO.inter (hO.preimage (by fun_prop : Continuous fun y : G => y * g⁻¹))
  obtain ⟨y, hy1, hy2⟩ := (hAO.inter hB).nonempty_of_residual_of_isOpen hS ⟨x, hx, hg⟩
  exact ⟨(y * g⁻¹)⁻¹, by simpa using hy2, y, hy1, by simp [mul_assoc]⟩
