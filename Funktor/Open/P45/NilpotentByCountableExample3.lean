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
import Funktor.Open.P45.NilpotentByCountableExample2
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Analysis.Real.Cardinality

/-!
# Scottish Book Problem 45 for nilpotent-by-countable groups: a witness of cardinality continuum

The witness of `NilpotentByCountableExample2.exists_example` is the group `Dih X` of the maps
`x ↦ ±x + a` of `X = ℓ^∞(ℝ)`, which has more than continuum many elements (this is not
formalized), so it is not an example for
`scottish_book_45.variants.nilpotent_by_countable_baire_continuum`. Here `X` is the space `ℓ^∞(ℕ)`
of the bounded real sequences: it is a non-separable Banach space (the indicators of the sets of
natural numbers are at mutual distance at least one) with continuum many elements (formalized: at
most continuum many, `mk_lp_le`), so `Dih X` has at most continuum many elements (`mk_dih_le`) and
all the other properties of the earlier witness.

So the hypotheses on the group in all four variants `nilpotent_by_countable`,
`nilpotent_by_countable_borel`, `nilpotent_by_countable_baire_restricted` and
`nilpotent_by_countable_baire_continuum` of Problem 45 are satisfied by a group to which none of
the following applies: the separable case, the nilpotent case, and the case of small open normal
subgroups.

Not reviewed by a human.
-/

namespace Funktor.Open.P45.NilpotentByCountableExample3

open Set Topology TopologicalSpace Funktor.Open.P45.NilpotentByCountableExample2

/-- The indicator of a set of natural numbers, as a bounded real sequence. -/
noncomputable def ind (S : Set ℕ) : lp (fun _ : ℕ => ℝ) ⊤ :=
  ⟨S.indicator fun _ => (1 : ℝ), by
    refine memℓp_infty ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ S <;> simp [hi]⟩

theorem ind_apply_of_mem {S : Set ℕ} {i : ℕ} (hi : i ∈ S) : ind S i = 1 :=
  Set.indicator_of_mem (f := fun _ => (1 : ℝ)) hi

theorem ind_apply_of_notMem {S : Set ℕ} {i : ℕ} (hi : i ∉ S) : ind S i = 0 :=
  Set.indicator_of_notMem (f := fun _ => (1 : ℝ)) hi

/-- The indicators of two different sets of natural numbers are at distance at least one. -/
theorem one_le_dist_ind {S T : Set ℕ} (h : S ≠ T) : 1 ≤ dist (ind S) (ind T) := by
  obtain ⟨i, hi⟩ : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
    by_contra hc
    exact h (Set.ext fun i => not_not.1 (not_exists.1 hc i))
  rw [dist_eq_norm]
  have hn := lp.norm_apply_le_norm (E := fun _ : ℕ => ℝ) ENNReal.top_ne_zero (ind S - ind T) i
  rw [lp.coeFn_sub, Pi.sub_apply] at hn
  by_cases hS : i ∈ S
  · have hT : i ∉ T := fun hT => hi ⟨fun _ => hT, fun _ => hS⟩
    rwa [ind_apply_of_mem hS, ind_apply_of_notMem hT, sub_zero, norm_one] at hn
  · have hT : i ∈ T := by
      by_contra hT
      exact hi ⟨fun h => absurd h hS, fun h => absurd h hT⟩
    rwa [ind_apply_of_notMem hS, ind_apply_of_mem hT, zero_sub, norm_neg, norm_one] at hn

/-- The space of the bounded real sequences with the supremum norm is not separable. -/
theorem not_separableSpace_lp : ¬ SeparableSpace (lp (fun _ : ℕ => ℝ) ⊤) := by
  intro _
  have hc : Countable (Set ℕ) := Pairwise.countable_of_isOpen_disjoint
    (s := fun S : Set ℕ => Metric.ball (ind S) (1 / 2))
    (fun S T hST => by
      refine Metric.ball_disjoint_ball ?_
      have := one_le_dist_ind hST
      linarith)
    (fun _ => Metric.isOpen_ball) (fun _ => ⟨_, Metric.mem_ball_self (by norm_num)⟩)
  have h1 : Cardinal.mk (Set ℕ) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [Cardinal.mk_set, Cardinal.mk_nat] at h1
  exact absurd (Cardinal.cantor Cardinal.aleph0) (not_lt.2 h1)

/-- The space of the bounded real sequences has at most continuum many elements. -/
theorem mk_lp_le : Cardinal.mk (lp (fun _ : ℕ => ℝ) ⊤) ≤ Cardinal.continuum := by
  have h := Cardinal.mk_le_of_injective
    (f := fun x : lp (fun _ : ℕ => ℝ) ⊤ => ((x : ∀ _ : ℕ, ℝ))) fun x y hxy => Subtype.ext hxy
  refine h.trans (le_of_eq ?_)
  rw [Cardinal.mk_pi]
  simp [Cardinal.mk_real, Cardinal.continuum_power_aleph0]

/-- `Dih X` has at most continuum many elements when `X` has. -/
theorem mk_dih_le {X : Type} (hX : Cardinal.mk X ≤ Cardinal.continuum) :
    Cardinal.mk (Dih X) ≤ Cardinal.continuum := by
  have h : Cardinal.mk (Dih X) = Cardinal.mk X * Cardinal.mk ℤˣ := Cardinal.mk_prod X ℤˣ |>.trans
    (by simp)
  rw [h]
  calc Cardinal.mk X * Cardinal.mk ℤˣ ≤ Cardinal.continuum * Cardinal.continuum :=
        mul_le_mul' hX (Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum)
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

/-- There is a complete metric group with at most continuum many elements and with a nilpotent
normal subgroup of countable index which is neither separable nor nilpotent and in which some
neighbourhood of the identity contains no open normal subgroup (the statement records only this,
the negation of the hypothesis of the variants `three_…`; the proof shows that this neighbourhood
contains no open subgroup at all, `Dih.exists_nhds_one_forall_subgroup`).
The witness is the group of the maps `x ↦ ±x + a` of the Banach space of the bounded real
sequences, with the subgroup of translations (abelian, of index two; this is not part of the
statement). So the hypotheses on the group in
`scottish_book_45.variants.nilpotent_by_countable_baire_continuum` (and in the other three variants
`nilpotent_by_countable…`) are satisfied by a group to which neither the separable case, nor the
nilpotent case, nor the case of small open normal subgroups of Problem 45 applies. -/
theorem exists_example : ∃ (K : Type) (_ : Group K) (_ : MetricSpace K) (_ : IsTopologicalGroup K)
    (_ : CompleteSpace K) (N : Subgroup K), Cardinal.mk K ≤ Cardinal.continuum ∧ N.Normal ∧
      Group.IsNilpotent N ∧ Countable (K ⧸ N) ∧ ¬ SeparableSpace K ∧ ¬ Group.IsNilpotent K ∧
      ¬ ∀ O ∈ nhds (1 : K), ∃ M : Subgroup K, M.Normal ∧ IsOpen (M : Set K) ∧ (M : Set K) ⊆ O := by
  let X : Type := lp (fun _ : ℕ => ℝ) ⊤
  have hne : ind (univ : Set ℕ) ≠ 0 := fun h => by
    have := congrArg (fun f : lp (fun _ : ℕ => ℝ) ⊤ => f 0) h
    simp [ind_apply_of_mem (mem_univ 0)] at this
  have : Nontrivial X := ⟨⟨_, _, hne⟩⟩
  have h2 : ∀ a : X, a + a = 0 → a = 0 := fun a ha => by
    rw [← two_smul ℝ a] at ha
    exact (smul_eq_zero.1 ha).resolve_left two_ne_zero
  have hb : ind (univ : Set ℕ) + ind (univ : Set ℕ) ≠ 0 := fun h => hne (h2 _ h)
  refine ⟨Dih X, inferInstance, inferInstance, inferInstance, inferInstance,
    (Dih.signHom (X := X)).ker, mk_dih_le mk_lp_le, inferInstance, Dih.isNilpotent_ker_signHom,
    Dih.countable_quotient_ker_signHom, Dih.not_separableSpace not_separableSpace_lp,
    Dih.not_isNilpotent hb h2, fun h => ?_⟩
  obtain ⟨O, hO, hOM⟩ := Dih.exists_nhds_one_forall_subgroup (X := X)
  obtain ⟨M, -, hM, hMO⟩ := h O hO
  exact hOM M hM hMO

end Funktor.Open.P45.NilpotentByCountableExample3
