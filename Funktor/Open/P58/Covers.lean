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
import Funktor.Open.P58.Small

/-!
# The covering relations of the two chains (towards Scottish Book Problem 58)

For consecutive spaces `X ≼ Y` of the long chain `AA ≼ AA ⊕ G4 ≼ AA ⊕ G5 ≼ AA ⊕ H1 ≼ AA ⊕ H3` and
of the short chain `AA ≼ (Σ G2) ⊕ H3 ≼ AA ⊕ H3` we show that every subspace `S` of `Y` that
contains a copy of `X` either embeds in `X` or contains a copy of `Y`: `cover_AA_G4`,
`cover_G4_G5`, `cover_G5_H1`, `cover_H1_H3`, `cover_AA_B`, `cover_B_C`.

The pattern is always the same: `S` is the sum of its traces on the two summands; the trace on the
cone either misses the top point (then it is small), or is a cone over its blocks, and then either
infinitely many blocks are large (and the trace contains a copy of the whole cone) or almost all
blocks are small (and the trace embeds in the smaller space).
-/

namespace Funktor.Open.P58

open Set Filter Topology

/-! ### Absorption into `AA` -/

theorem T0_emb_G2 : T0 ≼ G2 := emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ T0))

theorem Ww_emb_G3 : Ww ≼ G3 := emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ Ww))

theorem G2_emb_AA : G2 ≼ AA := emb_sigma_nat_self.trans emb_inl

theorem G3_emb_AA : G3 ≼ AA := emb_sigma_nat_self.trans emb_inr

theorem AA_sum_AA : AA ⊕ AA ≼ AA :=
  (Emb.of_homeomorph (Homeomorph.sumSumSumComm _ _ _ _)).trans
    (Emb.sum sigma_nat_sum_self sigma_nat_sum_self)

section absorb

variable {X Y P : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace P]

/-- Two spaces that embed in `AA` embed there as a sum. -/
theorem AA_absorb (h₁ : X ≼ AA) (h₂ : Y ≼ AA) : X ⊕ Y ≼ AA := (Emb.sum h₁ h₂).trans AA_sum_AA

/-- A space that embeds in `AA` is absorbed by `AA ⊕ P`. -/
theorem AA_sum_absorb (h₁ : X ≼ AA) (h₂ : Y ≼ AA ⊕ P) : X ⊕ Y ≼ AA ⊕ P :=
  (Emb.sum h₁ h₂).trans ((Emb.of_homeomorph (Homeomorph.sumAssoc AA AA P).symm).trans
    (Emb.sum AA_sum_AA (Emb.refl P)))

end absorb

theorem omega_T0_emb_AA : (Σ _ : ℕ, T0) ≼ AA := (Emb.sigma fun _ ↦ T0_emb_G2).trans emb_inl

theorem omega_Ww_emb_AA : (Σ _ : ℕ, Ww) ≼ AA := (Emb.sigma fun _ ↦ Ww_emb_G3).trans emb_inr

theorem omega_T0_Ww_emb_AA : (Σ _ : ℕ, T0 ⊕ Ww) ≼ AA :=
  sigma_nat_sum_emb.trans (Emb.sum (Emb.sigma fun _ ↦ T0_emb_G2) (Emb.sigma fun _ ↦ Ww_emb_G3))

/-! ### Countable families of `G2` and `G3` -/

theorem not_G2_emb_Ww : ¬ (G2 ≼ Ww) := by
  intro h
  obtain ⟨K, h⟩ := Cone.emb_Ww h
  exact not_Sg_emb_Nn (Cone.emb_of_fin_sigma (emb_sigma_nat_self.trans h))

theorem not_omega_G2_emb_G4 : ¬ ((Σ _ : ℕ, G2) ≼ G4) :=
  Cone.not_omega_emb_cone fun h ↦ (Cone.emb_sum h).elim Cone.not_emb_T0 not_G2_emb_Ww

theorem not_omega_G3_emb_G4 : ¬ ((Σ _ : ℕ, G3) ≼ G4) :=
  Cone.not_omega_emb_cone fun h ↦ (Cone.emb_sum h).elim Cone.not_emb_T0 not_G3_emb_Ww

theorem not_omega_G2_emb_G5 : ¬ ((Σ _ : ℕ, G2) ≼ G5) :=
  Cone.not_omega_emb_cone fun h ↦ not_G2_emb_Ww (Cone.emb_of_nat_sigma h)

theorem not_omega_G3_emb_G5 : ¬ ((Σ _ : ℕ, G3) ≼ G5) :=
  Cone.not_omega_emb_cone fun h ↦ not_G3_emb_Ww (Cone.emb_of_nat_sigma h)

theorem not_omega_Sg_emb_Sg : ¬ ((Σ _ : ℕ, Sg) ≼ Sg) := Cone.not_omega_emb_cone Cone.not_emb_finite

theorem not_T0_emb_Ww : ¬ (T0 ≼ Ww) := Cone.not_omega_emb_cone Cone.not_emb_Nn

theorem not_G2_emb_G1 : ¬ (G2 ≼ G1) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_Sg h
  · exact not_omega_Sg_emb_Sg (Cone.omega_emb_finite_sigma h).choose_spec

theorem not_G2_emb_G3 : ¬ (G2 ≼ G3) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact not_G2_emb_Ww h
  · exact not_T0_emb_Ww (Cone.omega_emb_finite_sigma h).choose_spec

theorem not_G5_emb_G1 : ¬ (G5 ≼ G1) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_Sg h
  · exact not_Ww_emb_Sg (Cone.emb_of_fin_sigma (emb_sigma_nat_self.trans h))

theorem not_omega_G2_emb_H1 : ¬ ((Σ _ : ℕ, G2) ≼ H1) :=
  Cone.not_omega_emb_cone fun h ↦ (Cone.emb_sum h).elim
    (fun h ↦ not_G2_emb_Ww (Cone.emb_of_nat_sigma h)) not_G2_emb_G1

theorem not_omega_G3_emb_H1 : ¬ ((Σ _ : ℕ, G3) ≼ H1) :=
  Cone.not_omega_emb_cone fun h ↦ (Cone.emb_sum h).elim
    (fun h ↦ not_G3_emb_Ww (Cone.emb_of_nat_sigma h)) not_G3_emb_G1

theorem not_omega_G2_emb_G3 : ¬ ((Σ _ : ℕ, G2) ≼ G3) := Cone.not_omega_emb_cone not_G2_emb_Ww

theorem not_omega_G2_emb_H3 : ¬ ((Σ _ : ℕ, G2) ≼ H3) := Cone.not_omega_emb_cone not_G2_emb_G3

theorem omega_G1_emb_AA : (Σ _ : ℕ, G1) ≼ AA := (Emb.sigma fun _ ↦ G1_emb_G3).trans emb_inr

theorem omega_blocks_H1_emb_AA : (Σ _ : ℕ, (Σ _ : ℕ, Ww) ⊕ G1) ≼ AA :=
  sigma_nat_sum_emb.trans (AA_absorb (sigma_nat_sigma_nat.trans omega_Ww_emb_AA) omega_G1_emb_AA)

theorem Ww_emb_G2 : Ww ≼ G2 :=
  SCone.emb_of_blocks fun _ ↦ Nn_emb_Sg.trans emb_sigma_nat_self

theorem G1_emb_G2 : G1 ≼ G2 := SCone.emb_of_blocks fun _ ↦ emb_sigma_nat_self

theorem omega_blocks_H1_emb_omega_G2 : (Σ _ : ℕ, (Σ _ : ℕ, Ww) ⊕ G1) ≼ Σ _ : ℕ, G2 :=
  (Emb.sigma fun _ ↦ sum_emb_sigma_nat (Emb.sigma fun _ ↦ Ww_emb_G2)
    (G1_emb_G2.trans emb_sigma_nat_self)).trans sigma_nat_sigma_nat

/-! ### The covers -/

/-- Nothing lies strictly between `AA` and `AA ⊕ G4`. -/
theorem cover_AA_G4 (S : Set (AA ⊕ G4)) (hS : AA ≼ S) : (S ≼ AA) ∨ (AA ⊕ G4 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set G4) ≼ AA) → S ≼ AA := fun h ↦
    (Emb.of_homeomorph e).trans (AA_absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set G4)
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases h1 : ∃ᶠ n in atTop, T0 ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set G4) n
    · by_cases h2 : ∃ᶠ n in atTop, Ww ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set G4) n
      · have hG : G4 ≼ (Sum.inr ⁻¹' S : Set G4) :=
          (SCone.cone_sum_emb_of_frequently h1 h2).trans (Emb.of_homeomorph e'.symm)
        have hA : AA ≼ (Sum.inl ⁻¹' S : Set AA) :=
          omega_sum_emb_left (hS.trans (Emb.of_homeomorph e))
            (fun h ↦ not_omega_G2_emb_G4 (h.trans (emb_subtype _)))
            (fun h ↦ not_omega_G3_emb_G4 (h.trans (emb_subtype _)))
        exact .inr ((Emb.sum hA hG).trans (Emb.of_homeomorph e.symm))
      · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
          (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set G4) n) (V := T0 ⊕ Ww) (W := T0)
          (fun n ↦ emb_subtype _) (by
            filter_upwards [not_frequently.mp h2] with n hn
            exact ⟨1, (subset_T0_Ww_of_not_Ww _ hn).trans emb_fin_one⟩)
        exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans (AA_absorb
          ((fin_sigma_emb_nat_sigma J).trans omega_T0_Ww_emb_AA) G2_emb_AA)))
    · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set G4) n) (V := T0 ⊕ Ww) (W := Ww)
        (fun n ↦ emb_subtype _) (by
          filter_upwards [not_frequently.mp h1] with n hn
          exact subset_T0_Ww_of_not_T0 _ hn)
      exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans (AA_absorb
        ((fin_sigma_emb_nat_sigma J).trans omega_T0_Ww_emb_AA) G3_emb_AA)))
  · exact .inl (hsmall ((SCone.emb_sigma_of_top_notMem _ htop).trans omega_T0_Ww_emb_AA))

/-- Nothing lies strictly between `AA ⊕ G4` and `AA ⊕ G5`. -/
theorem cover_G4_G5 (S : Set (AA ⊕ G5)) (hS : AA ⊕ G4 ≼ S) :
    (S ≼ AA ⊕ G4) ∨ (AA ⊕ G5 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set G5) ≼ AA ⊕ G4) → S ≼ AA ⊕ G4 := fun h ↦
    (Emb.of_homeomorph e).trans (AA_sum_absorb (emb_subtype _) h)
  have hω : (Σ _ : ℕ, Σ _ : ℕ, Ww) ≼ AA := sigma_nat_sigma_nat.trans omega_Ww_emb_AA
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set G5)
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases hf : ∃ᶠ n in atTop, (Σ _ : ℕ, Ww) ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set G5) n
    · have hG : G5 ≼ (Sum.inr ⁻¹' S : Set G5) :=
        (SCone.cone_emb_of_frequently hf).trans (Emb.of_homeomorph e'.symm)
      have hA : AA ≼ (Sum.inl ⁻¹' S : Set AA) :=
        omega_sum_emb_left ((emb_inl.trans hS).trans (Emb.of_homeomorph e))
          (fun h ↦ not_omega_G2_emb_G5 (h.trans (emb_subtype _)))
          (fun h ↦ not_omega_G3_emb_G5 (h.trans (emb_subtype _)))
      exact .inr ((Emb.sum hA hG).trans (Emb.of_homeomorph e.symm))
    · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set G5) n) (V := Σ _ : ℕ, Ww)
        (W := T0 ⊕ Ww) (fun n ↦ emb_subtype _) (by
          filter_upwards [not_frequently.mp hf] with n hn
          exact (subset_omega_Ww _).resolve_left hn)
      exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (Emb.sum ((fin_sigma_emb_nat_sigma J).trans hω) (Emb.refl G4))))
  · exact .inl (hsmall (((SCone.emb_sigma_of_top_notMem _ htop).trans hω).trans emb_inl))

/-- Nothing lies strictly between `AA ⊕ G5` and `AA ⊕ H1`. -/
theorem cover_G5_H1 (S : Set (AA ⊕ H1)) (hS : AA ⊕ G5 ≼ S) :
    (S ≼ AA ⊕ G5) ∨ (AA ⊕ H1 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set H1) ≼ AA ⊕ G5) → S ≼ AA ⊕ G5 := fun h ↦
    (Emb.of_homeomorph e).trans (AA_sum_absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set H1)
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    by_cases hf : ∃ᶠ n in atTop, G1 ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set H1) n
    · have hG5 : G5 ≼ SCone fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set H1) n := by
        rcases Cone.emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
        · rcases Cone.emb_AA (h.trans (emb_subtype _)) with h | h
          · exact absurd h not_G5_emb_G2
          · exact absurd h not_G5_emb_G3
        · exact h.trans (Emb.of_homeomorph e')
      have hω : ∃ᶠ n in atTop, (Σ _ : ℕ, Ww) ≼ SCone.blockOf (Sum.inr ⁻¹' S : Set H1) n := by
        refine Cone.frequently_of_emb_scone (Z := Nn) hG5 fun n h ↦ ?_
        rcases Cone.emb_sum (h.trans (emb_subtype _)) with h | h
        · exact not_G5_emb_Ww (Cone.emb_of_nat_sigma h)
        · exact not_G5_emb_G1 h
      have hH : H1 ≼ (Sum.inr ⁻¹' S : Set H1) :=
        (SCone.cone_sum_emb_of_frequently hω hf).trans (Emb.of_homeomorph e'.symm)
      have hA : AA ≼ (Sum.inl ⁻¹' S : Set AA) :=
        omega_sum_emb_left ((emb_inl.trans hS).trans (Emb.of_homeomorph e))
          (fun h ↦ not_omega_G2_emb_H1 (h.trans (emb_subtype _)))
          (fun h ↦ not_omega_G3_emb_H1 (h.trans (emb_subtype _)))
      exact .inr ((Emb.sum hA hH).trans (Emb.of_homeomorph e.symm))
    · obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun n ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set H1) n) (V := (Σ _ : ℕ, Ww) ⊕ G1)
        (W := Σ _ : ℕ, Ww) (fun n ↦ emb_subtype _) (by
          filter_upwards [not_frequently.mp hf] with n hn
          exact ⟨1, (subset_omega_Ww_G1_of_not_G1 _ hn).trans emb_fin_one⟩)
      exact .inl (hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (Emb.sum ((fin_sigma_emb_nat_sigma J).trans omega_blocks_H1_emb_AA) (Emb.refl G5))))
  · exact .inl (hsmall (((SCone.emb_sigma_of_top_notMem _ htop).trans
      omega_blocks_H1_emb_AA).trans emb_inl))

/-- A subspace of `H3` containing the top point contains a copy of `H3` or embeds in finitely
many copies of `G3` and a copy of `H1`. -/
theorem subset_H3 (T : Set H3) (htop : SCone.top ∈ T) :
    (H3 ≼ T) ∨ ∃ J, T ≼ (Σ _ : Fin J, G3) ⊕ H1 :=
  Cone.subset_dichotomy (V := G3) (Z := G3) (W := (Σ _ : ℕ, Ww) ⊕ G1) T htop
    fun B ↦ (subset_G3 B).imp id fun h ↦ ⟨1, h.trans emb_fin_one⟩

/-- Nothing lies strictly between `AA ⊕ H1` and `AA ⊕ H3`. -/
theorem cover_H1_H3 (S : Set (AA ⊕ H3)) (hS : AA ⊕ H1 ≼ S) :
    (S ≼ AA ⊕ H1) ∨ (AA ⊕ H3 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set H3) ≼ AA ⊕ H1) → S ≼ AA ⊕ H1 := fun h ↦
    (Emb.of_homeomorph e).trans (AA_sum_absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set H3)
  · rcases subset_H3 _ htop with hH | ⟨J, hJ⟩
    · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
      obtain ⟨g, hg⟩ := (hS.trans (Emb.of_homeomorph e)).trans
        (Emb.sum (Emb.refl _) (Emb.of_homeomorph e'))
      have hgtop : g (.inr SCone.top) = .inr SCone.top :=
        Cone.top_of_emb_sum_scone (f := fun c ↦ g (.inr c))
          (hg.comp IsOpenEmbedding.inr.isEmbedding)
          (fun h ↦ (Cone.emb_AA (h.trans (emb_subtype _))).elim not_H1_emb_G2 not_H1_emb_G3)
          (fun n h ↦ not_H1_emb_G3 (h.trans (emb_subtype _)))
      obtain ⟨K, hK⟩ := emb_away_of_top hg hgtop
      have hA : AA ≼ (Sum.inl ⁻¹' S : Set AA) := by
        refine omega_sum_emb_left hK (fun h ↦ ?_) (fun h ↦ ?_)
        · obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h
          exact not_omega_G2_emb_G3 (hi.trans (emb_subtype _))
        · obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h
          exact not_omega_G3_emb_G3 (hi.trans (emb_subtype _))
      exact .inr ((Emb.sum hA hH).trans (Emb.of_homeomorph e.symm))
    · exact .inl (hsmall (hJ.trans
        (Emb.sum ((fin_sigma_emb_nat_sigma J).trans emb_inr) (Emb.refl H1))))
  · exact .inl (hsmall (((SCone.emb_sigma_of_top_notMem _ htop).trans emb_inr).trans emb_inl))

/-- Nothing lies strictly between `AA` and `(Σ G2) ⊕ H3`. -/
theorem cover_AA_B (S : Set ((Σ _ : ℕ, G2) ⊕ H3)) (hS : AA ≼ S) :
    (S ≼ AA) ∨ ((Σ _ : ℕ, G2) ⊕ H3 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set H3)
  · rcases subset_H3 _ htop with hH | ⟨J, hJ⟩
    · rcases Cone.omega_emb_sum ((emb_inl.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact .inr ((Emb.sum h hH).trans (Emb.of_homeomorph e.symm))
      · exact absurd (h.trans (emb_subtype _)) not_omega_G2_emb_H3
    · exfalso
      rcases Cone.omega_emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact not_G3_emb_G2 (Cone.emb_of_nat_sigma
          ((emb_sigma_nat_self.trans h).trans (emb_subtype _)))
      · rcases Cone.omega_emb_sum (h.trans hJ) with h | h
        · exact not_omega_G3_emb_G3 (Cone.omega_emb_finite_sigma h).choose_spec
        · exact not_omega_G3_emb_H1 h
  · exact .inl ((Emb.of_homeomorph e).trans
      (Emb.sum (emb_subtype _) (SCone.emb_sigma_of_top_notMem _ htop)))

/-- Nothing lies strictly between `(Σ G2) ⊕ H3` and `AA ⊕ H3`. -/
theorem cover_B_C (S : Set (AA ⊕ H3)) (hS : (Σ _ : ℕ, G2) ⊕ H3 ≼ S) :
    (S ≼ (Σ _ : ℕ, G2) ⊕ H3) ∨ (AA ⊕ H3 ≼ S) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  obtain ⟨e₂⟩ := nonempty_homeomorph_sum_traces (Sum.inl ⁻¹' S : Set AA)
  rcases sigma_subset_dichotomy (V := G3) (Z := G3) (W := (Σ _ : ℕ, Ww) ⊕ G1)
    (Sum.inr ⁻¹' (Sum.inl ⁻¹' S : Set AA)) subset_G3 with h3 | ⟨J, h3⟩
  · have hS' := (hS.trans (Emb.of_homeomorph e)).trans
      (Emb.sum (Emb.of_homeomorph e₂) (Emb.refl _))
    have h2 : (Σ _ : ℕ, G2) ≼ (Sum.inl ⁻¹' (Sum.inl ⁻¹' S : Set AA) : Set (Σ _ : ℕ, G2)) := by
      rcases Cone.omega_emb_sum (emb_inl.trans hS') with h | h
      · rcases Cone.omega_emb_sum h with h | h
        · exact h
        · exact absurd (Cone.emb_of_nat_sigma
            ((emb_sigma_nat_self.trans h).trans (emb_subtype _))) not_G2_emb_G3
      · exact absurd (h.trans (emb_subtype _)) not_omega_G2_emb_H3
    have hH : H3 ≼ (Sum.inr ⁻¹' S : Set H3) := by
      rcases Cone.emb_sum ((emb_inr.trans hS).trans (Emb.of_homeomorph e)) with h | h
      · exact absurd (h.trans (emb_subtype _)) not_H3_emb_AA
      · exact h
    exact .inr ((Emb.sum ((Emb.sum h2 h3).trans (Emb.of_homeomorph e₂.symm)) hH).trans
      (Emb.of_homeomorph e.symm))
  · refine .inl ((Emb.of_homeomorph e).trans ((Emb.sum ((Emb.of_homeomorph e₂).trans
      (Emb.sum (emb_subtype _) (h3.trans (Emb.sum (Emb.refl _) omega_blocks_H1_emb_omega_G2))))
      (emb_subtype _)).trans ?_))
    -- `(P ⊕ (F ⊕ P)) ⊕ H ≼ P ⊕ H` with `P = Σ G2`, `F` finitely many copies of `G3`, `H = H3`
    have h1 : (Σ _ : ℕ, G2) ⊕ ((Σ _ : Fin J, G3) ⊕ (Σ _ : ℕ, G2)) ≼
        (Σ _ : ℕ, G2) ⊕ (Σ _ : Fin J, G3) :=
      ((Emb.sum (Emb.refl _) (Emb.of_homeomorph (Homeomorph.sumComm _ _))).trans
        (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _).symm)).trans
        (Emb.sum sigma_nat_sum_self (Emb.refl _))
    exact ((Emb.sum h1 (Emb.refl H3)).trans (Emb.of_homeomorph (Homeomorph.sumAssoc _ _ _))).trans
      (Emb.sum (Emb.refl _) (SCone.sum_emb (X := fun _ ↦ G3) J))

end Funktor.Open.P58
