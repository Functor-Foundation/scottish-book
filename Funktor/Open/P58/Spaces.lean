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
import Funktor.Open.P58.NonEmb

/-!
# The spaces of the example for Scottish Book Problem 58 (`N = 3`)

All spaces are built from a point by cones and countable sums:
`Sg = ω + 1`, `Ww` (a point all of whose neighbourhoods contain infinite closed discrete sets),
`G1, …, G5` (the five types of points of rank two), `H1`, `H3` (two types of points of rank
three), and `AA`, countably many copies of `G2` and of `G3`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

instance {X : ℕ → Type*} : Nonempty (SCone X) := ⟨SCone.top⟩

/-- A point. -/
abbrev Pt : Type := PUnit

/-- A countable discrete space. -/
abbrev Nn : Type := Σ _ : ℕ, Pt

/-- A convergent sequence with its limit. -/
abbrev Sg : Type := Cone Pt

/-- A point to which infinite discrete sets converge. -/
abbrev Ww : Type := Cone Nn

/-- Countably many convergent sequences. -/
abbrev T0 : Type := Σ _ : ℕ, Sg

abbrev G1 : Type := Cone Sg

abbrev G2 : Type := Cone T0

abbrev G3 : Type := Cone Ww

abbrev G4 : Type := Cone (T0 ⊕ Ww)

abbrev G5 : Type := Cone (Σ _ : ℕ, Ww)

abbrev H1 : Type := Cone ((Σ _ : ℕ, Ww) ⊕ G1)

abbrev H3 : Type := Cone G3

/-- Countably many copies of `G2` and countably many copies of `G3`. -/
abbrev AA : Type := (Σ _ : ℕ, G2) ⊕ (Σ _ : ℕ, G3)

instance {Z : Type} [TopologicalSpace Z] [Nonempty Z] : Infinite (Cone Z) := Cone.infinite

instance {X : Type} [Nonempty X] : Infinite (Σ _ : ℕ, X) := by
  obtain ⟨x⟩ := ‹Nonempty X›
  exact Infinite.of_injective (fun n : ℕ ↦ (⟨n, x⟩ : Σ _ : ℕ, X)) fun _ _ h ↦ congrArg Sigma.fst h

section general

variable {Z : Type} [TopologicalSpace Z]

/-- A cone embedded in finitely many copies of a space embeds in one copy. -/
theorem Cone.emb_of_fin_sigma {K : ℕ} {Y : Type} [TopologicalSpace Y]
    (h : Cone Z ≼ Σ _ : Fin K, Y) : Cone Z ≼ Y := (Cone.emb_sigma h).choose_spec

/-- A cone embedded in countably many copies of a space embeds in one copy. -/
theorem Cone.emb_of_nat_sigma {Y : Type} [TopologicalSpace Y] (h : Cone Z ≼ Σ _ : ℕ, Y) :
    Cone Z ≼ Y := (Cone.emb_sigma h).choose_spec

theorem Cone.not_emb_Nn [Nonempty Z] : ¬ (Cone Z ≼ Nn) :=
  fun h ↦ Cone.not_emb_finite (Cone.emb_of_nat_sigma h)

theorem Cone.not_emb_Sg [Infinite Z] : ¬ (Cone Z ≼ Sg) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_finite h
  · exact not_emb_finite_of_infinite h

theorem Cone.not_emb_T0 [Infinite Z] : ¬ (Cone Z ≼ T0) :=
  fun h ↦ Cone.not_emb_Sg (Cone.emb_of_nat_sigma h)

/-- If a cone over `Z` embeds in `Ww`, then `Z` embeds in a countable discrete space. -/
theorem Cone.emb_Ww [Nonempty Z] (h : Cone Z ≼ Ww) : ∃ K, Z ≼ Σ _ : Fin K, Nn := by
  rcases Cone.emb_scone h with ⟨_, h⟩ | h
  · exact absurd h Cone.not_emb_Nn
  · exact h

/-- A cone over a cone does not embed in `Ww`. -/
theorem Cone.cone_not_emb_Ww [Nonempty Z] : ¬ (Cone (Cone Z) ≼ Ww) := by
  intro h
  obtain ⟨K, h⟩ := Cone.emb_Ww h
  exact Cone.not_emb_Nn (Cone.emb_of_fin_sigma h)

/-- Countably many cones do not embed in a cone over `Y` unless one of them embeds in `Y`. -/
theorem Cone.not_omega_emb_cone {Y : Type} [TopologicalSpace Y] (h : ¬ (Cone Z ≼ Y)) :
    ¬ ((Σ _ : ℕ, Cone Z) ≼ Cone Y) := by
  intro h1
  rcases Cone.sum_emb_scone (sum_self_emb_sigma_nat.trans h1) with ⟨_, h2⟩ | ⟨_, h2⟩
  · exact h h2
  · exact h h2

/-- A cone embedded in `AA` embeds in `G2` or in `G3`. -/
theorem Cone.emb_AA (h : Cone Z ≼ AA) : (Cone Z ≼ G2) ∨ (Cone Z ≼ G3) := by
  rcases Cone.emb_sum h with h | h
  · exact Or.inl (Cone.emb_of_nat_sigma h)
  · exact Or.inr (Cone.emb_of_nat_sigma h)

end general

instance : Infinite Nn := Infinite.of_injective (fun n : ℕ ↦ (⟨n, PUnit.unit⟩ : Nn))
  fun _ _ h ↦ congrArg Sigma.fst h

/-- `Ww` does not embed in `Sg`. -/
theorem not_Ww_emb_Sg : ¬ (Ww ≼ Sg) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_finite h
  · exact not_emb_finite_of_infinite h

/-- `Ww` does not embed in `T0`. -/
theorem not_Ww_emb_T0 : ¬ (Ww ≼ T0) := fun h ↦ not_Ww_emb_Sg (Cone.emb_sigma h).choose_spec

/-- `Sg` does not embed in a countable discrete space. -/
theorem not_Sg_emb_Nn : ¬ (Sg ≼ Nn) := fun h ↦ Cone.not_emb_finite (Cone.emb_sigma h).choose_spec

/-- `G4` does not embed in `AA`. -/
theorem not_G4_emb_AA : ¬ (G4 ≼ AA) := by
  intro h
  rcases Cone.emb_sum h with h | h
  · -- `G4 ≼ Σ G2`
    obtain ⟨_, h⟩ := Cone.emb_sigma h
    rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
    · obtain ⟨_, h⟩ := Cone.emb_sigma h
      rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
      · exact Cone.not_emb_finite h
      · exact Cone.not_emb_finite (emb_inr.trans h)
    · exact not_Ww_emb_T0 (Cone.emb_sigma (emb_inr.trans h)).choose_spec
  · -- `G4 ≼ Σ G3`
    obtain ⟨_, h⟩ := Cone.emb_sigma h
    rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
    · rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
      · exact Cone.not_emb_finite (Cone.emb_sigma h).choose_spec
      · have h1 : Ww ≼ Nn := (Cone.emb_sigma (emb_inr.trans h)).choose_spec
        exact Cone.not_emb_finite (Cone.emb_sigma h1).choose_spec
    · -- `T0 ≼` a finite sum of copies of `Ww`
      obtain ⟨_, h1⟩ := Cone.omega_emb_finite_sigma (emb_inl.trans h)
      have h2 : Sg ⊕ Sg ≼ Ww := sum_self_emb_sigma_nat.trans h1
      rcases Cone.sum_emb_scone h2 with ⟨_, h3⟩ | ⟨_, h3⟩
      · exact not_Sg_emb_Nn h3
      · exact not_Sg_emb_Nn h3

/- `G5` does not embed in `AA ⊕ G4`. -/

theorem not_omega_Ww_emb_Ww : ¬ ((Σ _ : ℕ, Ww) ≼ Ww) := Cone.not_omega_emb_cone Cone.not_emb_Nn

theorem not_G5_emb_Ww : ¬ (G5 ≼ Ww) := by
  intro h
  obtain ⟨K, h⟩ := Cone.emb_Ww h
  exact Cone.not_emb_Nn (Cone.emb_of_fin_sigma (emb_sigma_nat_self.trans h))

theorem not_G5_emb_G2 : ¬ (G5 ≼ G2) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_T0 h
  · exact not_Ww_emb_T0 (Cone.emb_of_fin_sigma (emb_sigma_nat_self.trans h))

theorem not_G5_emb_G3 : ¬ (G5 ≼ G3) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact not_G5_emb_Ww h
  · exact not_omega_Ww_emb_Ww (Cone.omega_emb_finite_sigma h).choose_spec

theorem not_G5_emb_G4 : ¬ (G5 ≼ G4) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · rcases Cone.emb_sum h with h | h
    · exact Cone.not_emb_T0 h
    · exact not_G5_emb_Ww h
  · rcases Cone.omega_emb_sum (Cone.omega_emb_finite_sigma h).choose_spec with h | h
    · exact not_Ww_emb_T0 (emb_sigma_nat_self.trans h)
    · exact not_omega_Ww_emb_Ww h

/-- `G5` does not embed in `AA ⊕ G4`. -/
theorem not_G5_emb_AA_G4 : ¬ (G5 ≼ AA ⊕ G4) := by
  intro h
  rcases Cone.emb_sum h with h | h
  · rcases Cone.emb_AA h with h | h
    · exact not_G5_emb_G2 h
    · exact not_G5_emb_G3 h
  · exact not_G5_emb_G4 h

/- `H1` does not embed in `AA ⊕ G5`. -/

theorem not_G1_emb_Ww : ¬ (G1 ≼ Ww) := Cone.cone_not_emb_Ww

theorem not_H1_emb_Ww : ¬ (H1 ≼ Ww) := by
  intro h
  obtain ⟨K, h⟩ := Cone.emb_Ww h
  exact Cone.not_emb_Nn (Cone.emb_of_fin_sigma (emb_inr.trans h))

theorem not_H1_emb_G2 : ¬ (H1 ≼ G2) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_T0 h
  · exact Cone.not_emb_T0 (Cone.emb_of_fin_sigma (emb_inr.trans h))

theorem not_H1_emb_G3 : ¬ (H1 ≼ G3) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact not_H1_emb_Ww h
  · exact not_G1_emb_Ww (Cone.emb_of_fin_sigma (emb_inr.trans h))

theorem not_H1_emb_G5 : ¬ (H1 ≼ G5) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact not_H1_emb_Ww (Cone.emb_of_nat_sigma h)
  · exact not_G1_emb_Ww (Cone.emb_of_nat_sigma (Cone.emb_of_fin_sigma (emb_inr.trans h)))

/-- `H1` does not embed in `AA ⊕ G5`. -/
theorem not_H1_emb_AA_G5 : ¬ (H1 ≼ AA ⊕ G5) := by
  intro h
  rcases Cone.emb_sum h with h | h
  · rcases Cone.emb_AA h with h | h
    · exact not_H1_emb_G2 h
    · exact not_H1_emb_G3 h
  · exact not_H1_emb_G5 h

/- `H3` does not embed in `AA ⊕ H1`. -/

theorem not_G3_emb_Ww : ¬ (G3 ≼ Ww) := Cone.cone_not_emb_Ww

theorem not_H3_emb_Ww : ¬ (H3 ≼ Ww) := Cone.cone_not_emb_Ww

theorem not_G3_emb_G1 : ¬ (G3 ≼ G1) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_Sg h
  · exact not_Ww_emb_Sg (Cone.emb_of_fin_sigma h)

theorem not_H3_emb_G2 : ¬ (H3 ≼ G2) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_T0 h
  · exact Cone.not_emb_T0 (Cone.emb_of_fin_sigma h)

theorem not_H3_emb_G3 : ¬ (H3 ≼ G3) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact not_H3_emb_Ww h
  · exact not_G3_emb_Ww (Cone.emb_of_fin_sigma h)

theorem not_H3_emb_H1 : ¬ (H3 ≼ H1) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · rcases Cone.emb_sum h with h | h
    · exact not_H3_emb_Ww (Cone.emb_of_nat_sigma h)
    · rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
      · exact Cone.not_emb_Sg h
      · exact Cone.not_emb_Sg (Cone.emb_of_fin_sigma h)
  · rcases Cone.emb_sum (Cone.emb_of_fin_sigma h) with h | h
    · exact not_G3_emb_Ww (Cone.emb_of_nat_sigma h)
    · exact not_G3_emb_G1 h

/-- `H3` does not embed in `AA`. -/
theorem not_H3_emb_AA : ¬ (H3 ≼ AA) := by
  intro h
  rcases Cone.emb_AA h with h | h
  · exact not_H3_emb_G2 h
  · exact not_H3_emb_G3 h

/-- `H3` does not embed in `AA ⊕ H1`. -/
theorem not_H3_emb_AA_H1 : ¬ (H3 ≼ AA ⊕ H1) := by
  intro h
  rcases Cone.emb_sum h with h | h
  · exact not_H3_emb_AA h
  · exact not_H3_emb_H1 h

/- `AA ⊕ H3` does not embed in `(Σ G2) ⊕ H3`. -/

theorem not_G3_emb_G2 : ¬ (G3 ≼ G2) := by
  intro h
  rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
  · exact Cone.not_emb_T0 h
  · exact not_Ww_emb_T0 (Cone.emb_of_fin_sigma h)

theorem not_omega_G3_emb_G3 : ¬ ((Σ _ : ℕ, G3) ≼ G3) := Cone.not_omega_emb_cone not_G3_emb_Ww

/-- Countably many copies of `G3` together with `H3` do not embed in `(Σ G2) ⊕ H3`. -/
theorem not_omega_G3_sum_H3_emb : ¬ ((Σ _ : ℕ, G3) ⊕ H3 ≼ (Σ _ : ℕ, G2) ⊕ H3) := by
  rintro ⟨e, he⟩
  have htop : e (.inr SCone.top) = .inr SCone.top :=
    Cone.top_of_emb_sum_scone (f := fun c ↦ e (.inr c)) (he.comp IsOpenEmbedding.inr.isEmbedding)
      (fun h ↦ not_H3_emb_G2 (Cone.emb_of_nat_sigma h)) (fun _ ↦ not_H3_emb_G3)
  obtain ⟨K, hK⟩ := emb_away_of_top he htop
  rcases Cone.omega_emb_sum hK with h | h
  · exact not_G3_emb_G2 (Cone.emb_of_nat_sigma (emb_sigma_nat_self.trans h))
  · exact not_omega_G3_emb_G3 (Cone.omega_emb_finite_sigma h).choose_spec

/-- `AA ⊕ H3` does not embed in `(Σ G2) ⊕ H3`. -/
theorem not_AA_H3_emb : ¬ (AA ⊕ H3 ≼ (Σ _ : ℕ, G2) ⊕ H3) := fun h ↦
  not_omega_G3_sum_H3_emb ((Emb.sum emb_inr (Emb.refl H3)).trans h)

/- The embeddings of the two chains. -/

theorem Sg_emb_Ww : Sg ≼ Ww := SCone.emb_of_blocks fun _ ↦ emb_sigma_nat_self

theorem T0_Ww_emb : T0 ⊕ Ww ≼ Σ _ : ℕ, Ww :=
  sum_emb_sigma_nat (Emb.sigma fun _ ↦ Sg_emb_Ww) emb_sigma_nat_self

theorem G4_emb_G5 : G4 ≼ G5 := SCone.emb_of_blocks fun _ ↦ T0_Ww_emb

theorem G5_emb_H1 : G5 ≼ H1 := SCone.emb_of_blocks fun _ ↦ emb_inl

theorem G1_emb_G3 : G1 ≼ G3 := SCone.emb_of_blocks fun _ ↦ Sg_emb_Ww

theorem H1_emb_H3 : H1 ≼ H3 :=
  SCone.emb_cone_of_blocks (fun _ ↦ 2) fun _ ↦ sum_emb_fin_two emb_sigma_scone G1_emb_G3

theorem AA_emb_G4 : AA ≼ AA ⊕ G4 := emb_inl

theorem AA_G4_emb_AA_G5 : AA ⊕ G4 ≼ AA ⊕ G5 := Emb.sum (Emb.refl AA) G4_emb_G5

theorem AA_G5_emb_AA_H1 : AA ⊕ G5 ≼ AA ⊕ H1 := Emb.sum (Emb.refl AA) G5_emb_H1

theorem AA_H1_emb_AA_H3 : AA ⊕ H1 ≼ AA ⊕ H3 := Emb.sum (Emb.refl AA) H1_emb_H3

theorem AA_emb_B : AA ≼ (Σ _ : ℕ, G2) ⊕ H3 := Emb.sum (Emb.refl _) emb_sigma_scone

theorem B_emb_AA_H3 : (Σ _ : ℕ, G2) ⊕ H3 ≼ AA ⊕ H3 := Emb.sum emb_inl (Emb.refl H3)

end Funktor.Open.P58
