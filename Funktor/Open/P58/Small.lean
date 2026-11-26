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
import Funktor.Open.P58.Spaces
import Funktor.Open.P58.Dich

/-!
# Subspaces of the building blocks (towards Scottish Book Problem 58)

Every subspace of a building block either contains a copy of the whole block or embeds in a
smaller space: `subset_Sg`, `subset_Ww`, `subset_G1`, `subset_G3`, `subset_T0`, `subset_omega_Ww`,
and the variants for the sums `T0 ⊕ Ww` and `(Σ _ : ℕ, Ww) ⊕ G1`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

/-- One copy embeds in `k + 1` copies. -/
theorem emb_fin_succ {X : Type*} [TopologicalSpace X] (k : ℕ) : X ≼ Σ _ : Fin (k + 1), X :=
  ⟨fun x ↦ (⟨0, x⟩ : Σ _ : Fin (k + 1), X),
    IsEmbedding.sigmaMk (σ := fun _ : Fin (k + 1) ↦ X) (i := 0)⟩

instance : Subsingleton (Cone PEmpty.{1}) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using SCone.rec with
  | hmk p => exact p.2.elim
  | htop =>
    induction b using SCone.rec with
    | hmk p => exact p.2.elim
    | htop => rfl

/-- A subspace of the convergent sequence contains a convergent sequence or is discrete. -/
theorem subset_Sg (F : Set Sg) : (Sg ≼ F) ∨ (F ≼ Nn) := by
  by_cases htop : SCone.top ∈ F
  · have hd : ∀ B : Set Pt, (Pt ≼ B) ∨ ∃ k, B ≼ Σ _ : Fin k, PEmpty.{1} := by
      intro B
      by_cases hB : B.Nonempty
      · obtain ⟨x, hx⟩ := hB
        exact .inl ⟨fun _ ↦ ⟨x, hx⟩, IsEmbedding.of_subsingleton _⟩
      · have : Subsingleton B := ⟨fun a _ ↦ (hB ⟨a, a.2⟩).elim⟩
        exact .inr ⟨0, fun a ↦ (hB ⟨a, a.2⟩).elim, IsEmbedding.of_subsingleton _⟩
    rcases Cone.subset_dichotomy (V := Pt) (Z := Pt) (W := PEmpty.{1}) F htop hd with h | ⟨J, h⟩
    · exact .inl h
    · exact .inr (h.trans (sum_emb_sigma_nat (fin_sigma_emb_nat_sigma J)
        ⟨fun _ ↦ (⟨0, PUnit.unit⟩ : Nn), IsEmbedding.of_subsingleton _⟩))
  · exact .inr (SCone.emb_sigma_of_top_notMem F htop)

theorem Nn_emb_Sg : Nn ≼ Sg := emb_sigma_scone (X := fun _ ↦ Pt)

/-- A subspace of a countable discrete space is countable discrete or finite. -/
theorem subset_Nn (B : Set Nn) : (Nn ≼ B) ∨ ∃ k, B ≼ Σ _ : Fin k, Pt := by
  by_cases hfin : Finite B
  · refine .inr ⟨Nat.card B, fun x ↦ ⟨Finite.equivFin B x, PUnit.unit⟩,
      isEmbedding_of_discrete fun a b h ↦ ?_⟩
    exact (Finite.equivFin B).injective (congrArg Sigma.fst h)
  · have : Infinite B := not_finite_iff_infinite.mp hfin
    refine .inl ⟨fun p ↦ Infinite.natEmbedding B p.1, isEmbedding_of_discrete ?_⟩
    rintro ⟨n, ⟨⟩⟩ ⟨m, ⟨⟩⟩ h
    have : n = m := (Infinite.natEmbedding B).injective h
    rw [this]

/-- A subspace of `Ww` contains a copy of `Ww` or embeds in two convergent sequences. -/
theorem subset_Ww (W : Set Ww) : (Ww ≼ W) ∨ (W ≼ Σ _ : Fin 2, Sg) := by
  have hN : (Σ _ : ℕ, Nn) ≼ Sg := sigma_nat_sigma_nat.trans Nn_emb_Sg
  by_cases htop : SCone.top ∈ W
  · rcases Cone.subset_dichotomy (V := Nn) (Z := Nn) (W := Pt) W htop subset_Nn with h | ⟨J, h⟩
    · exact .inl h
    · exact .inr (h.trans (sum_emb_fin_two ((fin_sigma_emb_nat_sigma J).trans hN) (Emb.refl Sg)))
  · exact .inr (((SCone.emb_sigma_of_top_notMem W htop).trans hN).trans (emb_fin_succ 1))

/-- A subspace of `G1` contains a copy of `G1` or embeds in countably many copies of `Ww`. -/
theorem subset_G1 (R : Set G1) : (G1 ≼ R) ∨ (R ≼ Σ _ : ℕ, Ww) := by
  by_cases htop : SCone.top ∈ R
  · rcases Cone.subset_dichotomy (V := Sg) (Z := Sg) (W := Nn) R htop
      (fun B ↦ (subset_Sg B).imp id fun h ↦ ⟨1, h.trans emb_fin_one⟩) with h | ⟨J, h⟩
    · exact .inl h
    · exact .inr (h.trans (sum_emb_sigma_nat
        ((fin_sigma_emb_nat_sigma J).trans (Emb.sigma fun _ ↦ Sg_emb_Ww)) emb_sigma_nat_self))
  · exact .inr ((SCone.emb_sigma_of_top_notMem R htop).trans (Emb.sigma fun _ ↦ Sg_emb_Ww))

/-- A subspace of `G3` contains a copy of `G3` or embeds in the blocks of `H1`. -/
theorem subset_G3 (B : Set G3) : (G3 ≼ B) ∨ (B ≼ (Σ _ : ℕ, Ww) ⊕ G1) := by
  by_cases htop : SCone.top ∈ B
  · rcases Cone.subset_dichotomy (V := Ww) (Z := Ww) (W := Sg) B htop
      (fun B ↦ (subset_Ww B).imp id fun h ↦ ⟨2, h⟩) with h | ⟨J, h⟩
    · exact .inl h
    · exact .inr (h.trans (Emb.sum (fin_sigma_emb_nat_sigma J) (Emb.refl G1)))
  · exact .inr ((SCone.emb_sigma_of_top_notMem B htop).trans emb_inl)

/-- A subspace of countably many copies of `Ww` contains such a family or embeds in finitely many
blocks of `G4`. -/
theorem subset_omega_Ww (B : Set (Σ _ : ℕ, Ww)) :
    ((Σ _ : ℕ, Ww) ≼ B) ∨ ∃ K, B ≼ Σ _ : Fin K, (T0 ⊕ Ww) := by
  rcases sigma_subset_dichotomy (V := Ww) (Z := Ww) (W := Σ _ : Fin 2, Sg) B subset_Ww with
    h | ⟨J, h⟩
  · exact .inl h
  · have hx : (Σ _ : ℕ, Σ _ : Fin 2, Sg) ≼ T0 ⊕ Ww :=
      (Emb.sigma fun _ ↦ fin_sigma_emb_nat_sigma 2).trans (sigma_nat_sigma_nat.trans emb_inl)
    exact .inr ⟨J + 1, h.trans (sum_emb_fin_sigma (Emb.sigma' fun _ ↦ emb_inr)
      (hx.trans emb_fin_one))⟩

/-- A subspace of `T0` contains a copy of `T0` or embeds in finitely many copies of `Ww`. -/
theorem subset_T0 (F : Set T0) : (T0 ≼ F) ∨ ∃ K, F ≼ Σ _ : Fin K, Ww := by
  rcases sigma_subset_dichotomy (V := Sg) (Z := Sg) (W := Nn) F subset_Sg with h | ⟨J, h⟩
  · exact .inl h
  · exact .inr ⟨J + 1, h.trans (sum_emb_fin_sigma (Emb.sigma' fun _ ↦ Sg_emb_Ww)
      ((emb_sigma_scone (X := fun _ ↦ Nn)).trans emb_fin_one))⟩

/-- A subspace of `T0 ⊕ Ww` without a copy of `T0` embeds in finitely many copies of `Ww`. -/
theorem subset_T0_Ww_of_not_T0 (B : Set (T0 ⊕ Ww)) (h : ¬ (T0 ≼ B)) :
    ∃ K, B ≼ Σ _ : Fin K, Ww := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces B
  rcases subset_T0 (Sum.inl ⁻¹' B) with hT | ⟨K, hK⟩
  · exact absurd ((hT.trans emb_inl).trans (Emb.of_homeomorph e.symm)) h
  · exact ⟨K + 1, (Emb.of_homeomorph e).trans
      (sum_emb_fin_sigma hK ((emb_subtype _).trans emb_fin_one))⟩

/-- A subspace of `T0 ⊕ Ww` without a copy of `Ww` embeds in `T0`. -/
theorem subset_T0_Ww_of_not_Ww (B : Set (T0 ⊕ Ww)) (h : ¬ (Ww ≼ B)) : B ≼ T0 := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces B
  rcases subset_Ww (Sum.inr ⁻¹' B) with hW | hW
  · exact absurd ((hW.trans emb_inr).trans (Emb.of_homeomorph e.symm)) h
  · exact (Emb.of_homeomorph e).trans
      (sum_emb_sigma_nat (emb_subtype _) (hW.trans (fin_sigma_emb_nat_sigma 2)))

/-- A subspace of a block of `H1` without a copy of `G1` embeds in countably many copies of
`Ww`. -/
theorem subset_omega_Ww_G1_of_not_G1 (B : Set ((Σ _ : ℕ, Ww) ⊕ G1)) (h : ¬ (G1 ≼ B)) :
    B ≼ Σ _ : ℕ, Ww := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces B
  rcases subset_G1 (Sum.inr ⁻¹' B) with hR | hR
  · exact absurd ((hR.trans emb_inr).trans (Emb.of_homeomorph e.symm)) h
  · exact (Emb.of_homeomorph e).trans (sum_emb_sigma_nat (emb_subtype _) hR)

end Funktor.Open.P58
