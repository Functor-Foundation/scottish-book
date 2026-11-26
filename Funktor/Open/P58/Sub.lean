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
# Subspaces of sums and splitting off finitely many blocks (towards Scottish Book Problem 58)

* A subspace of a sum is the sum of its two traces; a subspace of a disjoint sum is the disjoint
  sum of its traces.
* A space is the sum of a clopen subset and its complement; in particular the first `J` blocks of a
  cone or of a disjoint sum can be split off.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section subspace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A subspace of a sum is homeomorphic to the sum of its traces on the summands. -/
theorem nonempty_homeomorph_sum_traces (S : Set (X ⊕ Y)) :
    Nonempty (S ≃ₜ (Sum.inl ⁻¹' S : Set X) ⊕ (Sum.inr ⁻¹' S : Set Y)) := by
  let Φ : (Sum.inl ⁻¹' S : Set X) ⊕ (Sum.inr ⁻¹' S : Set Y) → X ⊕ Y :=
    Sum.map Subtype.val Subtype.val
  have hΦ : IsEmbedding Φ := isEmbedding_sumMap IsEmbedding.subtypeVal IsEmbedding.subtypeVal
  have hr : range Φ = S := by
    ext (x | y)
    · constructor
      · rintro ⟨(a | b), h⟩
        · have : (a : X) = x := Sum.inl_injective h
          exact this ▸ a.2
        · exact absurd h Sum.inr_ne_inl
      · exact fun hx ↦ ⟨.inl ⟨x, hx⟩, rfl⟩
    · constructor
      · rintro ⟨(a | b), h⟩
        · exact absurd h Sum.inl_ne_inr
        · have : (b : Y) = y := Sum.inr_injective h
          exact this ▸ b.2
      · exact fun hy ↦ ⟨.inr ⟨y, hy⟩, rfl⟩
  exact ⟨(hΦ.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- A subspace of a disjoint sum is homeomorphic to the disjoint sum of its traces. -/
theorem nonempty_homeomorph_sigma_traces {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    (S : Set (Σ i, X i)) : Nonempty (S ≃ₜ Σ i, (Sigma.mk i ⁻¹' S : Set (X i))) := by
  let Φ : (Σ i, (Sigma.mk i ⁻¹' S : Set (X i))) → Σ i, X i :=
    Sigma.map id fun i (x : (Sigma.mk i ⁻¹' S : Set (X i))) ↦ (x : X i)
  have hΦ : IsEmbedding Φ :=
    (isEmbedding_sigmaMap Function.injective_id).mpr fun _ ↦ IsEmbedding.subtypeVal
  have hr : range Φ = S := by
    ext ⟨i, x⟩
    constructor
    · rintro ⟨⟨j, a⟩, h⟩
      rw [← h]
      exact a.2
    · exact fun hx ↦ ⟨⟨i, ⟨x, hx⟩⟩, rfl⟩
  exact ⟨(hΦ.toHomeomorph.trans (Homeomorph.setCongr hr)).symm⟩

/-- The two inclusions of a clopen subset and of its complement form an embedding of the sum. -/
theorem isEmbedding_sumElim_of_isClopen {U : Set X} (hU : IsClopen U) :
    IsEmbedding (Sum.elim Subtype.val Subtype.val : U ⊕ (Uᶜ : Set X) → X) := by
  classical
  have hc : Continuous fun x : X ↦ decide (x ∈ U) := by
    rw [continuous_discrete_rng]
    intro b
    cases b
    · have : (fun x : X ↦ decide (x ∈ U)) ⁻¹' {false} = Uᶜ := by
        ext x
        simp
      rw [this]
      exact hU.compl.isOpen
    · have : (fun x : X ↦ decide (x ∈ U)) ⁻¹' {true} = U := by
        ext x
        simp
      rw [this]
      exact hU.isOpen
  exact isEmbedding_sum_of_index _ IsEmbedding.subtypeVal
    IsEmbedding.subtypeVal (fun x ↦ decide (x ∈ U)) hc (fun a ↦ decide_eq_true a.2)
    (fun b ↦ decide_eq_false b.2)

/-- The sum of a clopen subset and its complement embeds in the space. -/
theorem sum_emb_of_isClopen {U : Set X} (hU : IsClopen U) : U ⊕ (Uᶜ : Set X) ≼ X :=
  ⟨_, isEmbedding_sumElim_of_isClopen hU⟩

/-- A space embeds in the sum of a clopen subset and its complement. -/
theorem emb_sum_of_isClopen {U : Set X} (hU : IsClopen U) : X ≼ U ⊕ (Uᶜ : Set X) := by
  let Φ : U ⊕ (Uᶜ : Set X) → X := Sum.elim Subtype.val Subtype.val
  have hΦ : IsEmbedding Φ := isEmbedding_sumElim_of_isClopen hU
  have hr : range Φ = univ := by
    ext x
    simp only [mem_range, mem_univ, iff_true]
    by_cases hx : x ∈ U
    · exact ⟨.inl ⟨x, hx⟩, rfl⟩
    · exact ⟨.inr ⟨x, hx⟩, rfl⟩
  exact Emb.of_homeomorph ((Homeomorph.Set.univ X).symm.trans
    ((Homeomorph.setCongr hr).symm.trans hΦ.toHomeomorph.symm))

end subspace

namespace SCone

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]

theorem isClopen_tail (J : ℕ) : IsClopen (tail J : Set (SCone X)) := by
  refine ⟨⟨?_⟩, isOpen_tail J⟩
  refine ⟨?_, fun h ↦ absurd (top_mem_tail J) h⟩
  have h : mk ⁻¹' ((tail J : Set (SCone X))ᶜ) = Sigma.fst ⁻¹' {n : ℕ | n < J} := by
    ext p
    simp [mk_mem_tail]
  rw [h]
  exact (isOpen_discrete {n : ℕ | n < J}).preimage (continuous_sigma fun n ↦ continuous_const)

omit [∀ n, TopologicalSpace (X n)] in
theorem range_shift (J : ℕ) : range (shift J : SCone (fun n ↦ X (n + J)) → SCone X) = tail J := by
  ext c
  constructor
  · rintro ⟨d, rfl⟩
    exact shift_mem_tail J d
  · intro hc
    induction c using SCone.rec with
    | htop => exact ⟨top, rfl⟩
    | hmk p =>
      obtain ⟨n, x⟩ := p
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (mk_mem_tail.mp hc)
      exact ⟨mk ⟨m, x⟩, rfl⟩

/-- The first `J` blocks of a cone can be split off. -/
theorem emb_split (J : ℕ) :
    SCone X ≼ (Σ n : Fin J, X n) ⊕ SCone (fun n ↦ X (n + J)) := by
  refine (emb_sum_of_isClopen (isClopen_tail J).compl).trans (Emb.sum (compl_tail_emb J) ?_)
  rw [compl_compl, ← range_shift]
  exact emb_of_range (isEmbedding_shift J)

/-- Conversely, finitely many blocks and the cone over the remaining ones embed in the cone. -/
theorem sum_emb (J : ℕ) :
    (Σ n : Fin J, X n) ⊕ SCone (fun n ↦ X (n + J)) ≼ SCone X := by
  refine (Emb.sum ?_ ?_).trans (sum_emb_of_isClopen (isClopen_tail J).compl)
  · refine emb_set_of_forall_mem (f := fun p : Σ n : Fin J, X n ↦ (mk ⟨p.1, p.2⟩ : SCone X))
      (isOpenEmbedding_mk.isEmbedding.comp ((isEmbedding_sigmaMap (σ := fun n : Fin J ↦ X n)
        (τ := X) (f₁ := Fin.val) (f₂ := fun _ x ↦ x) Fin.val_injective).mpr
        fun _ ↦ IsEmbedding.id)) _ fun p ↦ ?_
    change mk _ ∉ tail J
    rw [mk_mem_tail]
    exact not_le.mpr p.1.2
  · rw [compl_compl]
    exact emb_set_of_forall_mem (isEmbedding_shift J) _ (shift_mem_tail J)

end SCone

end Funktor.Open.P58
