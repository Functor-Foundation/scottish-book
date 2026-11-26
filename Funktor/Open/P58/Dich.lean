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
import Funktor.Open.P58.Sub

/-!
# Dichotomies for subspaces of cones and sums (towards Scottish Book Problem 58)

General tools for the covering relations:

* `omega_sum_emb_left`: two countable families of cones embedded in a sum embed in the left summand
  as soon as neither family embeds in the right one;
* `SCone.cone_sum_emb_of_frequently`: if infinitely many blocks contain `Z₁` and infinitely many
  contain `Z₂`, the cone contains the cone over `Z₁ ⊕ Z₂`;
* `SCone.emb_of_eventually`, `sigma_emb_of_eventually`: if almost all blocks are small, the cone
  (the disjoint sum) is small up to finitely many blocks;
* `Cone.subset_dichotomy`, `sigma_subset_dichotomy`: the resulting dichotomies for subspaces;
* `Cone.frequently_of_emb_scone`: a cone over a countable family of cones embedded in a cone over
  blocks forces infinitely many blocks to contain the family.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section clopen

variable {X S S' : Type*} [TopologicalSpace X] [TopologicalSpace S] [TopologicalSpace S']

/-- An embedding into a sum splits the domain into two clopen pieces, one for each summand. -/
theorem exists_isClopen_of_emb_sum (h : X ≼ S ⊕ S') :
    ∃ U : Set X, IsClopen U ∧ (U ≼ S) ∧ ((Uᶜ : Set X) ≼ S') := by
  obtain ⟨f, hf⟩ := h
  refine ⟨f ⁻¹' range Sum.inl, ⟨isClosed_range_inl.preimage hf.continuous,
    isOpen_range_inl.preimage hf.continuous⟩, ?_, ?_⟩
  · exact (emb_set_of_forall_mem (hf.comp IsEmbedding.subtypeVal) (range Sum.inl)
      fun x ↦ x.2).trans (emb_of_range IsOpenEmbedding.inl.isEmbedding)
  · refine (emb_set_of_forall_mem (hf.comp IsEmbedding.subtypeVal) (range Sum.inr)
      fun x ↦ ?_).trans (emb_of_range IsOpenEmbedding.inr.isEmbedding)
    rw [← compl_range_inl]
    exact x.2

/-- Two countable families of cones embedded in a sum embed in the left summand, unless one of
the families embeds in the right summand. -/
theorem omega_sum_emb_left {Z Z' : Type u} [TopologicalSpace Z] [TopologicalSpace Z']
    (h : (Σ _ : ℕ, Cone Z) ⊕ (Σ _ : ℕ, Cone Z') ≼ S ⊕ S') (h1 : ¬ ((Σ _ : ℕ, Cone Z) ≼ S'))
    (h2 : ¬ ((Σ _ : ℕ, Cone Z') ≼ S')) : (Σ _ : ℕ, Cone Z) ⊕ (Σ _ : ℕ, Cone Z') ≼ S := by
  obtain ⟨U, hU, hUS, hUc⟩ := exists_isClopen_of_emb_sum h
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces U
  refine ((Emb.sum ?_ ?_).trans (Emb.of_homeomorph e.symm)).trans hUS
  · have hcl : IsClopen (Sum.inl ⁻¹' U : Set (Σ _ : ℕ, Cone Z)) := hU.preimage continuous_inl
    rcases Cone.omega_emb_sum (emb_sum_of_isClopen hcl) with h' | h'
    · exact h'
    · refine absurd ((h'.trans ?_).trans hUc) h1
      exact emb_set_of_forall_mem (f := fun x : ((Sum.inl ⁻¹' U)ᶜ : Set (Σ _ : ℕ, Cone Z)) ↦
        (Sum.inl x.1 : (Σ _ : ℕ, Cone Z) ⊕ (Σ _ : ℕ, Cone Z')))
        (IsOpenEmbedding.inl.isEmbedding.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2
  · have hcl : IsClopen (Sum.inr ⁻¹' U : Set (Σ _ : ℕ, Cone Z')) := hU.preimage continuous_inr
    rcases Cone.omega_emb_sum (emb_sum_of_isClopen hcl) with h' | h'
    · exact h'
    · refine absurd ((h'.trans ?_).trans hUc) h2
      exact emb_set_of_forall_mem (f := fun x : ((Sum.inr ⁻¹' U)ᶜ : Set (Σ _ : ℕ, Cone Z')) ↦
        (Sum.inr x.1 : (Σ _ : ℕ, Cone Z) ⊕ (Σ _ : ℕ, Cone Z')))
        (IsOpenEmbedding.inr.isEmbedding.comp IsEmbedding.subtypeVal) Uᶜ fun x ↦ x.2

end clopen

section finite

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- One copy embeds in a single copy indexed by `Fin 1`. -/
theorem emb_fin_one : X ≼ Σ _ : Fin 1, X :=
  ⟨fun x ↦ (⟨0, x⟩ : Σ _ : Fin 1, X), IsEmbedding.sigmaMk (σ := fun _ : Fin 1 ↦ X) (i := 0)⟩

/-- Finite sums of copies of `Z` add up. -/
theorem sum_emb_fin_sigma {a b : ℕ} (h₁ : X ≼ Σ _ : Fin a, Z) (h₂ : Y ≼ Σ _ : Fin b, Z) :
    X ⊕ Y ≼ Σ _ : Fin (a + b), Z := by
  refine (Emb.sum h₁ h₂).trans
    ⟨Sum.elim (fun p ↦ (⟨Fin.castAdd b p.1, p.2⟩ : Σ _ : Fin (a + b), Z))
      (fun p ↦ ⟨Fin.natAdd a p.1, p.2⟩),
    isEmbedding_sum_of_index _ ?_ ?_ (fun p ↦ decide ((p.1 : ℕ) < a)) ?_ (fun p ↦ by simp)
      (fun p ↦ by simp)⟩
  · exact (isEmbedding_sigmaMap (σ := fun _ : Fin a ↦ Z) (τ := fun _ : Fin (a + b) ↦ Z)
      (f₁ := Fin.castAdd b) (f₂ := fun _ z ↦ z) (Fin.castAdd_injective a b)).mpr
      fun _ ↦ IsEmbedding.id
  · exact (isEmbedding_sigmaMap (σ := fun _ : Fin b ↦ Z) (τ := fun _ : Fin (a + b) ↦ Z)
      (f₁ := Fin.natAdd a) (f₂ := fun _ z ↦ z) (Fin.natAdd_injective b a)).mpr
      fun _ ↦ IsEmbedding.id
  · exact continuous_sigma fun n ↦
      (continuous_const : Continuous fun _ : Z ↦ decide ((n : ℕ) < a))

/-- Countably many copies of a sum embed in the sum of countably many copies. -/
theorem sigma_nat_sum_emb : (Σ _ : ℕ, X ⊕ Y) ≼ (Σ _ : ℕ, X) ⊕ (Σ _ : ℕ, Y) := by
  refine ⟨fun p ↦ Sum.map (fun x ↦ (⟨p.1, x⟩ : Σ _ : ℕ, X)) (fun y ↦ (⟨p.1, y⟩ : Σ _ : ℕ, Y)) p.2,
    isEmbedding_sigma_of_index (X := fun _ : ℕ ↦ X ⊕ Y) _ (fun n ↦ ?_)
      (Sum.elim (fun q ↦ q.1) (fun q ↦ q.1)) ?_ ?_⟩
  · exact isEmbedding_sumMap (IsEmbedding.sigmaMk (σ := fun _ : ℕ ↦ X) (i := n))
      (IsEmbedding.sigmaMk (σ := fun _ : ℕ ↦ Y) (i := n))
  · exact Continuous.sumElim
      (continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : X ↦ n))
      (continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : Y ↦ n))
  · rintro ⟨n, x | y⟩ <;> rfl

/-- An injective map between discrete spaces is an embedding. -/
theorem isEmbedding_of_discrete [DiscreteTopology X] [DiscreteTopology Y] {f : X → Y}
    (hf : Function.Injective f) : IsEmbedding f :=
  (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology hf
    fun _ _ ↦ isOpen_discrete _).isEmbedding

end finite

section eventually

variable {B : ℕ → Type u} [∀ n, TopologicalSpace (B n)] {V W Z : Type u} [TopologicalSpace V]
  [TopologicalSpace W] [TopologicalSpace Z]

/-- If almost all blocks embed in finite sums of copies of `W`, the cone over the blocks embeds in
finitely many copies of an ambient space `V` plus the cone over `W`. -/
theorem SCone.emb_of_eventually (hV : ∀ n, B n ≼ V)
    (h : ∀ᶠ n in atTop, ∃ k, B n ≼ Σ _ : Fin k, W) :
    ∃ J, SCone B ≼ (Σ _ : Fin J, V) ⊕ Cone W := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  have hJ' : ∀ n, ∃ k, B (n + J) ≼ Σ _ : Fin k, W := fun n ↦ hJ (n + J) (Nat.le_add_left J n)
  choose k hk using hJ'
  exact ⟨J, (SCone.emb_split J).trans (Emb.sum (Emb.sigma' fun i ↦ hV i)
    (SCone.emb_cone_of_blocks (X := fun n ↦ B (n + J)) k hk))⟩

/-- Dichotomy for cones over blocks. -/
theorem SCone.dichotomy (hV : ∀ n, B n ≼ V)
    (h : ∀ n, (Z ≼ B n) ∨ ∃ k, B n ≼ Σ _ : Fin k, W) :
    (Cone Z ≼ SCone B) ∨ ∃ J, SCone B ≼ (Σ _ : Fin J, V) ⊕ Cone W := by
  by_cases hf : ∃ᶠ n in atTop, Z ≼ B n
  · exact .inl (SCone.cone_emb_of_frequently hf)
  · refine .inr (SCone.emb_of_eventually hV ?_)
    filter_upwards [not_frequently.mp hf] with n hn
    exact (h n).resolve_left hn

/-- Dichotomy for subspaces of a cone that contain the top point. -/
theorem Cone.subset_dichotomy (S : Set (Cone V)) (htop : SCone.top ∈ S)
    (hd : ∀ B : Set V, (Z ≼ B) ∨ ∃ k, B ≼ Σ _ : Fin k, W) :
    (Cone Z ≼ S) ∨ ∃ J, S ≼ (Σ _ : Fin J, V) ⊕ Cone W := by
  obtain ⟨e⟩ := SCone.nonempty_homeomorph_of_top_mem S htop
  rcases SCone.dichotomy (B := fun n ↦ SCone.blockOf S n) (V := V) (W := W) (Z := Z)
    (fun n ↦ emb_subtype _) (fun n ↦ hd _) with h | ⟨J, h⟩
  · exact .inl (h.trans (Emb.of_homeomorph e.symm))
  · exact .inr ⟨J, (Emb.of_homeomorph e).trans h⟩

/-- If infinitely many blocks contain a copy of `Z`, the disjoint sum contains countably many
copies of `Z`. -/
theorem sigma_emb_of_frequently (h : ∃ᶠ n in atTop, Z ≼ B n) : (Σ _ : ℕ, Z) ≼ Σ n, B n := by
  obtain ⟨φ, hφ, hZ⟩ := extraction_of_frequently_atTop h
  choose f hf using hZ
  exact ⟨Sigma.map φ f, (isEmbedding_sigmaMap (σ := fun _ : ℕ ↦ Z) (τ := B) hφ.injective).mpr hf⟩

/-- If almost all blocks embed in `W`, the disjoint sum embeds in finitely many copies of an
ambient space `V` plus countably many copies of `W`. -/
theorem sigma_emb_of_eventually (hV : ∀ n, B n ≼ V) (h : ∀ᶠ n in atTop, B n ≼ W) :
    ∃ J, (Σ n, B n) ≼ (Σ _ : Fin J, V) ⊕ Σ _ : ℕ, W := by
  obtain ⟨J, hJ⟩ := eventually_atTop.mp h
  choose f hf using hV
  refine ⟨J, fun p ↦ if hp : p.1 < J then .inl ⟨⟨p.1, hp⟩, f p.1 p.2⟩
    else .inr ⟨p.1, (hJ p.1 (not_lt.mp hp)).choose p.2⟩,
    isEmbedding_sigma_of_index _ (fun n ↦ ?_) (Sum.elim (fun q ↦ (q.1 : ℕ)) (fun q ↦ q.1))
      (Continuous.sumElim
        (continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : V ↦ (n : ℕ)))
        (continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : W ↦ n))) fun p ↦ ?_⟩
  · by_cases hn : n < J
    · have : (fun x : B n ↦ (if hp : n < J then .inl ⟨⟨n, hp⟩, f n x⟩
          else .inr ⟨n, (hJ n (not_lt.mp hp)).choose x⟩ : (Σ _ : Fin J, V) ⊕ Σ _ : ℕ, W)) =
          fun x ↦ .inl ⟨⟨n, hn⟩, f n x⟩ := by
        funext x
        exact dif_pos hn
      rw [this]
      exact IsOpenEmbedding.inl.isEmbedding.comp
        ((IsEmbedding.sigmaMk (σ := fun _ : Fin J ↦ V) (i := ⟨n, hn⟩)).comp (hf n))
    · have : (fun x : B n ↦ (if hp : n < J then .inl ⟨⟨n, hp⟩, f n x⟩
          else .inr ⟨n, (hJ n (not_lt.mp hp)).choose x⟩ : (Σ _ : Fin J, V) ⊕ Σ _ : ℕ, W)) =
          fun x ↦ .inr ⟨n, (hJ n (not_lt.mp hn)).choose x⟩ := by
        funext x
        exact dif_neg hn
      rw [this]
      exact IsOpenEmbedding.inr.isEmbedding.comp
        ((IsEmbedding.sigmaMk (σ := fun _ : ℕ ↦ W) (i := n)).comp
          (hJ n (not_lt.mp hn)).choose_spec)
  · by_cases hp : p.1 < J
    · rw [dif_pos hp]
      rfl
    · rw [dif_neg hp]
      rfl

/-- Dichotomy for subspaces of a countable disjoint sum of copies of `V`. -/
theorem sigma_subset_dichotomy (S : Set (Σ _ : ℕ, V)) (hd : ∀ B : Set V, (Z ≼ B) ∨ (B ≼ W)) :
    ((Σ _ : ℕ, Z) ≼ S) ∨ ∃ J, S ≼ (Σ _ : Fin J, V) ⊕ Σ _ : ℕ, W := by
  obtain ⟨e⟩ := nonempty_homeomorph_sigma_traces S
  by_cases hf : ∃ᶠ n in atTop, Z ≼ (Sigma.mk (β := fun _ : ℕ ↦ V) n ⁻¹' S : Set V)
  · exact .inl ((sigma_emb_of_frequently hf).trans (Emb.of_homeomorph e.symm))
  · obtain ⟨J, h⟩ := sigma_emb_of_eventually
      (B := fun n ↦ (Sigma.mk (β := fun _ : ℕ ↦ V) n ⁻¹' S : Set V)) (V := V)
      (W := W) (fun n ↦ emb_subtype _) (by
        filter_upwards [not_frequently.mp hf] with n hn
        exact (hd _).resolve_left hn)
    exact .inr ⟨J, (Emb.of_homeomorph e).trans h⟩

end eventually

section pairs

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]

/-- Consecutive blocks can be merged in pairs. -/
theorem SCone.pair_emb : SCone (fun k ↦ X (2 * k) ⊕ X (2 * k + 1)) ≼ SCone X := by
  let G : (Σ k, X (2 * k) ⊕ X (2 * k + 1)) → Σ n, X n :=
    fun p ↦ Sum.elim (fun y ↦ ⟨2 * p.1, y⟩) (fun y ↦ ⟨2 * p.1 + 1, y⟩) p.2
  have hG : IsEmbedding G := by
    refine isEmbedding_sigma_of_index (X := fun k ↦ X (2 * k) ⊕ X (2 * k + 1)) G (fun k ↦ ?_)
      (fun q ↦ q.1 / 2)
      (continuous_sigma fun n ↦ (continuous_const : Continuous fun _ : X n ↦ n / 2)) ?_
    · exact isEmbedding_sum_of_index _ (IsEmbedding.sigmaMk (σ := X) (i := 2 * k))
        (IsEmbedding.sigmaMk (σ := X) (i := 2 * k + 1)) (fun q ↦ decide (q.1 = 2 * k))
        (continuous_sigma fun n ↦
          (continuous_const : Continuous fun _ : X n ↦ decide (n = 2 * k)))
        (fun _ ↦ by simp [G]) (fun _ ↦ by simp [G])
    · rintro ⟨k, y | y⟩
      · change 2 * k / 2 = k
        omega
      · change (2 * k + 1) / 2 = k
        omega
  refine ⟨SCone.lift G, SCone.isEmbedding_lift G hG (fun N ↦ ⟨N, ?_⟩) (fun M ↦ ⟨2 * M + 2, ?_⟩)⟩
  · rintro ⟨k, y | y⟩ hp
    · change N ≤ 2 * k
      have : N ≤ k := hp
      omega
    · change N ≤ 2 * k + 1
      have : N ≤ k := hp
      omega
  · rintro ⟨k, y | y⟩ hp
    · have : 2 * M + 2 ≤ 2 * k := hp
      change M ≤ k
      omega
    · have : 2 * M + 2 ≤ 2 * k + 1 := hp
      change M ≤ k
      omega

variable {Z₁ Z₂ : Type u} [TopologicalSpace Z₁] [TopologicalSpace Z₂]

/-- If infinitely many blocks contain a copy of `Z₁` and infinitely many contain a copy of `Z₂`,
the cone contains the cone over `Z₁ ⊕ Z₂`. -/
theorem SCone.cone_sum_emb_of_frequently (h₁ : ∃ᶠ n in atTop, Z₁ ≼ X n)
    (h₂ : ∃ᶠ n in atTop, Z₂ ≼ X n) : Cone (Z₁ ⊕ Z₂) ≼ SCone X := by
  have hstep : ∀ j a : ℕ, ∃ b, a < b ∧ (j % 2 = 0 → Z₁ ≼ X b) ∧ (j % 2 = 1 → Z₂ ≼ X b) := by
    intro j a
    rcases Nat.mod_two_eq_zero_or_one j with hj | hj
    · obtain ⟨b, hb, hZ⟩ := frequently_atTop'.mp h₁ a
      exact ⟨b, hb, fun _ ↦ hZ, fun h ↦ by omega⟩
    · obtain ⟨b, hb, hZ⟩ := frequently_atTop'.mp h₂ a
      exact ⟨b, hb, fun h ↦ by omega, fun _ ↦ hZ⟩
  choose nxt hnxt using hstep
  let m : ℕ → ℕ := fun j ↦ Nat.rec (nxt 0 0) (fun j prev ↦ nxt (j + 1) prev) j
  have hm : StrictMono m := strictMono_nat_of_lt_succ fun j ↦ (hnxt (j + 1) (m j)).1
  have hP : ∀ j, (j % 2 = 0 → Z₁ ≼ X (m j)) ∧ (j % 2 = 1 → Z₂ ≼ X (m j)) := by
    intro j
    cases j with
    | zero => exact (hnxt 0 0).2
    | succ j => exact (hnxt (j + 1) (m j)).2
  have hb : ∀ k, Z₁ ⊕ Z₂ ≼ X (m (2 * k)) ⊕ X (m (2 * k + 1)) := fun k ↦
    Emb.sum ((hP (2 * k)).1 (by omega)) ((hP (2 * k + 1)).2 (by omega))
  exact ((SCone.emb_of_blocks (X := fun _ ↦ Z₁ ⊕ Z₂)
    (Y := fun k ↦ X (m (2 * k)) ⊕ X (m (2 * k + 1))) hb).trans
    (SCone.pair_emb (X := fun n ↦ X (m n)))).trans (SCone.emb_subseq m hm)

end pairs

/-- A cone over a countable family of cones, embedded in a cone over blocks but in no single block,
forces infinitely many blocks to contain the family. -/
theorem Cone.frequently_of_emb_scone {Z : Type u} [TopologicalSpace Z] {Y : ℕ → Type u}
    [∀ n, TopologicalSpace (Y n)] (h : Cone (Σ _ : ℕ, Cone Z) ≼ SCone Y)
    (hn : ∀ n, ¬ (Cone (Σ _ : ℕ, Cone Z) ≼ Y n)) :
    ∃ᶠ n in atTop, (Σ _ : ℕ, Cone Z) ≼ Y n := by
  refine frequently_atTop.mpr fun N ↦ ?_
  rcases Cone.emb_sum (h.trans (SCone.emb_split N)) with h1 | h1
  · obtain ⟨i, hi⟩ := Cone.emb_sigma h1
    exact absurd hi (hn i)
  · rcases Cone.emb_scone h1 with ⟨n, h2⟩ | ⟨K, h2⟩
    · exact absurd h2 (hn (n + N))
    · obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma h2
      exact ⟨i + N, Nat.le_add_left N i, hi⟩

end Funktor.Open.P58
