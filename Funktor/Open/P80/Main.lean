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
import FormalConjectures.ScottishBook.«80»

/-!
# Scottish Book Problem 80, step (a), in every metric space

If `R` is an `F_σ` set that is not closed, then `R^ω` is an `F_σδ` set that is not an `F_σ` set.

The commentary in the 2015 edition proves this for compact `E`, where the projections of closed
subsets of `E^ω` are compact. In general we first choose a sequence `u` in `R` converging to a point
`x ∉ R` and work inside `K^ω`, where `K = {x} ∪ {u k}` is compact: if `R^ω = ⋃ T m` with `T m`
closed, then for every `m` some `u k` is not the `m`-th coordinate of any point of `T m ∩ K^ω`
(otherwise a cluster point of such points would lie in `T m ⊆ R^ω` and have `m`-th coordinate `x`),
and the diagonal sequence `m ↦ u (k m)` lies in `R^ω` but in no `T m`.

Completeness of `E` is not used.

For the later steps of Problem 80 (higher Borel classes) the file contains only the elementary
reduction (`seqs_notMem_F_of_reductions`): if countably many continuous preimages of `R` have an
intersection that is not of class `F k`, then `R^ω` is not of class `F k`. For a Borel set `R` in a
Polish space `E` the required preimages are supplied by the theorem of Louveau and Saint Raymond
(Trans. Amer. Math. Soc. 304 (1987), 431–467), which is not formalised here; so the steps of the
problem that concern `R^ω` have a positive answer for separable complete `E` by known theory.
-/

namespace Funktor.Open.P80

open ScottishBook80 Set Filter Topology

variable {X : Type*} [TopologicalSpace X]

theorem mem_F_one {s : Set X} :
    s ∈ F 1 ↔ ∃ t : ℕ → Set X, (∀ n, IsClosed (t n)) ∧ s = ⋃ n, t n := by
  simp [F]

theorem mem_F_two {s : Set X} :
    s ∈ F 2 ↔ ∃ t : ℕ → Set X, (∀ n, t n ∈ F 1) ∧ s = ⋂ n, t n := by
  simp [F]

/-- The upper estimate: if `R` is an `F_σ` set, then `R^ω` is an `F_σδ` set. -/
theorem seqs_mem_F_two {E : Type*} [TopologicalSpace E] {R : Set E} (h1 : R ∈ F 1) :
    seqs R ∈ F 2 := by
  obtain ⟨t, ht, rfl⟩ := mem_F_one.mp h1
  refine mem_F_two.mpr ⟨fun n ↦ (fun x : ℕ → E ↦ x n) ⁻¹' (⋃ k, t k), fun n ↦ ?_, ?_⟩
  · refine mem_F_one.mpr ⟨fun k ↦ (fun x : ℕ → E ↦ x n) ⁻¹' t k, fun k ↦ ?_, ?_⟩
    · exact (ht k).preimage (continuous_apply n)
    · simp [Set.preimage_iUnion]
  · ext x
    simp [seqs, Set.mem_pi]

/-- The lower estimate: if `R` is not closed, then `R^ω` is not an `F_σ` set. -/
theorem seqs_notMem_F_one {E : Type*} [MetricSpace E] {R : Set E} (h0 : ¬ IsClosed R) :
    seqs R ∉ F 1 := by
  intro h
  obtain ⟨T, hT, hRT⟩ := mem_F_one.mp h
  obtain ⟨x, hxc, hxR⟩ : ∃ x ∈ closure R, x ∉ R := by
    by_contra hne
    push Not at hne
    exact h0 (closure_subset_iff_isClosed.mp hne)
  obtain ⟨u, huR, hux⟩ := mem_closure_iff_seq_limit.mp hxc
  have hKc : IsCompact (insert x (range u)) := hux.isCompact_insert_range
  have hpi : IsCompact (Set.pi univ fun _ : ℕ ↦ insert x (range u)) :=
    isCompact_univ_pi fun _ ↦ hKc
  have key : ∀ m, ∃ k, ∀ y ∈ T m, (∀ j, y j ∈ insert x (range u)) → y m ≠ u k := by
    intro m
    by_contra hcon
    push Not at hcon
    choose y hyT hyK hym using hcon
    have hle : map y atTop ≤ 𝓟 (Set.pi univ fun _ : ℕ ↦ insert x (range u)) := by
      rw [le_principal_iff]
      exact Filter.mem_map.mpr (Eventually.of_forall fun k ↦ fun j _ ↦ hyK k j)
    obtain ⟨z, -, hz⟩ := hpi.exists_clusterPt hle
    have hzT : z ∈ T m := by
      refine isClosed_iff_clusterPt.mp (hT m) z (hz.mono ?_)
      rw [le_principal_iff]
      exact Filter.mem_map.mpr (Eventually.of_forall hyT)
    have hcomp : (fun y : ℕ → E ↦ y m) ∘ y = u := funext hym
    have hzm : z m = x :=
      eq_of_nhds_neBot (hz.map (continuous_apply m).continuousAt
        (tendsto_map'_iff.mpr (hcomp ▸ hux)))
    have hzR : z ∈ seqs R := hRT ▸ mem_iUnion.mpr ⟨m, hzT⟩
    exact hxR (hzm ▸ hzR m (mem_univ m))
  choose k hk using key
  have hd : (fun m ↦ u (k m)) ∈ seqs R := fun m _ ↦ huR (k m)
  rw [hRT] at hd
  obtain ⟨m, hm⟩ := mem_iUnion.mp hd
  exact hk m _ hm (fun j ↦ mem_insert_of_mem _ (mem_range_self _)) rfl

/-- Step (a) of Scottish Book Problem 80, as stated in `FormalConjectures/ScottishBook/80.lean`. -/
theorem main : type_of% @scottish_book_80.parts.a := by
  intro E _ _ R h1 h0
  exact ⟨seqs_mem_F_two h1, seqs_notMem_F_one h0⟩

/-- The compact case, as stated in `FormalConjectures/ScottishBook/80.lean`. -/
theorem compact : type_of% @scottish_book_80.variants.compact := by
  intro E _ _ R h1 h0
  exact ⟨seqs_mem_F_two h1, seqs_notMem_F_one h0⟩

/- The literal reading of the second step. -/

theorem mem_F_two_of_countable {ι : Type*} [Countable ι] [Nonempty ι] (t : ι → Set X)
    (ht : ∀ i, t i ∈ F 1) : (⋂ i, t i) ∈ F 2 := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  exact mem_F_two.mpr ⟨fun n ↦ t (e n), fun n ↦ ht (e n), (he.iInter_comp t).symm⟩

theorem preimage_mem_F_one {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f)
    {s : Set X} (hs : s ∈ F 1) : f ⁻¹' s ∈ F 1 := by
  obtain ⟨t, ht, rfl⟩ := mem_F_one.mp hs
  exact mem_F_one.mpr ⟨fun n ↦ f ⁻¹' t n, fun n ↦ (ht n).preimage hf, by simp [Set.preimage_iUnion]⟩

/-- The set of sequences that are eventually equal to `r₀` is an `F_σ` set. -/
theorem eventually_eq_mem_F_one {E : Type*} [TopologicalSpace E] [T1Space E] (r₀ : E) :
    {x : ℕ → E | ∃ N, ∀ n ≥ N, x n = r₀} ∈ F 1 := by
  refine mem_F_one.mpr ⟨fun N ↦ {x | ∀ n ≥ N, x n = r₀}, fun N ↦ ?_, ?_⟩
  · have : {x : ℕ → E | ∀ n ≥ N, x n = r₀} =
        ⋂ n, ⋂ (_ : n ≥ N), (fun x : ℕ → E ↦ x n) ⁻¹' {r₀} := by
      ext x
      simp
    change IsClosed {x : ℕ → E | ∀ n ≥ N, x n = r₀}
    rw [this]
    exact isClosed_iInter fun n ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_apply n)
  · ext x
    simp

/-- The literal reading of the second step, as stated in
`FormalConjectures/ScottishBook/80.lean`. -/
theorem b_literal : type_of% @scottish_book_80.variants.b_literal := by
  intro E _ _ R r₀ h2
  obtain ⟨a, ha, rfl⟩ := mem_F_two.mp h2
  have hset : finSeqs (⋂ j, a j) r₀ = ⋂ o : Option (ℕ × ℕ),
      o.elim {x : ℕ → E | ∃ N, ∀ n ≥ N, x n = r₀} fun p ↦ (fun x : ℕ → E ↦ x p.1) ⁻¹' a p.2 := by
    ext x
    simp only [finSeqs, Set.mem_ofPred_eq, mem_iInter, Set.iInter_option, Option.elim_none,
      Option.elim_some, mem_inter_iff, mem_preimage, Prod.forall]
    tauto
  rw [hset]
  refine mem_F_two_of_countable _ fun o ↦ ?_
  cases o with
  | none => exact eventually_eq_mem_F_one r₀
  | some p => exact preimage_mem_F_one (continuous_apply p.1) (ha p.2)

/- The reduction behind the higher steps. -/

/-- Continuous preimages preserve every class `F k`. -/
theorem preimage_mem_F {Y : Type*} [TopologicalSpace Y] {f : Y → X} (hf : Continuous f) :
    ∀ (k : ℕ) {s : Set X}, s ∈ F k → f ⁻¹' s ∈ F k
  | 0, _, hs => IsClosed.preimage hf hs
  | k + 1, s, hs => by
    by_cases hk : Even k
    · simp only [F, if_pos hk, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨fun n ↦ f ⁻¹' t n, fun n ↦ preimage_mem_F hf k (ht n), Set.preimage_iUnion⟩
    · simp only [F, if_neg hk, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨t, ht, rfl⟩ := hs
      exact ⟨fun n ↦ f ⁻¹' t n, fun n ↦ preimage_mem_F hf k (ht n), Set.preimage_iInter⟩

/-- If `R^ω` is of class `F k`, then so is every countable intersection of continuous preimages
of `R`. -/
theorem iInter_preimage_mem_F {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z] {R : Set E}
    (u : ℕ → Z → E) (hu : ∀ n, Continuous (u n)) {k : ℕ} (h : seqs R ∈ F k) :
    (⋂ n, u n ⁻¹' R) ∈ F k := by
  have hset : (⋂ n, u n ⁻¹' R) = (fun z n ↦ u n z) ⁻¹' seqs R := by
    ext z
    simp [seqs]
  rw [hset]
  exact preimage_mem_F (continuous_pi hu) k h

/-- The elementary half of the higher steps of Problem 80: if the sets `S n ⊆ Z` are continuous
preimages of `R` and their intersection is not of class `F k`, then `R^ω` is not of class `F k`. -/
theorem seqs_notMem_F_of_reductions {E Z : Type*} [TopologicalSpace E] [TopologicalSpace Z]
    {R : Set E} {k : ℕ} (S : ℕ → Set Z)
    (hS : ∀ n, ∃ u : Z → E, Continuous u ∧ u ⁻¹' R = S n) (hk : (⋂ n, S n) ∉ F k) :
    seqs R ∉ F k := by
  choose u hu hSu using hS
  intro h
  refine hk ?_
  simpa only [hSu] using iInter_preimage_mem_F u hu h

end Funktor.Open.P80
