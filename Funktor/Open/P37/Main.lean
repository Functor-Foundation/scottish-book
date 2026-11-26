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
import FormalConjectures.ScottishBook.«37»

/-!
# Scottish Book Problem 37 (α), (β): the maximal number of non-isomorphic rings of sets

For every infinite type `S` there are `2 ^ 2 ^ #S` pairwise non-isomorphic rings of subsets of `S`
(`general`). With `S = ℝ` this is part (α) (`part_a`), with `S = ℕ` part (β) (`main`).

* `hset Y` (`Y : Set S`): a Hausdorff-type family of subsets of `Finset S × Finset (Finset S)`; no
  member is almost contained in a finite union of other members (`hset_diff_infinite`).
* `ideal A X`: the sets almost contained in a finite union of sets `A x`, `x ∈ X`; a ring of sets
  containing all finite sets, and `X ↦ ideal A X` is injective.
* An isomorphism between rings of sets containing all singletons is induced by a permutation of `S`.
* Counting: the orbit of a ring under permutations has at most `2 ^ #S` elements.
-/

namespace Funktor.Open.P37

open ScottishBook37 Set Cardinal

universe u

variable {S : Type u}

/-- A Hausdorff-type family on `Finset S × Finset (Finset S)`: the pair `(F, 𝒢)` belongs to
`hset Y` when the trace of `Y` on `F` is a member of `𝒢`. -/
def hset (Y : Set S) : Set (Finset S × Finset (Finset S)) :=
  {p | ∃ G ∈ p.2, (G : Set S) = Y ∩ ↑p.1}

theorem hset_diff_infinite [Infinite S] {Z : Set S} {ℱ : Finset (Set S)} (hZ : Z ∉ ℱ) :
    (hset Z \ ⋃ Y ∈ ℱ, hset Y).Infinite := by
  classical
  have hsep : ∀ Y ∈ ℱ, ∃ t, ¬(t ∈ Y ↔ t ∈ Z) := by
    intro Y hY
    by_contra h
    exact hZ ((Set.ext fun t ↦ not_not.mp (not_exists.mp h t) : Y = Z) ▸ hY)
  choose! t ht using hsep
  let F₀ : Finset S := ℱ.image t
  let G : Finset S → Finset S := fun F ↦ F.filter (· ∈ Z)
  let p : S → Finset S × Finset (Finset S) := fun s ↦ (insert s F₀, {G (insert s F₀)})
  have hGc : ∀ F : Finset S, (G F : Set S) = Z ∩ ↑F := by
    intro F
    ext x
    simp [G, and_comm]
  refine infinite_of_injOn_mapsTo (s := (↑F₀ : Set S)ᶜ) (f := p) ?_ ?_
    F₀.finite_toSet.infinite_compl
  · intro s hs s' _ h
    have h1 : insert s F₀ = insert s' F₀ := congrArg Prod.fst h
    have h2 : s ∈ insert s' F₀ := h1 ▸ Finset.mem_insert_self s F₀
    rcases Finset.mem_insert.mp h2 with h3 | h3
    · exact h3
    · exact absurd h3 hs
  · intro s _
    refine ⟨⟨G (insert s F₀), by simp [p], hGc _⟩, fun hmem ↦ ?_⟩
    obtain ⟨Y, hY, G', hG', hG'eq⟩ := mem_iUnion₂.mp hmem
    have hG'' : G' = G (insert s F₀) := by simpa [p] using hG'
    have heq : Z ∩ ↑(insert s F₀) = Y ∩ ↑(insert s F₀) := by
      rw [← hGc, ← hG'']
      exact hG'eq
    have htF : t Y ∈ (↑(insert s F₀) : Set S) := by
      rw [Finset.mem_coe]
      exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem t hY)
    have h4 := Set.ext_iff.mp heq (t Y)
    simp only [mem_inter_iff, htF, and_true] at h4
    exact ht Y hY h4.symm

/-- On every infinite type there is a family of sets indexed by all subsets, no member of which is
almost contained in a finite union of other members. -/
theorem exists_family (S : Type u) [Infinite S] :
    ∃ A : Set S → Set S, ∀ ℱ : Finset (Set S), ∀ Z ∉ ℱ, (A Z \ ⋃ Y ∈ ℱ, A Y).Infinite := by
  obtain ⟨e⟩ : Nonempty (S ≃ Finset S × Finset (Finset S)) := by
    rw [← Cardinal.eq, mk_prod, lift_id, lift_id, mk_finset_of_infinite (Finset S),
      mk_finset_of_infinite S, mul_eq_self (aleph0_le_mk S)]
  refine ⟨fun Y ↦ e ⁻¹' hset Y, fun ℱ Z hZ ↦ ?_⟩
  have h : (e ⁻¹' hset Z \ ⋃ Y ∈ ℱ, e ⁻¹' hset Y) = e ⁻¹' (hset Z \ ⋃ Y ∈ ℱ, hset Y) := by
    simp only [preimage_sdiff, preimage_iUnion]
  rw [h]
  exact (hset_diff_infinite hZ).preimage (by simp [e.surjective.range_eq])

variable {ι : Type*}

/-- The sets almost contained in a finite union of sets `A x` with index in `X`. -/
def ideal (A : ι → Set S) (X : Set ι) : Set (Set S) :=
  {s | ∃ F : Finset ι, ↑F ⊆ X ∧ (s \ ⋃ x ∈ F, A x).Finite}

theorem isRingOfSets_ideal (A : ι → Set S) (X : Set ι) : IsRingOfSets (ideal A X) := by
  classical
  rintro B ⟨F, hF, hB⟩ C ⟨F', hF', hC⟩
  refine ⟨⟨F ∪ F', by simpa using ⟨hF, hF'⟩, (hB.union hC).subset ?_⟩, ⟨F, hF, hB.subset ?_⟩⟩
  · rintro n ⟨hn | hn, hnot⟩
    · refine Or.inl ⟨hn, fun h ↦ hnot ?_⟩
      obtain ⟨x, hx, hnx⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨x, Finset.mem_union_left _ hx, hnx⟩
    · refine Or.inr ⟨hn, fun h ↦ hnot ?_⟩
      obtain ⟨x, hx, hnx⟩ := mem_iUnion₂.mp h
      exact mem_iUnion₂.mpr ⟨x, Finset.mem_union_right _ hx, hnx⟩
  · exact fun n hn ↦ ⟨hn.1.1, hn.2⟩

theorem finite_mem_ideal (A : ι → Set S) (X : Set ι) {s : Set S} (hs : s.Finite) :
    s ∈ ideal A X :=
  ⟨∅, by simp, hs.subset sdiff_subset⟩

theorem mem_ideal_iff {A : ι → Set S}
    (hA : ∀ F : Finset ι, ∀ z ∉ F, (A z \ ⋃ y ∈ F, A y).Infinite) {X : Set ι} {y : ι} :
    A y ∈ ideal A X ↔ y ∈ X := by
  constructor
  · rintro ⟨F, hF, hfin⟩
    by_contra hy
    exact hA F y (fun h ↦ hy (hF h)) hfin
  · intro hy
    refine ⟨{y}, by simpa using hy, ?_⟩
    simp

theorem ideal_injective {A : ι → Set S}
    (hA : ∀ F : Finset ι, ∀ z ∉ F, (A z \ ⋃ y ∈ F, A y).Infinite) :
    Function.Injective (ideal A) := by
  intro X Y h
  ext y
  rw [← mem_ideal_iff hA, ← mem_ideal_iff hA, h]

/- Isomorphisms between rings containing the singletons come from permutations. -/

theorem singleton_image {K L : Set (Set S)} (φ : K ≃ L)
    (hmono' : ∀ A B : L, (A : Set S) ⊆ B → (φ.symm A : Set S) ⊆ φ.symm B)
    (h0 : ∀ A : K, (A : Set S) = ∅ → (φ A : Set S) = ∅)
    (h0' : ∀ A : L, (A : Set S) = ∅ → (φ.symm A : Set S) = ∅)
    (hLf : ∀ m : S, {m} ∈ L) (s : K) (n : S) (hs : (s : Set S) = {n}) :
    ∃ m, (φ s : Set S) = {m} := by
  have hne : (φ s : Set S).Nonempty := by
    by_contra hem
    have h := h0' (φ s) (not_nonempty_iff_eq_empty.mp hem)
    rw [Equiv.symm_apply_apply, hs] at h
    exact singleton_ne_empty n h
  obtain ⟨m, hm⟩ := hne
  have hsub : (φ.symm ⟨{m}, hLf m⟩ : Set S) ⊆ {n} := by
    have h := hmono' ⟨{m}, hLf m⟩ (φ s) (singleton_subset_iff.mpr hm)
    rwa [Equiv.symm_apply_apply, hs] at h
  have hne' : (φ.symm ⟨{m}, hLf m⟩ : Set S).Nonempty := by
    by_contra hem
    have h := h0 (φ.symm ⟨{m}, hLf m⟩) (not_nonempty_iff_eq_empty.mp hem)
    rw [Equiv.apply_symm_apply] at h
    exact singleton_ne_empty m h
  have heq : (φ.symm ⟨{m}, hLf m⟩ : Set S) = {n} :=
    (subset_singleton_iff_eq.mp hsub).resolve_left hne'.ne_empty
  have hs' : φ.symm ⟨{m}, hLf m⟩ = s := Subtype.ext (heq.trans hs.symm)
  refine ⟨m, ?_⟩
  rw [← hs', Equiv.apply_symm_apply]

theorem exists_perm_of_ringIso [Nonempty S] {K L : Set (Set S)} (hK : IsRingOfSets K)
    (hKf : ∀ n : S, {n} ∈ K) (hLf : ∀ n : S, {n} ∈ L) (h : RingIso K L) :
    ∃ π : Equiv.Perm S, L = (fun A : Set S ↦ π '' A) '' K := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨a⟩ := ‹Nonempty S›
  have hK0 : (∅ : Set S) ∈ K := by simpa using (hK _ (hKf a) _ (hKf a)).2
  have h0 : ∀ A : K, (A : Set S) = ∅ → (φ A : Set S) = ∅ := by
    intro A hA
    have h := (hφ A A A).2 (by rw [hA]; simp)
    simpa using h
  have hmono : ∀ A B : K, (A : Set S) ⊆ B → (φ A : Set S) ⊆ φ B := by
    intro A B hAB
    have h := (hφ A B B).1 (union_eq_right.mpr hAB).symm
    rw [h]
    exact subset_union_left
  have hmono' : ∀ A B : L, (A : Set S) ⊆ B → (φ.symm A : Set S) ⊆ φ.symm B := by
    intro A B hAB
    have h := (hφ (φ.symm A) (φ.symm B)
      ⟨(φ.symm A : Set S) ∪ φ.symm B, (hK _ (φ.symm A).2 _ (φ.symm B).2).1⟩).1 rfl
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, union_eq_right.mpr hAB] at h
    have hD : φ ⟨(φ.symm A : Set S) ∪ φ.symm B, (hK _ (φ.symm A).2 _ (φ.symm B).2).1⟩ = B :=
      Subtype.ext h
    have hD' := congrArg φ.symm hD
    rw [Equiv.symm_apply_apply] at hD'
    rw [← hD']
    exact subset_union_left
  have h0' : ∀ A : L, (A : Set S) = ∅ → (φ.symm A : Set S) = ∅ := by
    intro A hA
    have h : φ ⟨∅, hK0⟩ = A := Subtype.ext ((h0 ⟨∅, hK0⟩ rfl).trans hA.symm)
    rw [← h, Equiv.symm_apply_apply]
  have hπ : ∀ n, ∃ m, (φ ⟨{n}, hKf n⟩ : Set S) = {m} := fun n ↦
    singleton_image φ hmono' h0 h0' hLf _ n rfl
  have hσ : ∀ m, ∃ n, (φ.symm ⟨{m}, hLf m⟩ : Set S) = {n} := fun m ↦
    singleton_image φ.symm (fun A B hAB ↦ by rw [Equiv.symm_symm]; exact hmono A B hAB) h0'
      (fun A hA ↦ by rw [Equiv.symm_symm]; exact h0 A hA) hKf _ m rfl
  choose π hπ using hπ
  choose σ hσ using hσ
  have hl : ∀ n, σ (π n) = n := by
    intro n
    have h1 : φ ⟨{n}, hKf n⟩ = ⟨{π n}, hLf (π n)⟩ := Subtype.ext (hπ n)
    have h2 := hσ (π n)
    rw [← h1, Equiv.symm_apply_apply] at h2
    exact (singleton_injective h2).symm
  have hr : ∀ m, π (σ m) = m := by
    intro m
    have h1 : φ.symm ⟨{m}, hLf m⟩ = ⟨{σ m}, hKf (σ m)⟩ := Subtype.ext (hσ m)
    have h2 := hπ (σ m)
    rw [← h1, Equiv.apply_symm_apply] at h2
    exact (singleton_injective h2).symm
  have key : ∀ A : K, (φ A : Set S) = π '' A := by
    intro A
    ext m
    constructor
    · intro hm
      have h := hmono' ⟨{m}, hLf m⟩ (φ A) (singleton_subset_iff.mpr hm)
      rw [hσ m, Equiv.symm_apply_apply] at h
      exact ⟨σ m, singleton_subset_iff.mp h, hr m⟩
    · rintro ⟨n, hn, rfl⟩
      have h := hmono ⟨{n}, hKf n⟩ A (singleton_subset_iff.mpr hn)
      rw [hπ n] at h
      exact singleton_subset_iff.mp h
  refine ⟨⟨π, σ, hl, hr⟩, ?_⟩
  ext B
  constructor
  · intro hB
    refine ⟨φ.symm ⟨B, hB⟩, (φ.symm ⟨B, hB⟩).2, ?_⟩
    change π '' (φ.symm ⟨B, hB⟩ : Set S) = B
    rw [← key, Equiv.apply_symm_apply]
  · rintro ⟨A, hA, rfl⟩
    change π '' A ∈ L
    rw [← key ⟨A, hA⟩]
    exact (φ ⟨A, hA⟩).2

/- Orbits under permutations and the counting argument. -/

/-- The image of a family of sets under a permutation of `S`. -/
def act (π : Equiv.Perm S) (K : Set (Set S)) : Set (Set S) := (fun A : Set S ↦ π '' A) '' K

theorem act_one (K : Set (Set S)) : act 1 K = K := by
  simp [act]

theorem act_mul (π σ : Equiv.Perm S) (K : Set (Set S)) : act (π * σ) K = act π (act σ K) := by
  simp only [act, image_image, Equiv.Perm.coe_mul, image_comp]

/-- The orbit of a family under permutations of `S`. -/
def orbit (K : Set (Set S)) : Set (Set (Set S)) := range fun π : Equiv.Perm S ↦ act π K

theorem mem_orbit_self (K : Set (Set S)) : K ∈ orbit K := ⟨1, act_one K⟩

theorem orbit_eq {K L : Set (Set S)} (h : L ∈ orbit K) : orbit L = orbit K := by
  obtain ⟨π, rfl⟩ := h
  ext M
  constructor
  · rintro ⟨σ, rfl⟩
    exact ⟨σ * π, act_mul σ π K⟩
  · rintro ⟨σ, rfl⟩
    refine ⟨σ * π⁻¹, ?_⟩
    change act (σ * π⁻¹) (act π K) = act σ K
    rw [act_mul, ← act_mul π⁻¹ π, inv_mul_cancel, act_one]

theorem mk_orbit_le [Infinite S] (K : Set (Set S)) : #(orbit K) ≤ 2 ^ #S :=
  mk_range_le.trans mk_perm_eq_two_power.le

/-- On every infinite set `S` there are `2 ^ 2 ^ #S` pairwise non-isomorphic rings of sets, the
maximal possible number. -/
theorem general (S : Type u) [Infinite S] :
    ∃ 𝒢 : Set (Set (Set S)), #𝒢 = 2 ^ (2 ^ #S : Cardinal.{u}) ∧ (∀ K ∈ 𝒢, IsRingOfSets K) ∧
      ∀ K ∈ 𝒢, ∀ L ∈ 𝒢, RingIso K L → K = L := by
  classical
  obtain ⟨A, hA⟩ := exists_family S
  have hF0 : #(range (ideal A)) = 2 ^ (2 ^ #S : Cardinal.{u}) := by
    rw [mk_range_eq _ (ideal_injective hA), mk_set, mk_set]
  have hprop : ∀ K ∈ range (ideal A), IsRingOfSets K ∧ ∀ n : S, {n} ∈ K := by
    rintro K ⟨X, rfl⟩
    exact ⟨isRingOfSets_ideal A X, fun n ↦ finite_mem_ideal A X (finite_singleton n)⟩
  -- a representative of each orbit that meets `range (ideal A)`
  let pick : Set (Set (Set S)) → Set (Set S) := fun 𝒪 ↦
    if h : (𝒪 ∩ range (ideal A)).Nonempty then h.some else ∅
  have hrep : ∀ K ∈ range (ideal A), pick (orbit K) ∈ orbit K ∩ range (ideal A) := by
    intro K hK
    have hne : (orbit K ∩ range (ideal A)).Nonempty := ⟨K, mem_orbit_self K, hK⟩
    simp only [pick, dif_pos hne]
    exact hne.some_mem
  refine ⟨(fun K ↦ pick (orbit K)) '' range (ideal A), le_antisymm ?_ ?_, ?_, ?_⟩
  · exact mk_image_le.trans hF0.le
  · by_contra hlt
    rw [not_le] at hlt
    have hfib : ∀ G : ((fun K ↦ pick (orbit K)) '' range (ideal A)),
        #((fun K : range (ideal A) ↦ (⟨pick (orbit K), mem_image_of_mem _ K.2⟩ :
          ((fun K ↦ pick (orbit K)) '' range (ideal A)))) ⁻¹' {G}) ≤ 2 ^ #S := by
      intro G
      refine le_trans ?_ (mk_orbit_le (G : Set (Set S)))
      refine mk_le_of_injective (f := fun K ↦ ⟨(K : range (ideal A)), ?_⟩) ?_
      · have hK : pick (orbit (K : range (ideal A))) = G := congrArg Subtype.val K.2
        have h1 := (hrep _ (K : range (ideal A)).2).1
        rw [hK] at h1
        rw [orbit_eq h1]
        exact mem_orbit_self _
      · intro K K' hKK'
        exact Subtype.ext (Subtype.ext (Subtype.mk.inj hKK'))
    have h1 := mk_le_mk_mul_of_mk_preimage_le _ hfib
    rw [hF0] at h1
    exact absurd h1 (not_le.mpr (mul_lt_of_lt
      ((aleph0_le_mk S).trans ((cantor _).le.trans (cantor _).le)) hlt (cantor _)))
  · rintro K ⟨K0, hK0, rfl⟩
    exact (hprop _ (hrep K0 hK0).2).1
  · rintro K ⟨K0, hK0, rfl⟩ L ⟨L0, hL0, rfl⟩ hiso
    obtain ⟨π, hπ⟩ := exists_perm_of_ringIso (hprop _ (hrep K0 hK0).2).1
      (hprop _ (hrep K0 hK0).2).2 (hprop _ (hrep L0 hL0).2).2 hiso
    have h1 : pick (orbit L0) ∈ orbit (pick (orbit K0)) := ⟨π, hπ.symm⟩
    have e1 : orbit (pick (orbit K0)) = orbit K0 := orbit_eq (hrep K0 hK0).1
    have e2 : orbit (pick (orbit L0)) = orbit L0 := orbit_eq (hrep L0 hL0).1
    have e3 : orbit (pick (orbit L0)) = orbit (pick (orbit K0)) := orbit_eq h1
    have e4 : orbit K0 = orbit L0 := by rw [← e1, ← e2, e3]
    change pick (orbit K0) = pick (orbit L0)
    rw [e4]

/-- Part (α) of Problem 37, as stated in `FormalConjectures/ScottishBook/37.lean`. -/
theorem part_a : type_of% @scottish_book_37.parts.a := by
  simpa only [mk_real] using general ℝ

/-- Part (β) of Problem 37, as stated in `FormalConjectures/ScottishBook/37.lean`. -/
theorem main : type_of% @scottish_book_37.parts.b := by
  simpa only [mk_nat, two_power_aleph0] using general ℕ

end Funktor.Open.P37
