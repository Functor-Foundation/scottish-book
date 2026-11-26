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

public import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.SeparableRange
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Maps with the Baire property on Polish spaces are continuous on a comeagre set

Let `X` be a Polish space and `f : X → Y` a map into a (pseudo)metric space, not assumed
separable, such that the preimage of every open set has the Baire property. Then `f` is continuous
on a comeagre set (`exists_mem_residual_continuousOn_of_polishSpace`). For separable `Y` this is
elementary; in general it is a classical theorem of ZFC from the work on Kuratowski's problem
(see the references).

The proof:

* `Cardinal.exists_injective_forall_mem`: a family of sets, each at least as large as the index
  type, has an injective choice function (transfinite recursion along a well-order of initial
  type, `WellFounded.exists_forall_mem_diff_range`, with `Cardinal.nonempty_diff_of_mk_lt_mk`).
* `Cardinal.continuum_le_mk_image_of_isGδ` (perfect set theorem): a map that is continuous on a
  non-meagre `Gδ` subset `B` of a Polish space, with meagre fibres on `B`, takes at least continuum
  many values on `B` (via `Set.range_piecewise_const_eq_image`,
  `not_countable_image_of_forall_isMeagre_inter_preimage` and `Measurable.continuum_le_mk_range`:
  a Borel map from a Polish space with uncountable second-countable range takes continuum many
  values); `Cardinal.mk_setOf_isGδ_le_continuum`: a second-countable space has at most continuum
  many `Gδ` subsets.
* `isMeagre_iUnion_of_exists_mem_subset` (the combinatorial core): let `h` be constant on every
  `A i` and let `𝔅` be a family of at most continuum many sets, on each of which `h` takes at least
  continuum many values. If every non-meagre union of a subfamily contains a member of `𝔅`, then
  `⋃ i, A i` is meagre: choose distinct values `y B, w B ∈ h '' B`; neither the union of those
  `A i` on which `h` takes some value `y B` nor the union of the others contains a member of `𝔅`
  (`Cardinal.mk_prod_uLift_bool_le_continuum` counts the pairs of values,
  `Set.image_subset_of_subset_biUnion_preimage` locates the values of `h` on a subset of such a
  union).
* `isMeagre_iUnion_of_pairwise_disjoint` (**a Polish space has no Kuratowski partition**): if
  `A i` are pairwise disjoint meagre sets and every union of a subfamily has the Baire property,
  then the union of all `A i` is meagre. Send every point of `A i` to a chosen point of `A i`
  (`exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint`, built from
  `exists_forall_mem_eq_of_pairwise_disjoint`, `Set.preimage_inter_iUnion_eq_biUnion` and
  `BaireMeasurableSet.preimage_of_inter`); this map is continuous on a dense `Gδ` set `G`, and the
  combinatorial core applies to the non-meagre `Gδ` subsets of `G ∩ ⋃ i, A i`.
* `Metric.exists_sigma_disjoint_cover`: a simplified form of A. H. Stone's theorem, every cover by
  `ε`-balls has an open refinement that is a countable union of pairwise disjoint families.
  Every point gets the least centre of an `ε`-ball containing it
  (`WellFounded.exists_forall_mem_and_not_rel`); the `2⁻ⁿ`-neighbourhoods of the points with a
  given centre are pairwise disjoint (`Metric.disjoint_biUnion_ball_of_forall_not_rel`, combined
  via `Pairwise.of_trichotomous`).
* The continuity theorem: applying Stone's theorem for every radius `1 / (m + 1)`, `f` maps a
  comeagre set into a separable set (`Metric.isSeparable_iInter_iUnion_ball`), and a map with the
  Baire property that is separably valued on a comeagre set is continuous on a comeagre set
  (`exists_mem_residual_continuousOn_of_isSeparable_image`).

## Main statements

* `isMeagre_iUnion_of_pairwise_disjoint`: a Polish space has no Kuratowski partition.
* `exists_countable_isMeagre_iUnion_of_pairwise_disjoint`: the same without assuming that the
  pieces are meagre, outside countably many pieces.
* `exists_mem_residual_continuousOn_of_polishSpace`: the continuity theorem.

## References

* A. Emeryk, R. Frankiewicz, W. Kulpa, *On functions having the Baire property*, Bull. Acad. Polon.
  Sci. Sér. Sci. Math. 27 (1979), 489–491 (Čech complete spaces of weight at most continuum; the
  statement is quoted from the next reference).
* E. Grzegorek, I. Labuda, *Partitions into thin sets and forgotten theorems of Kunugi and
  Lusin-Novikov*, Colloq. Math. 155 (2019), 267–285.
* J. Brzuchowski, J. Cichoń, E. Grzegorek, C. Ryll-Nardzewski, *On the existence of nonmeasurable
  unions*, Bull. Acad. Polon. Sci. Sér. Sci. Math. 27 (1979), 447–448.
-/

public section

open Set Filter Function TopologicalSpace Topology Cardinal MeasureTheory

universe u

/- ### Injective choice functions -/

/-- If `#F < #s`, then `s \ F` is nonempty. -/
theorem Cardinal.nonempty_diff_of_mk_lt_mk {T : Type u} {s F : Set T} (h : #F < #s) :
    (s \ F).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
  exact h.not_ge (Cardinal.mk_le_mk_of_subset hne)

/-- **Transfinite choice of new points.** Let `r` be well-founded, and suppose that for every `i`
no family of points indexed by the `r`-predecessors of `i` covers `S i`. Then there is `g` with
`g i ∈ S i` different from every `g j` with `r j i`. -/
theorem WellFounded.exists_forall_mem_diff_range {ι T : Type*} {r : ι → ι → Prop}
    (wf : WellFounded r) {S : ι → Set T}
    (hS : ∀ i (v : {j // r j i} → T), (S i \ range v).Nonempty) :
    ∃ g : ι → T, ∀ i, g i ∈ S i \ range fun j : {j // r j i} => g j := by
  let step : ∀ i, (∀ j, r j i → T) → T := fun i rec => (hS i fun j => rec j j.2).some
  refine ⟨wf.fix step, fun i => ?_⟩
  rw [wf.fix_eq step i]
  exact (hS i _).some_mem

/-- A family of sets, each of cardinality at least that of the index type, has an injective choice
function. -/
theorem Cardinal.exists_injective_forall_mem {ι T : Type u} (S : ι → Set T)
    (hS : ∀ i, #ι ≤ #(S i)) : ∃ g : ι → T, Injective g ∧ ∀ i, g i ∈ S i := by
  obtain ⟨r, hr, hord⟩ := Cardinal.exists_ord_eq ι
  obtain ⟨g, hg⟩ := hr.wf.exists_forall_mem_diff_range fun i v =>
    nonempty_diff_of_mk_lt_mk <| (mk_range_le.trans_lt (card_typein_lt (r := r) i hord)).trans_le
      (hS i)
  refine ⟨g, fun i j hij => ?_, fun i => (hg i).1⟩
  by_contra hne
  rcases trichotomous_of r i j with h | h | h
  · exact (hg j).2 ⟨⟨i, h⟩, hij⟩
  · exact hne h
  · exact (hg i).2 ⟨⟨j, h⟩, hij.symm⟩

/-- Doubling a type of cardinality at most continuum keeps it of cardinality at most continuum. -/
theorem Cardinal.mk_prod_uLift_bool_le_continuum {α : Type u} (h : #α ≤ 𝔠) :
    #(α × ULift.{u} Bool) ≤ 𝔠 := by
  rw [mk_prod, lift_id, lift_id]
  calc #α * #(ULift.{u} Bool) ≤ 𝔠 * 𝔠 := by
        refine mul_le_mul' h ?_
        rw [mk_uLift, mk_bool]
        simpa using (nat_lt_continuum 2).le
    _ = 𝔠 := continuum_mul_self

section Cardinal

/- ### Auxiliary lemmas for the perfect set theorem -/

/-- A piecewise map equal to `f` on `s` and to the constant `f a` (with `a ∈ s`) off `s` has the
same range as `f` on `s`. -/
theorem Set.range_piecewise_const_eq_image {α β : Type*} {s : Set α}
    [∀ j, Decidable (j ∈ s)] {f : α → β} {a : α} (ha : a ∈ s) :
    range (s.piecewise f fun _ => f a) = f '' s := by
  rw [range_piecewise, union_eq_left]
  rintro _ ⟨x, -, rfl⟩
  exact mem_image_of_mem f ha

/-- If `B` is not meagre and every fibre of `h` meets `B` in a meagre set, then `h '' B` is
uncountable. -/
theorem not_countable_image_of_forall_isMeagre_inter_preimage {P T : Type*}
    [TopologicalSpace P] {h : P → T} {B : Set P} (hBm : ¬ IsMeagre B)
    (hfib : ∀ z, IsMeagre (B ∩ h ⁻¹' {z})) : ¬ (h '' B).Countable := fun hcount =>
  hBm <| (isMeagre_biUnion hcount fun z _ => hfib z).mono fun x hx =>
    mem_biUnion (mem_image_of_mem h hx) (show x ∈ B ∩ h ⁻¹' {h x} from ⟨hx, rfl⟩)

/-- A Borel measurable map from a Polish space to a Hausdorff space, with second-countable and
uncountable range, takes at least continuum many values. -/
theorem Measurable.continuum_le_mk_range {X T : Type*} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [TopologicalSpace T] [T2Space T] [MeasurableSpace T]
    [OpensMeasurableSpace T] {h : X → T} [SecondCountableTopology (range h)]
    (hh : Measurable h) (hunc : ¬ (range h).Countable) : 𝔠 ≤ #(range h) := by
  obtain ⟨φ, -, hφ⟩ := hh.exists_nat_bool_injective_comp hunc
  let ψ : (ℕ → Bool) → range h := fun a => ⟨h (φ a), mem_range_self _⟩
  have hψ : Injective ψ := fun a b hab => hφ (congrArg Subtype.val hab)
  simpa using Cardinal.lift_mk_le_lift_mk_of_injective hψ

/-- Let `B` be a non-meagre `Gδ` subset of a Polish space and `h` a map that is continuous on `B`
and whose fibres meet `B` in meagre sets. Then `h '' B` has at least continuum many points. -/
theorem Cardinal.continuum_le_mk_image_of_isGδ {P : Type*} [TopologicalSpace P] [PolishSpace P]
    {T : Type*} [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] {h : P → T}
    {B : Set P} (hBG : IsGδ B) (hBm : ¬ IsMeagre B) (hBcont : ContinuousOn h B)
    (hfib : ∀ z, IsMeagre (B ∩ h ⁻¹' {z})) : 𝔠 ≤ #(h '' B) := by
  classical
  obtain ⟨b₀, hb₀⟩ := nonempty_of_not_isMeagre hBm
  let : MeasurableSpace P := borel P
  have : BorelSpace P := ⟨rfl⟩
  let : MeasurableSpace T := borel T
  have : BorelSpace T := ⟨rfl⟩
  -- `h` on `B`, constant off `B`: a Borel map with range `h '' B`
  have hrange := range_piecewise_const_eq_image (f := h) hb₀
  have hmeas : Measurable (B.piecewise h fun _ => h b₀) :=
    hBcont.measurable_piecewise continuousOn_const hBG.measurableSet
  rw [← hrange]
  exact hmeas.continuum_le_mk_range
    (hrange ▸ not_countable_image_of_forall_isMeagre_inter_preimage hBm hfib)

/-- A second-countable space has at most continuum many `Gδ` subsets. -/
theorem Cardinal.mk_setOf_isGδ_le_continuum (Q : Type u) [TopologicalSpace Q]
    [SecondCountableTopology Q] : #{B : Set Q | IsGδ B} ≤ 𝔠 := by
  have hb : borel Q = MeasurableSpace.generateFrom (countableBasis Q) :=
    (isBasis_countableBasis Q).borel_eq_generateFrom
  have h1 : #{t : Set Q | MeasurableSet[MeasurableSpace.generateFrom (countableBasis Q)] t}
      ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((countable_countableBasis _).le_aleph0.trans aleph0_le_continuum)
  refine (Cardinal.mk_le_mk_of_subset ?_).trans h1
  intro B hB
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  exact hb ▸ hB.measurableSet

end Cardinal

section Baire

variable {X : Type u} [TopologicalSpace X]

/-- A comeagre set contains a comeagre `Gδ` set. -/
theorem exists_isGδ_subset_of_mem_residual {s : Set X} (hs : s ∈ residual X) :
    ∃ t ⊆ s, IsGδ t ∧ t ∈ residual X := by
  obtain ⟨S, hopen, hdense, hcount, hsub⟩ := mem_residual_iff.1 hs
  exact ⟨⋂₀ S, hsub, ⟨S, hopen, hcount, rfl⟩,
    (countable_sInter_mem hcount).2 fun u hu => residual_of_dense_open (hopen u hu) (hdense u hu)⟩

/-- A non-meagre set with the Baire property contains a non-meagre `Gδ` set. -/
theorem BaireMeasurableSet.exists_isGδ_subset_not_isMeagre {s : Set X}
    (hs : BaireMeasurableSet s) (hm : ¬ IsMeagre s) :
    ∃ B ⊆ s, IsGδ B ∧ ¬ IsMeagre B := by
  obtain ⟨u, hu, hsu⟩ := hs.residualEq_isOpen
  obtain ⟨t, ht, htG, htres⟩ := exists_isGδ_subset_of_mem_residual hsu.mem_iff
  refine ⟨u ∩ t, fun x hx => (ht hx.2).2 hx.1, hu.isGδ.inter htG, fun hB => hm ?_⟩
  have htc : IsMeagre tᶜ := by simpa [IsMeagre] using htres
  refine (hB.union htc).mono fun x hx => ?_
  by_cases hxt : x ∈ t
  · exact Or.inl ⟨(ht hxt).1 hx, hxt⟩
  · exact Or.inr hxt

/-- The intersection of a non-meagre set with a comeagre set is not meagre. -/
theorem not_isMeagre_inter_of_mem_residual {s t : Set X} (hs : ¬ IsMeagre s)
    (ht : t ∈ residual X) : ¬ IsMeagre (s ∩ t) := fun hm => hs <| by
  have htc : IsMeagre tᶜ := by simpa [IsMeagre] using ht
  refine (hm.union htc).mono fun x hx => ?_
  by_cases hxt : x ∈ t
  · exact Or.inl ⟨hx, hxt⟩
  · exact Or.inr hxt

/-- If `h` separates the meagre sets `A i` (points of different sets have different values), then
every fibre of `h` meets a subset of `⋃ i, A i` in a meagre set. -/
theorem isMeagre_inter_preimage_singleton {T ι : Type*} {A : ι → Set X} {h : X → T}
    (hmeagre : ∀ i, IsMeagre (A i)) (hsep : ∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, h x = h y → i = j)
    {B : Set X} (hB : B ⊆ ⋃ i, A i) (z : T) : IsMeagre (B ∩ h ⁻¹' {z}) := by
  rcases (B ∩ h ⁻¹' {z}).eq_empty_or_nonempty with he | ⟨x, hxB, hxz⟩
  · rw [he]
    exact IsMeagre.empty
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hB hxB)
  refine (hmeagre i).mono fun y hy => ?_
  obtain ⟨j, hj⟩ := mem_iUnion.1 (hB hy.1)
  rwa [hsep i j x hi y hj ((show h x = z from hxz).trans (show h y = z from hy.2).symm)]

/-- If `h` takes the constant value `c i` on every set `A i`, then the part of the preimage of `Z`
inside `⋃ i, A i` is the union of those `A i` with `c i ∈ Z`. -/
theorem Set.preimage_inter_iUnion_eq_biUnion {α β ι : Type*} {A : ι → Set α} {h : α → β}
    {c : ι → β} (hc : ∀ i, ∀ x ∈ A i, h x = c i) (Z : Set β) :
    h ⁻¹' Z ∩ ⋃ i, A i = ⋃ i ∈ {i | c i ∈ Z}, A i := by
  ext x
  simp only [mem_inter_iff, mem_preimage, mem_iUnion, mem_ofPred_eq, exists_prop]
  constructor
  · rintro ⟨hxZ, i, hi⟩
    exact ⟨i, by rwa [← hc i x hi], hi⟩
  · rintro ⟨i, hiZ, hi⟩
    exact ⟨by rwa [hc i x hi], i, hi⟩

/-- If `h` takes the constant value `c i` on every set `A i`, then `h` maps every subset of the
union of those `A i` with `c i ∈ Z` into `Z`. -/
theorem Set.image_subset_of_subset_biUnion_preimage {α β ι : Type*} {A : ι → Set α} {h : α → β}
    {c : ι → β} (hc : ∀ i, ∀ x ∈ A i, h x = c i) {Z : Set β} {B : Set α}
    (hB : B ⊆ ⋃ i ∈ c ⁻¹' Z, A i) : h '' B ⊆ Z := by
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 (hB hx)
  rw [hc i x hxi]
  exact hi

/-- Let `S` have the Baire property and let `h` be constant outside `S`. If the part of the
preimage of `Z` inside `S` has the Baire property, then so does the preimage of `Z`. -/
theorem BaireMeasurableSet.preimage_of_inter {Y : Type*} {h : X → Y} {S : Set X} {Z : Set Y}
    {y₀ : Y} (hS : BaireMeasurableSet S) (hZ : BaireMeasurableSet (h ⁻¹' Z ∩ S))
    (h₀ : ∀ x ∉ S, h x = y₀) : BaireMeasurableSet (h ⁻¹' Z) := by
  have h2 : BaireMeasurableSet (h ⁻¹' Z ∩ Sᶜ) := by
    by_cases hy₀ : y₀ ∈ Z
    · rw [inter_eq_right.2 fun x hx => by rw [mem_preimage, h₀ x hx]; exact hy₀]
      exact hS.compl
    · rw [show h ⁻¹' Z ∩ Sᶜ = ∅ from
        eq_empty_iff_forall_notMem.2 fun x hx => hy₀ (by rw [← h₀ x hx.2]; exact hx.1)]
      exact IsMeagre.empty.baireMeasurableSet
  simpa [← inter_union_distrib_left] using hZ.union h2

/-- Pairwise disjoint sets `A i` in a nonempty type admit a map `h` that takes on every `A i` a
constant value `c i ∈ A i`, and a constant value `x₀` outside `⋃ i, A i`. -/
theorem exists_forall_mem_eq_of_pairwise_disjoint {α ι : Type*} [Nonempty α] {A : ι → Set α}
    (hdisj : Pairwise (Disjoint on A)) :
    ∃ (h : α → α) (c : ι → α) (x₀ : α), (∀ i, ∀ x ∈ A i, h x = c i ∧ c i ∈ A i) ∧
      ∀ x ∉ ⋃ i, A i, h x = x₀ := by
  classical
  obtain ⟨x₀⟩ := ‹Nonempty α›
  let c : ι → α := fun i => if hi : (A i).Nonempty then hi.some else x₀
  refine ⟨fun x => if hx : ∃ i, x ∈ A i then c hx.choose else x₀, c, x₀, fun i x hx => ?_,
    fun x hx => dif_neg (by simpa using hx)⟩
  have hex : ∃ i, x ∈ A i := ⟨i, hx⟩
  obtain rfl : hex.choose = i := by_contra fun hij => (hdisj hij).le_bot ⟨hex.choose_spec, hx⟩
  refine ⟨dif_pos hex, ?_⟩
  have hne : (A hex.choose).Nonempty := ⟨x, hx⟩
  simp only [c, dif_pos hne]
  exact hne.some_mem

/-- Let `A i` be pairwise disjoint sets such that the union of every subfamily has the Baire
property. Sending every point of `A i` to a chosen point `c i` of `A i` (and every other point to a
fixed point) gives a map `h` that separates the sets `A i` and such that the preimage of every set
has the Baire property. -/
theorem exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint [Nonempty X] {ι : Type*}
    {A : ι → Set X} (hdisj : Pairwise (Disjoint on A))
    (hBP : ∀ J : Set ι, BaireMeasurableSet (⋃ i ∈ J, A i)) :
    ∃ (h : X → X) (c : ι → X), (∀ i, ∀ x ∈ A i, h x = c i) ∧
      (∀ i j, ∀ x ∈ A i, ∀ y ∈ A j, h x = h y → i = j) ∧
      ∀ Z : Set X, BaireMeasurableSet (h ⁻¹' Z) := by
  obtain ⟨h, c, x₀, hc, h₀⟩ := exists_forall_mem_eq_of_pairwise_disjoint hdisj
  refine ⟨h, c, fun i x hx => (hc i x hx).1, fun i j x hx y hy hxy => ?_, fun Z => ?_⟩
  · rw [(hc i x hx).1, (hc j y hy).1] at hxy
    by_contra hij
    exact (hdisj hij).le_bot ⟨(hc i x hx).2, hxy ▸ (hc j y hy).2⟩
  refine BaireMeasurableSet.preimage_of_inter (by simpa using hBP univ) ?_ h₀
  rw [preimage_inter_iUnion_eq_biUnion fun i x hx => (hc i x hx).1]
  exact hBP _

/-- The combinatorial core of the proofs that there is no Kuratowski partition. Let `h` take the
constant value `c i` on every set `A i`, and let `𝔅` be a family of at most continuum many sets,
on each of which `h` takes at least continuum many values. If every non-meagre union of a
subfamily of the `A i` contains a member of `𝔅`, then the union of all `A i` is meagre.

Indeed, choose distinct values `y B, w B ∈ h '' B` for all `B ∈ 𝔅`. Neither the union of those
`A i` with `c i` of the form `y B` nor the union of the others can contain a member of `𝔅`. -/
theorem isMeagre_iUnion_of_exists_mem_subset {T : Type u} {ι : Type*} {A : ι → Set X}
    {h : X → T} {c : ι → T} (hc : ∀ i, ∀ x ∈ A i, h x = c i) {𝔅 : Set (Set X)}
    (hcard : #𝔅 ≤ 𝔠) (himg : ∀ B ∈ 𝔅, 𝔠 ≤ #(h '' B))
    (htest : ∀ J : Set ι, ¬ IsMeagre (⋃ i ∈ J, A i) → ∃ B ∈ 𝔅, B ⊆ ⋃ i ∈ J, A i) :
    IsMeagre (⋃ i, A i) := by
  -- distinct points `g (B, true)`, `g (B, false)` in `h '' B`
  obtain ⟨g, hginj, hgmem⟩ := Cardinal.exists_injective_forall_mem
    (fun q : 𝔅 × ULift.{u} Bool => h '' (q.1 : Set X))
    fun q => (mk_prod_uLift_bool_le_continuum hcard).trans (himg q.1 q.1.2)
  let Z : Set T := range fun B : 𝔅 => g (B, ⟨true⟩)
  rw [← biUnion_univ, ← union_compl_self (c ⁻¹' Z), biUnion_union]
  refine IsMeagre.union (by_contra fun h1 => ?_) (by_contra fun h1 => ?_)
  · obtain ⟨B, hB, hBsub⟩ := htest _ h1
    obtain ⟨B', hB'⟩ := image_subset_of_subset_biUnion_preimage hc hBsub (hgmem (⟨B, hB⟩, ⟨false⟩))
    simpa using hginj hB'
  · obtain ⟨B, hB, hBsub⟩ := htest _ h1
    exact image_subset_of_subset_biUnion_preimage (Z := Zᶜ) hc hBsub (hgmem (⟨B, hB⟩, ⟨true⟩))
      ⟨⟨B, hB⟩, rfl⟩

variable [PolishSpace X]

/-- **A Polish space has no Kuratowski partition.** If `A i` are pairwise disjoint meagre subsets
of a Polish space and the union of every subfamily has the Baire property, then the union of all
`A i` is meagre. -/
theorem isMeagre_iUnion_of_pairwise_disjoint {ι : Type*} {A : ι → Set X}
    (hdisj : Pairwise (Disjoint on A)) (hmeagre : ∀ i, IsMeagre (A i))
    (hBP : ∀ J : Set ι, BaireMeasurableSet (⋃ i ∈ J, A i)) : IsMeagre (⋃ i, A i) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [IsMeagre, Filter.mem_of_superset univ_mem]
  obtain ⟨h, c, hc, hsep, hhBP⟩ :=
    exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint hdisj hBP
  -- `h` is continuous on a dense `Gδ` set `G`
  let _ := upgradeIsCompletelyMetrizable X
  obtain ⟨C, hC, hCc⟩ := exists_mem_residual_continuousOn_of_isSeparable_range
    (IsSeparable.of_separableSpace (range h)) fun V _ => hhBP V
  obtain ⟨G, hGC, -, hGres⟩ := exists_isGδ_subset_of_mem_residual hC
  -- the test sets are the non-meagre `Gδ` subsets of `G ∩ ⋃ i, A i`
  refine isMeagre_iUnion_of_exists_mem_subset hc
    (𝔅 := {B | IsGδ B ∧ ¬ IsMeagre B ∧ B ⊆ G ∩ ⋃ i, A i})
    ((mk_le_mk_of_subset fun B hB => hB.1).trans (mk_setOf_isGδ_le_continuum X))
    (fun B ⟨hBG, hBm, hBsub⟩ => continuum_le_mk_image_of_isGδ hBG hBm
      (hCc.mono fun x hx => hGC (hBsub hx).1)
      (isMeagre_inter_preimage_singleton hmeagre hsep fun x hx => (hBsub hx).2)) fun J hJ => ?_
  obtain ⟨B, hBsub, hBG, hBm⟩ :=
    ((hBP J).inter (.of_mem_residual hGres)).exists_isGδ_subset_not_isMeagre
      (not_isMeagre_inter_of_mem_residual hJ hGres)
  exact ⟨B, ⟨hBG, hBm, fun x hx => ⟨(hBsub hx).2, iUnion₂_subset_iUnion _ _ (hBsub hx).1⟩⟩,
    fun x hx => (hBsub hx).1⟩

/-- Pairwise disjoint non-meagre sets with the Baire property in a Polish space are countably many:
the open sets they are residually equal to are pairwise disjoint and nonempty. -/
theorem countable_setOf_not_isMeagre_of_pairwise_disjoint {ι : Type*} {A : ι → Set X}
    (hdisj : Pairwise (Disjoint on A)) (hBP : ∀ i, BaireMeasurableSet (A i)) :
    {i | ¬ IsMeagre (A i)}.Countable := by
  choose u hu hAu using fun i => (hBP i).residualEq_isOpen
  refine Set.PairwiseDisjoint.countable_of_isOpen (s := u) ?_ (fun i _ => hu i) ?_
  · intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hm : IsMeagre (u i ∩ u j) := by
      have h1 : (A i ∩ A j : Set X) =ᶠ[residual X] (u i ∩ u j : Set X) := (hAu i).inter (hAu j)
      rw [Set.disjoint_iff_inter_eq_empty.1 (hdisj hij)] at h1
      have h2 := h1.symm.mem_iff
      simp only [mem_empty_iff_false, iff_false] at h2
      exact h2
    obtain ⟨x, hx1, hx2⟩ := (dense_of_mem_residual hm).inter_open_nonempty _ ((hu i).inter (hu j))
      (Set.nonempty_iff_ne_empty.2 hne)
    exact hx2 hx1
  · intro i hi
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    apply hi
    have h1 := (hAu i).mem_iff
    simp only [hne, mem_empty_iff_false, iff_false] at h1
    exact h1

/-- If `A i` are pairwise disjoint subsets of a Polish space and the union of every subfamily has
the Baire property, then outside a countable set of indices the union of the `A i` is meagre. -/
theorem exists_countable_isMeagre_iUnion_of_pairwise_disjoint {ι : Type*} {A : ι → Set X}
    (hdisj : Pairwise (Disjoint on A))
    (hBP : ∀ J : Set ι, BaireMeasurableSet (⋃ i ∈ J, A i)) :
    ∃ J₀ : Set ι, J₀.Countable ∧ IsMeagre (⋃ i ∈ J₀ᶜ, A i) := by
  refine ⟨{i | ¬ IsMeagre (A i)},
    countable_setOf_not_isMeagre_of_pairwise_disjoint hdisj fun i => by simpa using hBP {i}, ?_⟩
  have hK := isMeagre_iUnion_of_pairwise_disjoint (A := fun i : {i // IsMeagre (A i)} => A i)
    (fun i j hij => hdisj (Subtype.coe_ne_coe.mpr hij)) (fun i => i.2) fun J => by
      simpa only [biUnion_image] using hBP (Subtype.val '' J)
  simpa [iUnion_subtype] using hK

end Baire

section Stone

variable {Y : Type*} [PseudoMetricSpace Y]

/-- A symmetric relation holds between `f a` and `f b` for all distinct `a`, `b` as soon as it
holds whenever `r a b`, for a trichotomous relation `r` (for instance a well-order). -/
theorem Pairwise.of_trichotomous {ι α : Type*} {p : α → α → Prop} [Std.Symm p] {f : ι → α}
    (r : ι → ι → Prop) [Std.Trichotomous r] (h : ∀ ⦃a b⦄, r a b → p (f a) (f b)) :
    Pairwise (p on f) := fun a b hne =>
  (trichotomous_of r a b).elim (fun hab => h hab) fun hab =>
    hab.elim (fun e => (hne e).elim) fun hba => symm_of p (h hba)

/-- For a cover `S` indexed by a type with a well-founded relation `r`, every point can be
assigned an `r`-minimal index among the members of the cover containing it. -/
theorem WellFounded.exists_forall_mem_and_not_rel {ι α : Type*} {r : ι → ι → Prop}
    (wf : WellFounded r) {S : ι → Set α} (hS : ∀ a, ∃ i, a ∈ S i) :
    ∃ g : α → ι, ∀ a, a ∈ S (g a) ∧ ∀ i, a ∈ S i → ¬ r i (g a) :=
  ⟨fun a => wf.min {i | a ∈ S i} (hS a),
    fun a => ⟨wf.min_mem _ (hS a), fun _ hi => wf.not_lt_min _ hi⟩⟩

/-- Let `g` send every point `y` to the centre of a ball of radius `ε` containing `y` that is
minimal for a relation `r`. If `r d d'`, then the `ρ`-neighbourhood of the points `y` with
`g y = d` and `ball y (3 * ρ) ⊆ ball d ε` is disjoint from the corresponding set for `d'`. -/
theorem Metric.disjoint_biUnion_ball_of_forall_not_rel {r : Y → Y → Prop} {g : Y → Y} {ε ρ : ℝ}
    (hg : ∀ y d, y ∈ Metric.ball d ε → ¬ r d (g y)) {d d' : Y} (hdd' : r d d') :
    Disjoint (⋃ y ∈ {y | g y = d ∧ Metric.ball y (3 * ρ) ⊆ Metric.ball d ε}, Metric.ball y ρ)
      (⋃ y ∈ {y | g y = d' ∧ Metric.ball y (3 * ρ) ⊆ Metric.ball d' ε}, Metric.ball y ρ) := by
  rw [Set.disjoint_left]
  intro z hz hz'
  obtain ⟨y, ⟨rfl, hy⟩, hzy⟩ := mem_iUnion₂.1 hz
  obtain ⟨y', ⟨rfl, -⟩, hzy'⟩ := mem_iUnion₂.1 hz'
  -- `y'` is not in the ball around `g y`, so it is far from `y`
  have hfar : y' ∉ Metric.ball y (3 * ρ) := fun hin => hg y' (g y) (hy hin) hdd'
  rw [Metric.mem_ball] at hzy hzy' hfar
  have h1 := dist_triangle y' z y
  have h2 := dist_comm y' z
  have h3 := dist_nonneg (x := z) (y := y)
  linarith

/-- A simplified form of A. H. Stone's theorem: the cover of a pseudometric space by the balls of
radius `ε` has an open refinement `V n d` (`d` the centre of a ball containing `V n d`) that is a
countable union of pairwise disjoint families. -/
theorem Metric.exists_sigma_disjoint_cover {ε : ℝ} (hε : 0 < ε) :
    ∃ V : ℕ → Y → Set Y, (∀ n d, IsOpen (V n d)) ∧ (∀ n d, V n d ⊆ Metric.ball d ε) ∧
      (∀ y, ∃ n d, y ∈ V n d) ∧ ∀ n, Pairwise (Disjoint on V n) := by
  -- the least centre of a ball containing `y`
  obtain ⟨lead, hlead⟩ := (IsWellFounded.wf : WellFounded (WellOrderingRel : Y → Y → Prop))
    |>.exists_forall_mem_and_not_rel (S := fun d => Metric.ball d ε)
      fun y => ⟨y, Metric.mem_ball_self hε⟩
  let V : ℕ → Y → Set Y := fun n d =>
    ⋃ y ∈ {y | lead y = d ∧ Metric.ball y (3 * (1 / 2) ^ n) ⊆ Metric.ball d ε},
      Metric.ball y ((1 / 2) ^ n)
  have hpow : ∀ n : ℕ, (0 : ℝ) < (1 / 2) ^ n := fun n => by positivity
  refine ⟨V, fun n d => isOpen_biUnion fun y _ => Metric.isOpen_ball, ?_, ?_, fun n => ?_⟩
  · intro n d z hz
    obtain ⟨y, ⟨-, hy⟩, hzy⟩ := mem_iUnion₂.1 hz
    exact hy (Metric.ball_subset_ball (by nlinarith [hpow n]) hzy)
  · intro y
    obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.1 Metric.isOpen_ball y (hlead y).1
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < δ / 3 by positivity)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨n, lead y, mem_iUnion₂.2 ⟨y, ⟨rfl, ?_⟩, Metric.mem_ball_self (hpow n)⟩⟩
    exact (Metric.ball_subset_ball (by linarith)).trans hδsub
  · exact Pairwise.of_trichotomous WellOrderingRel fun d d' hdd' =>
      Metric.disjoint_biUnion_ball_of_forall_not_rel (fun y d hy => (hlead y).2 d hy) hdd'

end Stone

section Separable

/- ### Continuity on a comeagre set with separable image -/

/-- In a pseudometric space, the set of points that lie, for every `m`, in one of countably many
balls of radius `1 / (m + 1)` is separable. -/
theorem Metric.isSeparable_iInter_iUnion_ball {Y : Type*} [PseudoMetricSpace Y] {Q : ℕ → Set Y}
    (hQ : ∀ m, (Q m).Countable) :
    IsSeparable (⋂ m : ℕ, ⋃ q ∈ Q m, Metric.ball q (1 / (m + 1))) := by
  refine (IsSeparable.closure (countable_iUnion hQ).isSeparable).mono fun y hy => ?_
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨q, hq, hyq⟩ := mem_iUnion₂.1 (mem_iInter.1 hy m)
  exact ⟨q, mem_iUnion.2 ⟨m, hq⟩, (Metric.mem_ball.1 hyq).trans hm⟩

/-- A map into a pseudometric space such that the preimages of open sets have the Baire property
and the image of some comeagre set `C₀` is separable is continuous on a comeagre set. (Make the map
constant off `C₀` and apply `exists_mem_residual_continuousOn_of_isSeparable_range`.) -/
theorem exists_mem_residual_continuousOn_of_isSeparable_image {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V))
    {C₀ : Set X} (hC₀ : C₀ ∈ residual X) (hsep : IsSeparable (f '' C₀)) :
    ∃ C ∈ residual X, ContinuousOn f C := by
  classical
  rcases C₀.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨∅, hC₀, continuousOn_empty f⟩
  have heq : C₀.piecewise f (fun _ => f x₀) =ᶠ[residual X] f := by
    filter_upwards [hC₀] with x hx using piecewise_eq_of_mem _ _ _ hx
  obtain ⟨C, hC, hCc⟩ := exists_mem_residual_continuousOn_of_isSeparable_range
    (hsep.mono (range_piecewise_const_eq_image hx₀).subset) fun V hV =>
      (hf V hV).congr (heq.preimage V).symm
  exact ⟨C₀ ∩ C, inter_mem hC₀ hC,
    (hCc.mono inter_subset_right).congr fun x hx => (piecewise_eq_of_mem _ _ _ hx.1).symm⟩

end Separable

section Main

variable {X : Type u} [TopologicalSpace X] [PolishSpace X] {Y : Type*} [PseudoMetricSpace Y]

/-- If `f` is a map with the Baire property from a Polish space to a pseudometric space, then for
every `ε > 0` the preimage of countably many balls of radius `ε` is comeagre. -/
theorem exists_countable_preimage_iUnion_ball_mem_residual {f : X → Y}
    (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V)) {ε : ℝ} (hε : 0 < ε) :
    ∃ Q : Set Y, Q.Countable ∧ f ⁻¹' (⋃ q ∈ Q, Metric.ball q ε) ∈ residual X := by
  obtain ⟨V, hVo, hVsub, hVcov, hVdisj⟩ := Metric.exists_sigma_disjoint_cover (Y := Y) hε
  have hn : ∀ n : ℕ, ∃ J₀ : Set Y, J₀.Countable ∧ IsMeagre (⋃ d ∈ J₀ᶜ, f ⁻¹' V n d) := by
    intro n
    refine exists_countable_isMeagre_iUnion_of_pairwise_disjoint
      (fun d d' hdd' => (hVdisj n hdd').preimage f) fun J => ?_
    have : (⋃ d ∈ J, f ⁻¹' V n d) = f ⁻¹' ⋃ d ∈ J, V n d := by simp only [preimage_iUnion]
    rw [this]
    exact hf _ (isOpen_biUnion fun d _ => hVo n d)
  choose J₀ hJ₀c hJ₀m using hn
  refine ⟨⋃ n, J₀ n, countable_iUnion hJ₀c, ?_⟩
  have hm : IsMeagre (⋃ n, ⋃ d ∈ (J₀ n)ᶜ, f ⁻¹' V n d) := isMeagre_iUnion hJ₀m
  have hsub : (f ⁻¹' ⋃ q ∈ ⋃ n, J₀ n, Metric.ball q ε)ᶜ ⊆ ⋃ n, ⋃ d ∈ (J₀ n)ᶜ, f ⁻¹' V n d := by
    intro x hx
    obtain ⟨n, d, hnd⟩ := hVcov (f x)
    refine mem_iUnion.2 ⟨n, mem_iUnion₂.2 ⟨d, fun hd => hx ?_, hnd⟩⟩
    exact mem_iUnion₂.2 ⟨d, mem_iUnion.2 ⟨n, hd⟩, hVsub n d hnd⟩
  have := hm.mono hsub
  simpa [IsMeagre] using this

/-- **A map with the Baire property from a Polish space to a pseudometric space is continuous on a
comeagre set.** No separability of the target is assumed. -/
theorem exists_mem_residual_continuousOn_of_polishSpace {f : X → Y}
    (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V)) :
    ∃ C ∈ residual X, ContinuousOn f C := by
  choose Q hQc hQres using fun m : ℕ =>
    exists_countable_preimage_iUnion_ball_mem_residual hf (show (0 : ℝ) < 1 / (m + 1) by positivity)
  refine exists_mem_residual_continuousOn_of_isSeparable_image hf (countable_iInter_mem.2 hQres)
    ((Metric.isSeparable_iInter_iUnion_ball hQc).mono ?_)
  rw [image_subset_iff, preimage_iInter]

end Main
