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

public import FormalConjecturesForMathlib.Topology.Baire.KuratowskiPartition
public import Mathlib.Analysis.Real.Cardinality

/-!
# Complete metric spaces of cardinality at most the continuum have no Kuratowski partition

Let `X` be a complete metric space with at most continuum many points (equivalently, of density at
most the continuum), not assumed separable.

* `isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum`: if `A i` are pairwise disjoint meagre
  subsets of `X` and the union of every subfamily has the Baire property, then the union of all
  `A i` is meagre (`X` **has no Kuratowski partition**). This is the theorem of Emeryk, Frankiewicz
  and Kulpa in the metric case. Without the bound on the cardinality the question is tied to large
  cardinals: according to the review of the paper of Frankiewicz and Kunen cited below, the
  existence of a Kuratowski partition of a complete metric space is equiconsistent with the
  existence of a measurable cardinal.
* `exists_mem_residual_continuousOn_of_mk_le_continuum`: a map from `X` to a pseudometric space
  (not assumed separable) such that the preimage of every open set has the Baire property is
  continuous on a comeagre set.
  The proof combines `exists_isOpen_forall_mem_preimage_iff_of_pairwise_disjoint` (preimages of a
  pairwise disjoint open family agree with open sets off a meagre set) with
  `continuousOn_of_forall_mem_preimage_iff_isOpen` (a map is continuous on `C` if, on `C`, the
  preimages of the members of finer and finer covers agree with open sets).
* `Dense.mk_le_continuum`: a metric space with a dense subset of cardinality at most the continuum
  has at most continuum many points, so the hypothesis `#X ≤ 𝔠` can be read as a bound on the
  density.

The proof of the first statement applies the combinatorial core
`isMeagre_iUnion_of_exists_mem_subset` from `KuratowskiPartition.lean`, as in the Polish case,
with two changes. The map `h` that is constant on every piece is composed with an injection
`X → ℝ`, so that it is continuous on a dense `Gδ` set. The test sets are the separable `Gδ`
subsets `B` of `X`; there are at most continuum many of them
(`Cardinal.mk_setOf_isGδ_isSeparable_le_continuum`, from
`TopologicalSpace.IsSeparable.exists_seq_isGδ_image_val_eq`: each is a `Gδ` subset of the closure
of a sequence, and `Cardinal.mk_arrow_nat_le_continuum`), and every non-empty set of the form
`u ∩ t`, `u` open and `t` a comeagre `Gδ`, on which `h` is continuous with meagre fibres, contains
a test set whose image under `h` has the cardinality of the continuum
(`exists_isGδ_isSeparable_continuum_le_mk_image`, applied to every non-meagre union of pieces
through `BaireMeasurableSet.exists_isGδ_isSeparable_subset_continuum_le_mk_image`; the embedding
into `ℝ` and the transfer of the cardinality bound are
`Cardinal.nonempty_embedding_real_of_mk_le_continuum` and
`Cardinal.continuum_le_mk_of_continuum_le_mk_image`). Its proof has two steps.
`Metric.exists_countable_subset_forall_exists_dist_lt` closes a point under the operation "choose
a point at distance less than `1 / (n + 1)` with a different value of `h`", which gives a countable
set `D ⊆ u ∩ t`. By `continuum_le_mk_image_closure_inter`, in the closure `P` of `D`, a Polish
space (`Set.Countable.polishSpace_closure`), the trace of the `Gδ` set `u ∩ t` is a dense `Gδ`
(`D` is dense in its closure: `dense_preimage_val_closure`) on which the fibres of `h` are nowhere
dense (`isNowhereDense_preimage_val_inter_preimage_singleton`), so the perfect set theorem shows
that `h` takes continuum many values on `P ∩ u ∩ t`.

The continuity theorem cannot be proved as in the Polish case, where all but countably many of
pairwise disjoint sets with the Baire property are meagre. Instead
(`exists_isOpen_forall_mem_iff_of_pairwise_disjoint`) a pairwise disjoint family `E d` all of
whose subunions have the Baire property agrees, off a single meagre set, with a pairwise disjoint
family of open sets; this uses the theorem above and the elementary fact that a union of meagre
sets contained in pairwise disjoint open sets is meagre
(`isMeagre_iUnion_of_subset_of_pairwise_disjoint_isOpen`). Its proof covers each meagre set by a
sequence of nowhere dense sets (`IsMeagre.exists_seq_isNowhereDense`) and uses that the traces of
nowhere dense sets on pairwise disjoint open sets have a nowhere dense union
(`IsNowhereDense.iUnion_inter_of_pairwise_disjoint_isOpen`).

## References

* A. Emeryk, R. Frankiewicz, W. Kulpa, *On functions having the Baire property*, Bull. Acad. Polon.
  Sci. Sér. Sci. Math. 27 (1979), 489–491 (Čech complete spaces of weight at most continuum; the
  statement is quoted from the next reference, the proof here is our own).
* E. Grzegorek, I. Labuda, *Partitions into thin sets and forgotten theorems of Kunugi and
  Lusin-Novikov*, Colloq. Math. 155 (2019), 267–285.
* R. Frankiewicz, K. Kunen, *Solution of Kuratowski's problem on function having the Baire
  property. I*, Fund. Math. 128 (1987), 171–180 (known to us from its review).
-/

public section

open Set Filter Function TopologicalSpace Topology Cardinal MeasureTheory

universe u

section Count

/-- A point and an operation `f : α → ℕ → α` generate a countable set closed under `f`. -/
theorem Set.exists_countable_mem_forall_mem {α : Type*} (x₀ : α) (f : α → ℕ → α) :
    ∃ C : Set α, C.Countable ∧ x₀ ∈ C ∧ ∀ c ∈ C, ∀ n, f c n ∈ C := by
  refine ⟨range fun l : List ℕ => l.foldr (fun n d => f d n) x₀, countable_range _, ⟨[], rfl⟩, ?_⟩
  rintro _ ⟨l, rfl⟩ n
  exact ⟨n :: l, rfl⟩

/-- A type with at most continuum many elements has at most continuum many sequences. -/
theorem Cardinal.mk_arrow_nat_le_continuum {α : Type u} (h : #α ≤ 𝔠) : #(ℕ → α) ≤ 𝔠 := by
  rw [mk_arrow]
  simp only [lift_uzero, mk_nat, lift_aleph0]
  exact (power_le_power_right h).trans continuum_power_aleph0.le

/-- In a nonempty pseudometric space, a separable `Gδ` set is the image of a `Gδ` subset of the
closure of the range of some sequence. -/
theorem TopologicalSpace.IsSeparable.exists_seq_isGδ_image_val_eq {X : Type*}
    [PseudoMetricSpace X] [Nonempty X] {B : Set X} (hB : IsSeparable B) (hBG : IsGδ B) :
    ∃ D : ℕ → X, ∃ B' : Set (closure (range D)), IsGδ B' ∧ Subtype.val '' B' = B := by
  obtain ⟨c, hc, hBc⟩ := hB
  obtain ⟨D, hD⟩ := (hc.insert (Classical.arbitrary X)).exists_eq_range (insert_nonempty _ _)
  refine ⟨D, Subtype.val ⁻¹' B, hBG.preimage continuous_subtype_val, ?_⟩
  rw [Subtype.image_preimage_coe]
  refine inter_eq_right.2 (hBc.trans (closure_mono ?_))
  rw [← hD]
  exact subset_insert _ _

/-- A pseudometric space with at most continuum many points has at most continuum many separable
`Gδ` subsets. -/
theorem Cardinal.mk_setOf_isGδ_isSeparable_le_continuum {X : Type u} [PseudoMetricSpace X]
    (hX : #X ≤ 𝔠) : #{B : Set X | IsGδ B ∧ IsSeparable B} ≤ 𝔠 := by
  rcases isEmpty_or_nonempty X with hX' | hX'
  · refine (mk_set_le _).trans ?_
    rw [mk_set, mk_eq_zero X, power_zero]
    simpa using (nat_lt_continuum 1).le
  -- every separable `Gδ` set is a `Gδ` subset of the closure of the range of a sequence
  let F : (ℕ → X) → Set (Set X) := fun D =>
    (fun B' : Set (closure (range D)) => Subtype.val '' B') '' {B' | IsGδ B'}
  have hsub : {B : Set X | IsGδ B ∧ IsSeparable B} ⊆ ⋃ D, F D := fun B hB => by
    obtain ⟨D, B', hB', hB'B⟩ := hB.2.exists_seq_isGδ_image_val_eq hB.1
    exact mem_iUnion.2 ⟨D, B', hB', hB'B⟩
  have hF : ∀ D, #(F D) ≤ 𝔠 := fun D => by
    have : SeparableSpace (closure (range D)) :=
      (countable_range D).isSeparable.closure.separableSpace
    exact mk_image_le.trans (mk_setOf_isGδ_le_continuum _)
  calc #{B : Set X | IsGδ B ∧ IsSeparable B} ≤ #(⋃ D, F D) := mk_le_mk_of_subset hsub
    _ ≤ #(ℕ → X) * ⨆ D, #(F D) := mk_iUnion_le F
    _ ≤ 𝔠 * 𝔠 := mul_le_mul' (mk_arrow_nat_le_continuum hX) (ciSup_le' hF)
    _ = 𝔠 := continuum_mul_self

/-- A type with at most continuum many elements embeds into `ℝ`. -/
theorem Cardinal.nonempty_embedding_real_of_mk_le_continuum {α : Type u} (h : #α ≤ 𝔠) :
    Nonempty (α ↪ ℝ) := by
  rw [← Cardinal.lift_mk_le', mk_real, lift_continuum, lift_uzero]
  exact h

/-- If the image of a set `s` under a real-valued map has at least continuum many points, so
does `s`. -/
theorem Cardinal.continuum_le_mk_of_continuum_le_mk_image {α : Type u} {s : Set α} (f : α → ℝ)
    (h : 𝔠 ≤ #(f '' s)) : 𝔠 ≤ #s := by
  have h' := (lift_le.{u}.2 h).trans mk_image_le_lift
  rwa [lift_continuum, lift_uzero] at h'

end Count

section Baire

/-- A non-meagre set with the Baire property contains a non-empty set `u ∩ t` with `u` open and
`t` a comeagre `Gδ` set. -/
theorem BaireMeasurableSet.exists_isOpen_isGδ_inter_subset {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : BaireMeasurableSet s) (hm : ¬ IsMeagre s) :
    ∃ u t : Set X, IsOpen u ∧ IsGδ t ∧ t ∈ residual X ∧ u ∩ t ⊆ s ∧ (u ∩ t).Nonempty := by
  obtain ⟨u, hu, hsu⟩ := hs.residualEq_isOpen
  obtain ⟨t, ht, htG, htres⟩ := exists_isGδ_subset_of_mem_residual hsu.mem_iff
  refine ⟨u, t, hu, htG, htres, fun x hx => (ht hx.2).2 hx.1, ?_⟩
  by_contra hne
  apply hm
  have htc : IsMeagre tᶜ := by simpa [IsMeagre] using htres
  exact htc.mono fun x hx hxt => hne ⟨x, (ht hxt).1 hx, hxt⟩

/-- Let `u` be open and `t` comeagre in a Baire pseudometric space, and suppose the fibres of `h`
meet `u ∩ t` in meagre sets. Then arbitrarily close to every point of `u` there is a point of
`u ∩ t` with a different value of `h`. -/
theorem exists_mem_dist_lt_ne_of_isMeagre {X T : Type*} [PseudoMetricSpace X] [BaireSpace X]
    {h : X → T} {u t : Set X} (hu : IsOpen u) (htres : t ∈ residual X)
    (hfib : ∀ z, IsMeagre (u ∩ t ∩ h ⁻¹' {z})) {d : X} (hd : d ∈ u) {ε : ℝ} (hε : 0 < ε) :
    ∃ y ∈ u ∩ t, dist y d < ε ∧ h y ≠ h d := by
  by_contra hcon
  push Not at hcon
  have hsubset : Metric.ball d ε ∩ u ⊆ (u ∩ t ∩ h ⁻¹' {h d}) ∪ tᶜ := by
    intro y hy
    by_cases hyt : y ∈ t
    · exact Or.inl ⟨⟨hy.2, hyt⟩, hcon y ⟨hy.2, hyt⟩ (Metric.mem_ball.1 hy.1)⟩
    · exact Or.inr hyt
  have htc : IsMeagre tᶜ := by simpa [IsMeagre] using htres
  exact not_isMeagre_of_isOpen (Metric.isOpen_ball.inter hu) ⟨d, Metric.mem_ball_self hε, hd⟩
    (((hfib (h d)).union htc).mono hsubset)

/-- Let `S ⊆ B` be dense in a pseudometric space and `h` continuous on `B`. If arbitrarily close to
every point of `S` there is a point of `S` with a different value of `h`, then the fibres of `h`
meet `B` in nowhere dense sets. -/
theorem isNowhereDense_inter_preimage_singleton {P T : Type*} [PseudoMetricSpace P]
    [TopologicalSpace T] [T1Space T] {h : P → T} {B S : Set P} (hSB : S ⊆ B) (hS : Dense S)
    (hcont : ContinuousOn h B) (hsep : ∀ q ∈ S, ∀ ε > 0, ∃ y ∈ S, dist y q < ε ∧ h y ≠ h q)
    (z : T) : IsNowhereDense (B ∩ h ⁻¹' {z}) := by
  obtain ⟨F, hF, hFeq⟩ := continuousOn_iff_isClosed.1 hcont {z} isClosed_singleton
  rw [inter_comm, hFeq, IsNowhereDense]
  by_contra hne
  obtain ⟨q, hqO, hqS⟩ := hS.inter_open_nonempty _ isOpen_interior (nonempty_iff_ne_empty.2 hne)
  have hval : ∀ p ∈ interior (closure (F ∩ B)), p ∈ S → h p = z := by
    intro p hp hpS
    have hp' : p ∈ F ∩ B :=
      ⟨closure_minimal inter_subset_left hF (interior_subset hp), hSB hpS⟩
    rw [← hFeq] at hp'
    exact hp'.1
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior q hqO
  obtain ⟨y, hyS, hyq, hyne⟩ := hsep q hqS ε hε
  exact hyne ((hval y (hball (Metric.mem_ball.2 hyq)) hyS).trans (hval q hqO hqS).symm)

/-- If arbitrarily close to every point of a non-empty set `s` in a pseudometric space there is a
point `y ∈ s` related to it by `p`, then `s` contains a countable non-empty subset `D` with the same
property inside `D`. -/
theorem Metric.exists_countable_subset_forall_exists_dist_lt {X : Type*} [PseudoMetricSpace X]
    {s : Set X} {p : X → X → Prop} (hs : s.Nonempty)
    (h : ∀ x ∈ s, ∀ ε > 0, ∃ y ∈ s, dist y x < ε ∧ p y x) :
    ∃ D ⊆ s, D.Countable ∧ D.Nonempty ∧ ∀ x ∈ D, ∀ ε > 0, ∃ y ∈ D, dist y x < ε ∧ p y x := by
  have hnext (d : s) (n : ℕ) : ∃ y : s, dist (y : X) d < 1 / (n + 1) ∧ p y d := by
    obtain ⟨y, hy, h1, h2⟩ := h d d.2 _ Nat.one_div_pos_of_nat
    exact ⟨⟨y, hy⟩, h1, h2⟩
  choose next hnext_dist hnext_p using hnext
  obtain ⟨x₀, hx₀⟩ := hs
  -- close `x₀` under the operation `next`
  obtain ⟨C, hCc, hx₀C, hCnext⟩ := Set.exists_countable_mem_forall_mem (⟨x₀, hx₀⟩ : s) next
  refine ⟨Subtype.val '' C, image_subset_iff.2 fun c _ ↦ c.2, hCc.image _, ⟨x₀, _, hx₀C, rfl⟩, ?_⟩
  rintro _ ⟨c, hc, rfl⟩ ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  exact ⟨next c n, ⟨_, hCnext c hc n, rfl⟩, (hnext_dist c n).trans hn, hnext_p c n⟩

/-- A set is dense in its closure. -/
theorem dense_preimage_val_closure {X : Type*} [TopologicalSpace X] (D : Set X) :
    Dense (Subtype.val ⁻¹' D : Set (closure D)) :=
  Subtype.dense_iff.2 (by rw [Subtype.image_preimage_coe, inter_eq_right.2 subset_closure])

/-- Let `D ⊆ s` in a pseudometric space and `h` continuous on `s`, and suppose that arbitrarily
close to every point of `D` there is a point of `D` with a different value of `h`. Then, in the
closure of `D`, the fibres of `h` meet the trace of `s` in nowhere dense sets. -/
theorem isNowhereDense_preimage_val_inter_preimage_singleton {X T : Type*} [PseudoMetricSpace X]
    [TopologicalSpace T] [T1Space T] {h : X → T} {s D : Set X} (hDs : D ⊆ s)
    (hcont : ContinuousOn h s) (hsep : ∀ x ∈ D, ∀ ε > 0, ∃ y ∈ D, dist y x < ε ∧ h y ≠ h x)
    (z : T) :
    IsNowhereDense
      ((Subtype.val ⁻¹' s : Set (closure D)) ∩ (fun p : closure D ↦ h p) ⁻¹' {z}) := by
  refine isNowhereDense_inter_preimage_singleton (preimage_mono hDs) (dense_preimage_val_closure D)
    (hcont.comp continuous_subtype_val.continuousOn fun _ hp ↦ hp) (fun q hq ε hε ↦ ?_) z
  obtain ⟨y, hy, h1, h2⟩ := hsep q hq ε hε
  exact ⟨⟨y, subset_closure hy⟩, hy, h1, h2⟩

variable {X : Type u} [MetricSpace X] [CompleteSpace X]

/-- The closure of a countable set in a complete metric space is a Polish space. -/
theorem Set.Countable.polishSpace_closure {D : Set X} (hD : D.Countable) :
    PolishSpace (closure D) :=
  have : CompleteSpace (closure D) := isClosed_closure.completeSpace_coe
  have : SeparableSpace (closure D) := hD.isSeparable.closure.separableSpace
  inferInstance

/-- Let `s` be a `Gδ` subset of a complete metric space, `h` a map continuous on `s` with values in
a second-countable Hausdorff space, and `D ⊆ s` a countable non-empty set such that arbitrarily
close to every point of `D` there is a point of `D` with a different value of `h`. Then `h` takes
at least continuum many values on `closure D ∩ s`. -/
theorem continuum_le_mk_image_closure_inter {T : Type*} [TopologicalSpace T] [T2Space T]
    [SecondCountableTopology T] {h : X → T} {s D : Set X} (hs : IsGδ s) (hcont : ContinuousOn h s)
    (hDs : D ⊆ s) (hDc : D.Countable) (hDne : D.Nonempty)
    (hsep : ∀ x ∈ D, ∀ ε > 0, ∃ y ∈ D, dist y x < ε ∧ h y ≠ h x) :
    𝔠 ≤ #(h '' (closure D ∩ s)) := by
  -- the closure of `D` is a Polish space in which the trace `B` of `s` is a dense `Gδ`
  have := hDc.polishSpace_closure
  have : Nonempty (closure D) := hDne.closure.to_subtype
  let B : Set (closure D) := Subtype.val ⁻¹' s
  have hBG : IsGδ B := hs.preimage continuous_subtype_val
  have hcard := Cardinal.continuum_le_mk_image_of_isGδ (h := fun p : closure D ↦ h p) hBG
    (not_isMeagre_of_isGδ_of_dense hBG ((dense_preimage_val_closure D).mono (preimage_mono hDs)))
    (hcont.comp continuous_subtype_val.continuousOn fun _ hp ↦ hp)
    fun z ↦ (isNowhereDense_preimage_val_inter_preimage_singleton hDs hcont hsep z).isMeagre
  rwa [← Subtype.image_preimage_coe, image_image]

/-- Let `u` be an open subset of a complete metric space, `t` a comeagre `Gδ` set, and `h` a map
that is continuous on `u ∩ t ≠ ∅` and whose fibres meet `u ∩ t` in meagre sets. Then `u ∩ t`
contains a separable `Gδ` set whose image under `h` has at least continuum many points. -/
theorem exists_isGδ_isSeparable_continuum_le_mk_image {T : Type*} [TopologicalSpace T]
    [T2Space T] [SecondCountableTopology T] {h : X → T} {u t : Set X} (hu : IsOpen u)
    (ht : IsGδ t) (htres : t ∈ residual X) (hne : (u ∩ t).Nonempty)
    (hcont : ContinuousOn h (u ∩ t)) (hfib : ∀ z, IsMeagre (u ∩ t ∩ h ⁻¹' {z})) :
    ∃ B ⊆ u ∩ t, IsGδ B ∧ IsSeparable B ∧ 𝔠 ≤ #(h '' B) := by
  -- a countable set `D ⊆ u ∩ t` such that near each point of `D` there is a point of `D` with a
  -- different value of `h`
  obtain ⟨D, hDs, hDc, hDne, hsep⟩ := Metric.exists_countable_subset_forall_exists_dist_lt hne
    fun x hx ε hε ↦ exists_mem_dist_lt_ne_of_isMeagre hu htres hfib hx.1 hε
  have hG : IsGδ (u ∩ t) := hu.isGδ.inter ht
  exact ⟨closure D ∩ (u ∩ t), inter_subset_right, isClosed_closure.isGδ.inter hG,
    hDc.isSeparable.closure.mono inter_subset_left,
    continuum_le_mk_image_closure_inter hG hcont hDs hDc hDne hsep⟩

/-- Let `s` be a non-meagre set with the Baire property in a complete metric space, `h` a map
continuous on a comeagre set `G` whose fibres meet `s` in meagre sets. Then `s ∩ G` contains a
separable `Gδ` set whose image under `h` has at least continuum many points. -/
theorem BaireMeasurableSet.exists_isGδ_isSeparable_subset_continuum_le_mk_image {T : Type*}
    [TopologicalSpace T] [T2Space T] [SecondCountableTopology T] {h : X → T} {s G : Set X}
    (hs : BaireMeasurableSet s) (hm : ¬ IsMeagre s) (hG : G ∈ residual X)
    (hcont : ContinuousOn h G) (hfib : ∀ z, IsMeagre (s ∩ h ⁻¹' {z})) :
    ∃ B ⊆ s ∩ G, IsGδ B ∧ IsSeparable B ∧ 𝔠 ≤ #(h '' B) := by
  obtain ⟨u, t, hu, ht, htres, hsub, hne⟩ :=
    (hs.inter (.of_mem_residual hG)).exists_isOpen_isGδ_inter_subset
      (not_isMeagre_inter_of_mem_residual hm hG)
  obtain ⟨B, hBsub, hB⟩ := exists_isGδ_isSeparable_continuum_le_mk_image hu ht htres hne
    (hcont.mono fun x hx ↦ (hsub hx).2)
    fun z ↦ (hfib z).mono (inter_subset_inter_left _ (hsub.trans inter_subset_left))
  exact ⟨B, hBsub.trans hsub, hB⟩

/-- **A complete metric space with at most continuum many points has no Kuratowski partition.**
If `A i` are pairwise disjoint meagre subsets of such a space and the union of every subfamily has
the Baire property, then the union of all `A i` is meagre. -/
theorem isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum (hX : #X ≤ 𝔠) {ι : Type*}
    {A : ι → Set X} (hdisj : Pairwise (Disjoint on A)) (hmeagre : ∀ i, IsMeagre (A i))
    (hBP : ∀ J : Set ι, BaireMeasurableSet (⋃ i ∈ J, A i)) : IsMeagre (⋃ i, A i) := by
  by_contra hA
  have : Nonempty X := (nonempty_of_not_isMeagre hA).to_subtype.map Subtype.val
  apply hA
  obtain ⟨h, c, hc, hsep, hhBP⟩ :=
    exists_forall_baireMeasurableSet_preimage_of_pairwise_disjoint hdisj hBP
  -- an injection into `ℝ` makes the range of `h` separable
  obtain ⟨e⟩ := Cardinal.nonempty_embedding_real_of_mk_le_continuum hX
  obtain ⟨C, hC, hCc⟩ := exists_mem_residual_continuousOn_of_isSeparable_range
    (IsSeparable.of_separableSpace (range fun x ↦ e (h x))) fun V _ ↦ hhBP (e ⁻¹' V)
  obtain ⟨G, hGC, -, hGres⟩ := exists_isGδ_subset_of_mem_residual hC
  -- the test sets are the separable `Gδ` subsets of `G ∩ ⋃ i, A i` with large image
  refine isMeagre_iUnion_of_exists_mem_subset hc
    (𝔅 := {B | (IsGδ B ∧ IsSeparable B) ∧ B ⊆ G ∩ ⋃ i, A i ∧ 𝔠 ≤ #(h '' B)})
    ((mk_le_mk_of_subset fun B hB => hB.1).trans (mk_setOf_isGδ_isSeparable_le_continuum hX))
    (fun B hB => hB.2.2) fun J hJ => ?_
  obtain ⟨B, hBsub, hBG, hBs, hBc⟩ :=
    (hBP J).exists_isGδ_isSeparable_subset_continuum_le_mk_image hJ hGres (hCc.mono hGC)
      (isMeagre_inter_preimage_singleton hmeagre
        (fun i j x hx y hy hxy ↦ hsep i j x hx y hy (e.injective hxy)) (iUnion₂_subset_iUnion _ _))
  refine ⟨B, ⟨⟨hBG, hBs⟩, fun x hx ↦ ⟨(hBsub hx).2, iUnion₂_subset_iUnion _ _ (hBsub hx).1⟩,
    continuum_le_mk_of_continuum_le_mk_image e (by rwa [image_image])⟩,
    fun x hx ↦ (hBsub hx).1⟩

/-- A meagre set is contained in the union of a sequence of nowhere dense sets. -/
theorem IsMeagre.exists_seq_isNowhereDense {X : Type*} [TopologicalSpace X] {s : Set X}
    (hs : IsMeagre s) : ∃ N : ℕ → Set X, (∀ n, IsNowhereDense (N n)) ∧ s ⊆ ⋃ n, N n := by
  obtain ⟨S, hS, hSc, hsS⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hs
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ => ∅, fun _ => isNowhereDense_empty, by simpa using hsS⟩
  · obtain ⟨N, rfl⟩ := hSc.exists_eq_range hne
    exact ⟨N, fun n => hS _ (mem_range_self n), by simpa [sUnion_range] using hsS⟩

/-- If `O i` are pairwise disjoint open sets and every `N i` is nowhere dense, then the union of
the traces `N i ∩ O i` is nowhere dense. -/
theorem IsNowhereDense.iUnion_inter_of_pairwise_disjoint_isOpen {X : Type*} [TopologicalSpace X]
    {ι : Type*} {N O : ι → Set X} (hN : ∀ i, IsNowhereDense (N i)) (hO : ∀ i, IsOpen (O i))
    (hdisj : Pairwise (Disjoint on O)) : IsNowhereDense (⋃ i, N i ∩ O i) := by
  rw [IsNowhereDense]
  by_contra hne
  obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.2 hne
  obtain ⟨y, hyV, hyM⟩ := mem_closure_iff.1 (interior_subset hx) _ isOpen_interior hx
  obtain ⟨i, hyN, hyO⟩ := mem_iUnion.1 hyM
  -- inside `O i` the closure of the union is the closure of `N i`
  have hW : interior (closure (⋃ i, N i ∩ O i)) ∩ O i ⊆ closure (N i) := by
    intro w hw
    rw [mem_closure_iff]
    intro W' hW' hwW'
    obtain ⟨v, ⟨hvW', hvO⟩, hvM⟩ := mem_closure_iff.1 (interior_subset hw.1) (W' ∩ O i)
      (hW'.inter (hO i)) ⟨hwW', hw.2⟩
    obtain ⟨j, hvN, hvOj⟩ := mem_iUnion.1 hvM
    have hij : j = i := by
      by_contra hji
      exact (hdisj hji).le_bot ⟨hvOj, hvO⟩
    exact ⟨v, hvW', hij ▸ hvN⟩
  have hy : y ∈ interior (closure (N i)) :=
    interior_maximal hW (isOpen_interior.inter (hO i)) ⟨hyV, hyO⟩
  rw [hN i] at hy
  exact hy

/-- A union of meagre sets contained in pairwise disjoint open sets is meagre. -/
theorem isMeagre_iUnion_of_subset_of_pairwise_disjoint_isOpen {X : Type*} [TopologicalSpace X]
    {ι : Type*} {O R : ι → Set X} (hO : ∀ i, IsOpen (O i)) (hdisj : Pairwise (Disjoint on O))
    (hR : ∀ i, R i ⊆ O i) (hm : ∀ i, IsMeagre (R i)) : IsMeagre (⋃ i, R i) := by
  -- cover every `R i` by a sequence of nowhere dense sets
  choose N hN hRN using fun i => (hm i).exists_seq_isNowhereDense
  -- for every `n` the union of the `n`-th sets, cut down to the open sets, is nowhere dense
  refine (isMeagre_iUnion fun n => (IsNowhereDense.iUnion_inter_of_pairwise_disjoint_isOpen
    (N := fun i => N i n) (fun i => hN i n) hO hdisj).isMeagre).mono ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.1 hx
  obtain ⟨n, hn⟩ := mem_iUnion.1 (hRN i hi)
  exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨i, hn, hR i hi⟩⟩

/-- Two sets that agree on a residual set differ by a meagre set. -/
theorem isMeagre_diff_of_eventuallyEq_residual {X : Type*} [TopologicalSpace X] {s t : Set X}
    (h : s =ᶠ[residual X] t) : IsMeagre (s \ t) := by
  rw [IsMeagre]
  filter_upwards [h.mem_iff] with x hx hxst using hxst.2 (hx.1 hxst.1)

/-- In a Baire space, open sets agreeing with the members of a pairwise disjoint family on a
residual set are pairwise disjoint. -/
theorem Pairwise.disjoint_of_eventuallyEq_residual {X ι : Type*} [TopologicalSpace X]
    [BaireSpace X] {E O : ι → Set X} (hdisj : Pairwise (Disjoint on E)) (hO : ∀ i, IsOpen (O i))
    (hEO : ∀ i, E i =ᶠ[residual X] O i) : Pairwise (Disjoint on O) := by
  intro i j hij
  rw [Function.onFun, Set.disjoint_iff_inter_eq_empty]
  by_contra hne
  have hm : IsMeagre (O i ∩ O j) := by
    simpa [Set.disjoint_iff_inter_eq_empty.1 (hdisj hij)] using
      isMeagre_diff_of_eventuallyEq_residual ((hEO i).inter (hEO j)).symm
  obtain ⟨x, hx1, hx2⟩ := (dense_of_mem_residual hm).inter_open_nonempty _
    ((hO i).inter (hO j)) (Set.nonempty_iff_ne_empty.2 hne)
  exact hx2 hx1

/-- For a pairwise disjoint family `E` and a point `x` lying in `E i` whenever it lies in `O i`,
taking unions over `J` commutes with the difference: `x ∈ (⋃ E) \ (⋃ O) ↔ x ∈ ⋃ (E \ O)`. -/
theorem Set.mem_biUnion_diff_biUnion_iff {X ι : Type*} {E O : ι → Set X}
    (hdisj : Pairwise (Disjoint on E)) {x : X} (hx : ∀ i, x ∈ O i → x ∈ E i) (J : Set ι) :
    x ∈ (⋃ i ∈ J, E i) \ (⋃ i ∈ J, O i) ↔ x ∈ ⋃ i ∈ J, E i \ O i := by
  constructor
  · rintro ⟨hxW, hxO⟩
    obtain ⟨i, hiJ, hxi⟩ := mem_iUnion₂.1 hxW
    exact mem_iUnion₂.2 ⟨i, hiJ, hxi, fun hxOi ↦ hxO (mem_iUnion₂.2 ⟨i, hiJ, hxOi⟩)⟩
  · intro hxF
    obtain ⟨i, hiJ, hxi, hxOi⟩ := mem_iUnion₂.1 hxF
    refine ⟨mem_iUnion₂.2 ⟨i, hiJ, hxi⟩, fun hxO ↦ ?_⟩
    obtain ⟨j, hjJ, hxOj⟩ := mem_iUnion₂.1 hxO
    have hji : j ≠ i := fun h ↦ hxOi (h ▸ hxOj)
    exact (hdisj hji).le_bot ⟨hx j hxOj, hxi⟩

/-- In a complete metric space with at most continuum many points, a pairwise disjoint family of
sets such that the union of every subfamily has the Baire property agrees with a family of open
sets off a single meagre set. -/
theorem exists_isOpen_forall_mem_iff_of_pairwise_disjoint (hX : #X ≤ 𝔠) {ι : Type*}
    {E : ι → Set X} (hdisj : Pairwise (Disjoint on E))
    (hBP : ∀ J : Set ι, BaireMeasurableSet (⋃ i ∈ J, E i)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧
      ∃ M : Set X, IsMeagre M ∧ ∀ i, ∀ x ∉ M, (x ∈ E i ↔ x ∈ O i) := by
  choose O hO hEO using fun i ↦
    (by simpa using hBP {i} : BaireMeasurableSet (E i)).residualEq_isOpen
  have hM₁ : IsMeagre (⋃ i, O i \ E i) :=
    isMeagre_iUnion_of_subset_of_pairwise_disjoint_isOpen hO
      (hdisj.disjoint_of_eventuallyEq_residual hO hEO) (fun i ↦ sdiff_subset)
      fun i ↦ isMeagre_diff_of_eventuallyEq_residual (hEO i).symm
  have hM₂ : IsMeagre (⋃ i, E i \ O i) := by
    refine isMeagre_iUnion_of_pairwise_disjoint_of_mk_le_continuum hX
      (fun i j hij ↦ (hdisj hij).mono sdiff_subset sdiff_subset)
      (fun i ↦ isMeagre_diff_of_eventuallyEq_residual (hEO i)) fun J ↦ ?_
    refine ((hBP J).diff
      (isOpen_biUnion fun i (_ : i ∈ J) ↦ hO i).baireMeasurableSet).congr ?_
    filter_upwards [show (⋃ i, O i \ E i)ᶜ ∈ residual X from hM₁] with x hx
    refine propext (mem_biUnion_diff_biUnion_iff hdisj (fun i hxO ↦ ?_) J)
    by_contra hxE
    exact hx (mem_iUnion.2 ⟨i, hxO, hxE⟩)
  refine ⟨O, hO, (⋃ i, O i \ E i) ∪ ⋃ i, E i \ O i, hM₁.union hM₂, fun i x hx ↦ ?_⟩
  simp only [mem_union, mem_iUnion, Set.mem_sdiff, not_or, not_exists, not_and, not_not] at hx
  exact ⟨hx.2 i, hx.1 i⟩

/-- In a complete metric space with at most continuum many points, if the preimage under `f` of
every open set has the Baire property, then the preimages of the members of a pairwise disjoint
family of open sets agree with a family of open sets off a single meagre set. -/
theorem exists_isOpen_forall_mem_preimage_iff_of_pairwise_disjoint (hX : #X ≤ 𝔠) {Y ι : Type*}
    [TopologicalSpace Y] {f : X → Y} (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V))
    {V : ι → Set Y} (hVo : ∀ i, IsOpen (V i)) (hVdisj : Pairwise (Disjoint on V)) :
    ∃ O : ι → Set X, (∀ i, IsOpen (O i)) ∧
      ∃ M : Set X, IsMeagre M ∧ ∀ i, ∀ x ∉ M, (x ∈ f ⁻¹' V i ↔ x ∈ O i) := by
  refine exists_isOpen_forall_mem_iff_of_pairwise_disjoint hX
    (fun i j hij ↦ (hVdisj hij).preimage f) fun J ↦ ?_
  rw [← preimage_iUnion₂]
  exact hf _ (isOpen_biUnion fun i _ ↦ hVo i)

/-- Let `V m k` be covers of a pseudometric space `Y` (for every `m`) whose members become
uniformly small as `m` grows, and suppose that on `C` the preimage under `f` of each `V m k` agrees
with an open set `O m k`. Then `f` is continuous on `C`. -/
theorem continuousOn_of_forall_mem_preimage_iff_isOpen {X Y κ : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} {C : Set X} {V : ℕ → κ → Set Y} {O : ℕ → κ → Set X}
    (hO : ∀ m k, IsOpen (O m k))
    (hsmall : ∀ ε > 0, ∃ m, ∀ k, ∀ y ∈ V m k, ∀ y' ∈ V m k, dist y y' < ε)
    (hcov : ∀ m y, ∃ k, y ∈ V m k) (hVO : ∀ m k, ∀ x ∈ C, (f x ∈ V m k ↔ x ∈ O m k)) :
    ContinuousOn f C := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := hsmall ε hε
  obtain ⟨k, hk⟩ := hcov m (f x)
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((hO m k).mem_nhds ((hVO m k x hx).1 hk)),
    self_mem_nhdsWithin] with y hyO hyC
  exact hm k _ ((hVO m k y hyC).2 hyO) _ hk

/-- **A map with the Baire property from a complete metric space with at most continuum many
points to a pseudometric space is continuous on a comeagre set.** Neither space is assumed
separable. -/
theorem exists_mem_residual_continuousOn_of_mk_le_continuum (hX : #X ≤ 𝔠) {Y : Type*}
    [PseudoMetricSpace Y] {f : X → Y}
    (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V)) :
    ∃ C ∈ residual X, ContinuousOn f C := by
  choose V hVo hVsub hVcov hVdisj using fun m : ℕ =>
    Metric.exists_sigma_disjoint_cover (Y := Y) (show (0 : ℝ) < 1 / (m + 1) by positivity)
  choose O hO M hM hMO using fun m n ↦
    exists_isOpen_forall_mem_preimage_iff_of_pairwise_disjoint hX hf (hVo m n) (hVdisj m n)
  refine ⟨(⋃ m, ⋃ n, M m n)ᶜ, isMeagre_iUnion fun m => isMeagre_iUnion fun n => hM m n, ?_⟩
  refine continuousOn_of_forall_mem_preimage_iff_isOpen (κ := ℕ × Y)
    (V := fun m p ↦ V m p.1 p.2) (O := fun m p ↦ O m p.1 p.2) (fun m p ↦ hO m p.1 p.2)
    (fun ε hε ↦ ?_) (fun m y ↦ ?_) fun m p x hx ↦
      hMO m p.1 p.2 x fun hxM ↦ hx (mem_iUnion.2 ⟨m, mem_iUnion.2 ⟨p.1, hxM⟩⟩)
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (half_pos hε)
    refine ⟨m, fun p y hy y' hy' ↦ ?_⟩
    have h1 := Metric.mem_ball.1 (hVsub m p.1 p.2 hy)
    have h2 := Metric.mem_ball.1 (hVsub m p.1 p.2 hy')
    linarith [dist_triangle_right y y' p.2]
  · obtain ⟨n, d, hnd⟩ := hVcov m y
    exact ⟨(n, d), hnd⟩

end Baire

section Density

/-- A Hausdorff Fréchet–Urysohn space (for instance a metric space) with a dense subset of
cardinality at most the continuum has at most continuum many points. So for metric spaces the
hypothesis `#X ≤ 𝔠` of this file says that the density of `X` is at most the continuum. -/
theorem Dense.mk_le_continuum {X : Type u} [TopologicalSpace X] [T2Space X]
    [FrechetUrysohnSpace X] {s : Set X} (hs : Dense s) (hc : #s ≤ 𝔠) : #X ≤ 𝔠 := by
  have key : ∀ a : X, ∃ x : ℕ → s, Tendsto (fun n => (x n : X)) atTop (𝓝 a) := fun a => by
    obtain ⟨x, hx, hxa⟩ := mem_closure_iff_seq_limit.1 (hs a)
    exact ⟨fun n => ⟨x n, hx n⟩, hxa⟩
  choose x hx using key
  have hinj : Injective x := fun a b hab => tendsto_nhds_unique (hx a) (hab ▸ hx b)
  calc #X ≤ #(ℕ → s) := mk_le_of_injective hinj
    _ ≤ 𝔠 := by
      rw [mk_arrow]
      simp only [lift_uzero, mk_nat, lift_aleph0]
      exact (power_le_power_right hc).trans continuum_power_aleph0.le

end Density
