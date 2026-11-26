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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Card
public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Borel maps on Polish spaces have separable range

A Borel measurable map from a Polish space to a metric space has separable range
(`Measurable.isSeparable_range_of_polishSpace`). This is a classical theorem of ZFC; no
separability of the target is assumed.

The proof: if the range is not separable, it contains an uncountable set `D` whose points are at
mutual distance at least `ε`. Every subset of `D` is closed, so a right inverse `c` of `f` on `D`
(constant off `D`) has the property that the preimage of *every* subset of the source under
`c ∘ f` is Borel, and `c ∘ f` has uncountable range. After refining the topology `c ∘ f` is
continuous, and a Cantor scheme (`Continuous.exists_nat_bool_injective_comp`, a form of the perfect
set theorem for analytic sets) gives a continuous `φ` on the Cantor space with `c ∘ f ∘ φ`
injective. Then every subset of the Cantor space is Borel, which contradicts a cardinality count.

## Main statements

* `Continuous.exists_nat_bool_injective_comp`: a continuous map from a Polish space to a Hausdorff
  space with uncountable range is injective on a copy of the Cantor space. The splitting step uses
  `Set.nontrivial_image_condensation` (condensation points have at least two images) and
  `Metric.exists_mem_nhds_isClosed_subset_ediam_le` (small closed neighbourhoods). It applies
  `CantorScheme.exists_nat_bool_injective_comp_of_split` (a Cantor scheme built from a splitting
  procedure for a property of closed sets) and `CantorScheme.exists_continuous_injective_comp`
  (the map induced by a Cantor scheme with disjoint images of children).
* `Measurable.exists_nat_bool_injective_comp`: the same for Borel maps.
* `CantorScheme.Disjoint.injective_comp_map`: a Cantor scheme whose children have disjoint images
  under `h` induces a map which is injective after composing with `h`;
  `CantorScheme.vanishingDiam_of_ediam_cons_le`: diameters bounded by a null sequence.
* `Metric.exists_not_countable_pairwise_le_dist`: a non-separable set in a pseudometric space
  contains an uncountable `ε`-separated set. It uses `Set.exists_maximal_subset_pairwise` (a
  maximal subset of pairwise related points, by Zorn's lemma) and
  `Metric.exists_dist_lt_of_maximal_pairwise_le_dist` (a maximal `ε`-separated subset is an
  `ε`-net).
* `exists_not_measurableSet_borel_nat_bool`: the Cantor space has a non-Borel subset;
  `not_injective_comp_of_forall_measurableSet_preimage`: hence a map all of whose preimages are
  measurable is not injective on a continuous image of the Cantor space.
* `measurableSet_preimage_of_forall_subset`: a map constant off a set all of whose subsets are
  measurable has measurable preimages of all sets.
* `Set.exists_forall_apply_eq_of_subset_range`: a right inverse on a subset of the range, constant
  off it; `Set.not_countable_range_comp_of_forall_apply_eq`: composing with it keeps an
  uncountable range; `Metric.measurableSet_preimage_of_pairwise_le_dist`: a map constant off an
  `ε`-separated set has measurable preimages of all sets.
* `Measurable.isSeparable_range_of_polishSpace`: the theorem.
* `exists_mem_residual_continuousOn_of_isSeparable_range`: a map with separable range into a
  pseudometric space, such that preimages of open sets have the Baire property, is continuous on a
  comeagre set.
* `Measurable.exists_mem_residual_continuousOn_of_polishSpace`: a Borel map from a Polish space to a
  metric space is continuous on a comeagre set.
-/

public section

open Set Filter Function TopologicalSpace Topology Cardinal MeasureTheory
open scoped ENNReal

section Condensation

variable {X T : Type*} [TopologicalSpace X] {h : X → T} {C : Set X}

/-- If the image of `C` under `h` is uncountable, so is the image of the set of those points of
`C` all of whose neighbourhoods meet `C` in a set with uncountable image. -/
theorem Set.not_countable_image_condensation [SecondCountableTopology X]
    (hC : ¬ (h '' C).Countable) :
    ¬ (h '' {x ∈ C | ∀ U ∈ 𝓝 x, ¬ (h '' (C ∩ U)).Countable}).Countable := by
  intro hcount
  apply hC
  have hbad : (⋃ b ∈ {b ∈ countableBasis X | (h '' (C ∩ b)).Countable},
      h '' (C ∩ b)).Countable :=
    ((countable_countableBasis X).mono (sep_subset _ _)).biUnion fun b hb => hb.2
  refine (hcount.union hbad).mono ?_
  rintro _ ⟨x, hx, rfl⟩
  by_cases hx' : ∀ U ∈ 𝓝 x, ¬ (h '' (C ∩ U)).Countable
  · exact Or.inl ⟨x, ⟨hx, hx'⟩, rfl⟩
  · push Not at hx'
    obtain ⟨U, hU, hUc⟩ := hx'
    obtain ⟨b, hbB, hxb, hbU⟩ := (isBasis_countableBasis X).mem_nhds_iff.1 hU
    exact Or.inr (mem_biUnion
      (⟨hbB, hUc.mono (image_mono (inter_subset_inter_right _ hbU))⟩ :
        b ∈ {b ∈ countableBasis X | (h '' (C ∩ b)).Countable}) ⟨x, ⟨hx, hxb⟩, rfl⟩)

/-- If the image of `C` under `h` is uncountable, then the points of `C` all of whose
neighbourhoods meet `C` in a set with uncountable image have at least two distinct images. -/
theorem Set.nontrivial_image_condensation [SecondCountableTopology X]
    (hC : ¬ (h '' C).Countable) :
    (h '' {x ∈ C | ∀ U ∈ 𝓝 x, ¬ (h '' (C ∩ U)).Countable}).Nontrivial := by
  by_contra hs
  exact Set.not_countable_image_condensation hC (Set.not_nontrivial_iff.1 hs).countable

end Condensation

/-- Every neighbourhood `s` of a point `x` of a pseudometric space contains a closed
neighbourhood of `x` of diameter at most `ε`, for any `ε > 0`. -/
theorem Metric.exists_mem_nhds_isClosed_subset_ediam_le {X : Type*} [PseudoMetricSpace X]
    {x : X} {s : Set X} (hs : s ∈ 𝓝 x) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ∈ 𝓝 x, IsClosed t ∧ t ⊆ s ∧ Metric.ediam t ≤ ε := by
  have hε2 : 0 < ε / 2 := ENNReal.div_pos hε.ne' (by simp)
  obtain ⟨t, ht, htc, hts⟩ :=
    exists_mem_nhds_isClosed_subset (inter_mem hs (Metric.eball_mem_nhds x hε2))
  refine ⟨t, ht, htc, hts.trans inter_subset_left, ?_⟩
  refine (Metric.ediam_mono (hts.trans inter_subset_right)).trans ?_
  refine Metric.ediam_eball_le.trans_eq ?_
  rw [mul_comm, ENNReal.div_mul_cancel] <;> norm_num

section CantorScheme

open CantorScheme PiNat

/-- A Cantor scheme whose children have pairwise disjoint images under `h` induces a map which
is injective after composing with `h` (`CantorScheme.Disjoint.map_injective` is the case
`h = id`). -/
theorem CantorScheme.Disjoint.injective_comp_map {β α T : Type*} {A : List β → Set α} (h : α → T)
    (hA : CantorScheme.Disjoint fun l ↦ h '' A l) : Injective (h ∘ (inducedMap A).2) := by
  rintro x y hxy
  ext1
  apply res_injective
  ext n : 1
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [res_succ, List.cons.injEq]
    refine ⟨?_, ih⟩
    contrapose hA
    simp only [CantorScheme.Disjoint, _root_.Pairwise, Ne, not_forall, exists_prop]
    refine ⟨res x n, _, _, hA, not_disjoint_iff.2 ⟨h ((inducedMap A).2 x), ?_, ?_⟩⟩
    · rw [← res_succ]
      exact mem_image_of_mem h (map_mem _ _)
    · rw [show h ((inducedMap A).2 x) = h ((inducedMap A).2 y) from hxy, ih, ← res_succ]
      exact mem_image_of_mem h (map_mem _ _)

/-- A Cantor scheme whose sets at depth `n + 1` have diameter at most `u (n + 1)`, with `u → 0`,
has vanishing diameter. -/
theorem CantorScheme.vanishingDiam_of_ediam_cons_le {β α : Type*} [PseudoMetricSpace α]
    {A : List β → Set α} {u : ℕ → ℝ≥0∞} (hu : Tendsto u atTop (𝓝 0))
    (hA : ∀ a l, Metric.ediam (A (a :: l)) ≤ u (l.length + 1)) : VanishingDiam A := by
  intro x
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu (by simp) ?_
  rw [eventually_atTop]
  refine ⟨1, fun m hm ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa only [res_succ, res_length] using hA (x n) (res x n)

/-- Splitting step of the Cantor scheme: a closed set with uncountable image contains two closed
sets of small diameter with uncountable and disjoint images. -/
private theorem splitting {X T : Type*} [PseudoMetricSpace X] [SecondCountableTopology X]
    [TopologicalSpace T] [T2Space T] {h : X → T} (hh : Continuous h) {C : Set X}
    (hC : IsClosed C) (hunc : ¬ (h '' C).Countable) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ C₀ C₁ : Set X,
      (IsClosed C₀ ∧ ¬ (h '' C₀).Countable ∧ C₀ ⊆ C ∧ Metric.ediam C₀ ≤ ε) ∧
      (IsClosed C₁ ∧ ¬ (h '' C₁).Countable ∧ C₁ ⊆ C ∧ Metric.ediam C₁ ≤ ε) ∧
      Disjoint (h '' C₀) (h '' C₁) := by
  obtain ⟨_, ⟨x₀, ⟨-, hx₀⟩, rfl⟩, _, ⟨x₁, ⟨-, hx₁⟩, rfl⟩, hne⟩ :=
    Set.nontrivial_image_condensation hunc
  obtain ⟨V₀, V₁, hV₀, hV₁, h0, h1, hV⟩ := t2_separation hne
  have key : ∀ x, (∀ U ∈ 𝓝 x, ¬ (h '' (C ∩ U)).Countable) → ∀ V, IsOpen V → h x ∈ V →
      ∃ D, (IsClosed D ∧ ¬ (h '' D).Countable ∧ D ⊆ C ∧ Metric.ediam D ≤ ε) ∧ h '' D ⊆ V := by
    intro x hx V hV hxV
    obtain ⟨t, ht, htc, hts, htd⟩ :=
      Metric.exists_mem_nhds_isClosed_subset_ediam_le ((hV.preimage hh).mem_nhds hxV) hε
    exact ⟨C ∩ t, ⟨hC.inter htc, hx t ht, inter_subset_left,
      (Metric.ediam_mono inter_subset_right).trans htd⟩,
      image_subset_iff.2 (inter_subset_right.trans hts)⟩
  obtain ⟨C₀, hC₀, hC₀V⟩ := key x₀ hx₀ V₀ hV₀ h0
  obtain ⟨C₁, hC₁, hC₁V⟩ := key x₁ hx₁ V₁ hV₁ h1
  exact ⟨C₀, C₁, hC₀, hC₁, hV.mono hC₀V hC₁V⟩

/-- A Cantor scheme on a complete space whose sets are nonempty and contain the closures of
their children, with vanishing diameter and with pairwise disjoint images of children under `h`,
induces a continuous map `φ` on the whole of `ℕ → β` such that `h ∘ φ` is injective. -/
theorem CantorScheme.exists_continuous_injective_comp {β α T : Type*} [TopologicalSpace β]
    [DiscreteTopology β] [PseudoMetricSpace α] [CompleteSpace α] {A : List β → Set α}
    (h : α → T) (hanti : ClosureAntitone A) (hdiam : VanishingDiam A)
    (hne : ∀ l, (A l).Nonempty) (hA : CantorScheme.Disjoint fun l ↦ h '' A l) :
    ∃ φ : (ℕ → β) → α, Continuous φ ∧ Injective (h ∘ φ) := by
  have hdom (x : ℕ → β) : x ∈ (inducedMap A).1 := by
    rw [hanti.map_of_vanishingDiam hdiam hne]
    exact mem_univ x
  exact ⟨fun x ↦ (inducedMap A).2 ⟨x, hdom x⟩, hdiam.map_continuous.comp (by fun_prop),
    (hA.injective_comp_map h).comp fun x y hxy ↦ congrArg Subtype.val hxy⟩

/-- **Cantor scheme from a splitting procedure.** Let `p` be a property of closed nonempty
subsets of a complete pseudometric space, satisfied by `univ`, such that every set with `p`
contains two sets with `p` of arbitrarily small diameter whose images under `h` are disjoint.
Then there is a continuous `φ` on the Cantor space with `h ∘ φ` injective. -/
theorem CantorScheme.exists_nat_bool_injective_comp_of_split {α T : Type*}
    [PseudoMetricSpace α] [CompleteSpace α] {h : α → T} {p : Set α → Prop} (huniv : p univ)
    (hcl : ∀ C, p C → IsClosed C) (hne : ∀ C, p C → C.Nonempty)
    (hsplit : ∀ C, p C → ∀ ε : ℝ≥0∞, 0 < ε → ∃ C₀ C₁ : Set α,
      (p C₀ ∧ C₀ ⊆ C ∧ Metric.ediam C₀ ≤ ε) ∧ (p C₁ ∧ C₁ ⊆ C ∧ Metric.ediam C₁ ≤ ε) ∧
        Disjoint (h '' C₀) (h '' C₁)) :
    ∃ φ : (ℕ → Bool) → α, Continuous φ ∧ Injective (h ∘ φ) := by
  obtain ⟨u, -, upos, hu⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  choose C0 C1 h0 h1 hdisj using hsplit
  let S (a : Bool) (C : Subtype p) (n : ℕ) : Subtype p :=
    bif a then ⟨_, (h1 C.1 C.2 _ (upos n).1).1⟩ else ⟨_, (h0 C.1 C.2 _ (upos n).1).1⟩
  have hS (a : Bool) (C : Subtype p) (n : ℕ) :
      (S a C n).1 ⊆ C.1 ∧ Metric.ediam (S a C n).1 ≤ u n := by
    cases a
    exacts [(h0 ..).2, (h1 ..).2]
  let D (l : List Bool) : Subtype p := l.rec ⟨univ, huniv⟩ fun a l C ↦ S a C (l.length + 1)
  refine CantorScheme.exists_continuous_injective_comp (A := fun l ↦ (D l).1) h
    (Antitone.closureAntitone (fun l a ↦ (hS a _ _).1) fun l ↦ hcl _ (D l).2)
    (CantorScheme.vanishingDiam_of_ediam_cons_le hu fun a l ↦ (hS a _ _).2)
    (fun l ↦ hne _ (D l).2) fun l a b hab ↦ ?_
  cases a <;> cases b
  exacts [absurd rfl hab, hdisj .., (hdisj ..).symm, absurd rfl hab]

/-- A continuous map from a Polish space to a Hausdorff space with uncountable range is injective
on a continuous image of the Cantor space. (A form of the perfect set theorem for analytic
sets.) -/
theorem Continuous.exists_nat_bool_injective_comp {X T : Type*} [TopologicalSpace X]
    [PolishSpace X] [TopologicalSpace T] [T2Space T] {h : X → T} (hh : Continuous h)
    (hunc : ¬ (range h).Countable) :
    ∃ φ : (ℕ → Bool) → X, Continuous φ ∧ Injective (h ∘ φ) := by
  let := upgradeIsCompletelyMetrizable X
  exact CantorScheme.exists_nat_bool_injective_comp_of_split
    (p := fun C ↦ IsClosed C ∧ ¬ (h '' C).Countable) ⟨isClosed_univ, by rwa [image_univ]⟩
    (fun C hC ↦ hC.1) (fun C hC ↦ nonempty_iff_ne_empty.2 fun he ↦ hC.2 (by simp [he]))
    fun C hC ε hε ↦ by simpa only [and_assoc] using splitting hh hC.1 hC.2 hε

end CantorScheme

/-- A Borel measurable map from a Polish space to a Hausdorff space, with second-countable and
uncountable range, is injective on a continuous image of the Cantor space. -/
theorem Measurable.exists_nat_bool_injective_comp {X T : Type*} [tX : TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [tT : TopologicalSpace T] [T2Space T]
    [MeasurableSpace T] [OpensMeasurableSpace T] {h : X → T} [SecondCountableTopology (range h)]
    (hh : Measurable h) (hunc : ¬ (range h).Countable) :
    ∃ φ : (ℕ → Bool) → X, Continuous φ ∧ Injective (h ∘ φ) := by
  obtain ⟨t', ht', hcont, hpol⟩ := hh.exists_continuous
  obtain ⟨φ, hφ, hinj⟩ :=
    @Continuous.exists_nat_bool_injective_comp X T t' hpol tT _ h hcont hunc
  exact ⟨φ, continuous_le_rng ht' hφ, hinj⟩

/-- Every subset `s` contains a maximal subset whose points are pairwise related by `r` (Zorn's
lemma). -/
theorem Set.exists_maximal_subset_pairwise {α : Type*} (s : Set α) (r : α → α → Prop) :
    ∃ N : Set α, Maximal (fun N ↦ N ⊆ s ∧ N.Pairwise r) N :=
  zorn_subset _ fun c hc hchain ↦ ⟨⋃₀ c, ⟨sUnion_subset fun _ hN ↦ (hc hN).1,
    (pairwise_sUnion hchain.directedOn).2 fun _ hN ↦ (hc hN).2⟩, fun _ hN ↦ subset_sUnion_of_mem hN⟩

/-- A maximal `ε`-separated subset `N` of `s`, for `ε > 0`, is an `ε`-net of `s`: every point of
`s` is at distance less than `ε` from a point of `N`. -/
theorem Metric.exists_dist_lt_of_maximal_pairwise_le_dist {Y : Type*} [PseudoMetricSpace Y]
    {s N : Set Y} {ε : ℝ} (hε : 0 < ε)
    (hN : Maximal (fun N ↦ N ⊆ s ∧ N.Pairwise fun a b ↦ ε ≤ dist a b) N) {y : Y} (hy : y ∈ s) :
    ∃ b ∈ N, dist y b < ε := by
  by_contra! hcon
  have hyN : y ∉ N := fun hmem ↦ (hcon y hmem).not_gt (by rwa [dist_self])
  have hsymm : Std.Symm (α := Y) (fun a b ↦ ε ≤ dist a b) :=
    ⟨fun a b hab ↦ by rwa [dist_comm]⟩
  exact hyN (hN.2 ⟨insert_subset hy hN.1.1, pairwise_insert_of_symm.2 ⟨hN.1.2,
    fun b hb _ ↦ hcon b hb⟩⟩ (subset_insert _ _) (mem_insert _ _))

/-- A set that is not separable in a pseudometric space contains an uncountable set whose points
are at mutual distance at least `ε`, for some `ε > 0`. -/
theorem Metric.exists_not_countable_pairwise_le_dist {Y : Type*} [PseudoMetricSpace Y]
    {s : Set Y} (hs : ¬ IsSeparable s) :
    ∃ ε > 0, ∃ D ⊆ s, ¬ D.Countable ∧ D.Pairwise fun a b => ε ≤ dist a b := by
  by_contra H
  have H' : ∀ ε > 0, ∀ D ⊆ s, (D.Pairwise fun a b => ε ≤ dist a b) → D.Countable :=
    fun ε hε D hD hp => by_contra fun hc => H ⟨ε, hε, D, hD, hc, hp⟩
  apply hs
  choose N hN using fun n : ℕ ↦
    Set.exists_maximal_subset_pairwise s fun a b ↦ 1 / ((n : ℝ) + 1) ≤ dist a b
  refine ⟨⋃ n, N n, countable_iUnion fun n ↦ H' _ (by positivity) _ (hN n).1.1 (hN n).1.2,
    fun y hy ↦ Metric.mem_closure_iff.2 fun ε hε ↦ ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  obtain ⟨b, hb, hyb⟩ :=
    Metric.exists_dist_lt_of_maximal_pairwise_le_dist (by positivity) (hN n) hy
  exact ⟨b, mem_iUnion.2 ⟨n, hb⟩, hyb.trans hn⟩

/-- The Cantor space has a subset that is not Borel (by counting). -/
theorem exists_not_measurableSet_borel_nat_bool :
    ∃ E : Set (ℕ → Bool), ¬ MeasurableSet[borel (ℕ → Bool)] E := by
  by_contra hall
  push Not at hall
  have hb : borel (ℕ → Bool) = MeasurableSpace.generateFrom (countableBasis (ℕ → Bool)) :=
    (isBasis_countableBasis (ℕ → Bool)).borel_eq_generateFrom
  have h1 : #{t : Set (ℕ → Bool) |
      MeasurableSet[MeasurableSpace.generateFrom (countableBasis (ℕ → Bool))] t} ≤ 𝔠 :=
    MeasurableSpace.cardinal_measurableSet_le_continuum
      ((countable_countableBasis _).le_aleph0.trans aleph0_le_continuum)
  have h2 : {t : Set (ℕ → Bool) |
      MeasurableSet[MeasurableSpace.generateFrom (countableBasis (ℕ → Bool))] t} = Set.univ :=
    Set.eq_univ_of_forall fun t => hb ▸ hall t
  rw [h2, mk_univ, mk_set] at h1
  have h3 : #(ℕ → Bool) = 𝔠 := by simp
  rw [h3] at h1
  exact (cantor 𝔠).not_ge h1

/-- A map which is constant off a set `D`, all of whose subsets are measurable, has measurable
preimages of *all* sets. -/
theorem measurableSet_preimage_of_forall_subset {Y Z : Type*} [MeasurableSpace Y] {D : Set Y}
    (hD : ∀ T ⊆ D, MeasurableSet T) {c : Y → Z} {z₀ : Z} (hc : ∀ y ∉ D, c y = z₀)
    (S : Set Z) : MeasurableSet (c ⁻¹' S) := by
  classical
  have hDc : MeasurableSet Dᶜ := (hD D subset_rfl).compl
  have hcompl : c ⁻¹' S ∩ Dᶜ = if z₀ ∈ S then Dᶜ else ∅ := by
    ext y
    by_cases hy : y ∈ D <;> split_ifs with hS <;> simp [hy, hc y, hS]
  rw [← inter_union_compl (c ⁻¹' S) D, hcompl]
  refine (hD _ inter_subset_right).union ?_
  split_ifs
  exacts [hDc, MeasurableSet.empty]

/-- If every subset of the source is the preimage of a measurable set under `F`, then `F` is not
injective on any continuous image of the Cantor space, since the Cantor space has a non-Borel
subset. -/
theorem not_injective_comp_of_forall_measurableSet_preimage {X Z : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [BorelSpace X] {F : X → Z} (hF : ∀ S, MeasurableSet (F ⁻¹' S))
    {φ : (ℕ → Bool) → X} (hφ : Continuous φ) : ¬ Injective (F ∘ φ) := by
  intro hinj
  obtain ⟨E, hE⟩ := exists_not_measurableSet_borel_nat_bool
  apply hE
  have hφm : @Measurable _ _ (borel _) ‹MeasurableSpace X› φ := by
    rw [BorelSpace.measurable_eq (α := X)]
    exact hφ.borel_measurable
  rw [← hinj.preimage_image E, preimage_comp]
  exact hφm (hF _)

/-- A map `f` has a right inverse `c` on any subset `D` of its range, which can be chosen constant
(equal to any given `x₀`) off `D`. -/
theorem Set.exists_forall_apply_eq_of_subset_range {X Y : Type*} {f : X → Y} {D : Set Y}
    (hD : D ⊆ range f) (x₀ : X) :
    ∃ c : Y → X, (∀ y ∈ D, f (c y) = y) ∧ ∀ y ∉ D, c y = x₀ := by
  classical
  have : Nonempty X := ⟨x₀⟩
  refine ⟨D.piecewise (invFun f) fun _ ↦ x₀, fun y hy ↦ ?_, fun y hy ↦
    piecewise_eq_of_notMem _ _ _ hy⟩
  rw [piecewise_eq_of_mem _ _ _ hy]
  exact invFun_eq (hD hy)

/-- If `c` is a right inverse of `f` on an uncountable set `D`, then `c ∘ f` has uncountable
range, since `D ⊆ f '' range (c ∘ f)`. -/
theorem Set.not_countable_range_comp_of_forall_apply_eq {X Y : Type*} {f : X → Y} {c : Y → X}
    {D : Set Y} (hD : ¬ D.Countable) (hc : ∀ y ∈ D, f (c y) = y) :
    ¬ (range (c ∘ f)).Countable := fun hcount ↦ hD <| (hcount.image f).mono fun y hy ↦ by
  exact ⟨c y, ⟨c y, by simp [hc y hy]⟩, hc y hy⟩

/-- In a metric space, a map `c` which is constant off an `ε`-separated set `D` (with `ε > 0`) has
measurable preimages of *all* sets: every subset of `D` is closed. -/
theorem Metric.measurableSet_preimage_of_pairwise_le_dist {Y Z : Type*} [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {D : Set Y} {ε : ℝ} (hε : 0 < ε)
    (hD : D.Pairwise fun a b => ε ≤ dist a b) {c : Y → Z} {z₀ : Z} (hc : ∀ y ∉ D, c y = z₀)
    (S : Set Z) : MeasurableSet (c ⁻¹' S) :=
  measurableSet_preimage_of_forall_subset (fun _ hT ↦
    (Metric.isClosed_of_pairwise_le_dist hε (hD.mono hT)).measurableSet) hc S

/-- **A Borel measurable map from a Polish space to a metric space has separable range.** -/
theorem Measurable.isSeparable_range_of_polishSpace {X Y : Type*} [tX : TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {f : X → Y} (hf : Measurable f) : IsSeparable (range f) := by
  by_contra hsep
  obtain ⟨ε, hε, D, hDr, hDunc, hDsep⟩ := Metric.exists_not_countable_pairwise_le_dist hsep
  obtain ⟨d, hd⟩ : D.Nonempty := nonempty_iff_ne_empty.2 fun h ↦ hDunc (h ▸ countable_empty)
  obtain ⟨x₀, -⟩ := hDr hd
  -- a right inverse `c` of `f` on `D`, constant off `D`; every subset of `D` is closed
  obtain ⟨c, hcD, hcD'⟩ := Set.exists_forall_apply_eq_of_subset_range hDr x₀
  have hh : ∀ S : Set X, MeasurableSet ((c ∘ f) ⁻¹' S) := fun S ↦
    hf (Metric.measurableSet_preimage_of_pairwise_le_dist hε hDsep hcD' S)
  -- a Cantor set on which `c ∘ f` is injective contradicts the count of Borel sets
  have hm : Measurable (c ∘ f) := fun S _ ↦ hh S
  obtain ⟨φ, hφ, hinj⟩ :=
    hm.exists_nat_bool_injective_comp (Set.not_countable_range_comp_of_forall_apply_eq hDunc hcD)
  exact not_injective_comp_of_forall_measurableSet_preimage hh hφ hinj

/-- A map with separable range into a pseudometric space, such that the preimages of open sets
have the Baire property, is continuous on a comeagre set. -/
theorem exists_mem_residual_continuousOn_of_isSeparable_range {X Y : Type*} [TopologicalSpace X]
    [PseudoMetricSpace Y] {f : X → Y} (hsep : IsSeparable (range f))
    (hf : ∀ V : Set Y, IsOpen V → BaireMeasurableSet (f ⁻¹' V)) :
    ∃ C ∈ residual X, ContinuousOn f C := by
  obtain ⟨c, hc, hcl⟩ := hsep
  have : Countable c := hc.to_subtype
  choose O hO hOeq using fun p : c × ℚ =>
    (hf (Metric.ball (p.1 : Y) (p.2 : ℝ)) Metric.isOpen_ball).residualEq_isOpen
  refine ⟨⋂ p : c × ℚ, {x | x ∈ f ⁻¹' Metric.ball (p.1 : Y) (p.2 : ℝ) ↔ x ∈ O p},
    countable_iInter_mem.2 fun p => (hOeq p).mem_iff, ?_⟩
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.1 (hcl (mem_range_self x)) (ε / 3) (by positivity)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show ε / 3 < ε / 2 by linarith)
  have hxO : x ∈ O (⟨y, hy⟩, q) :=
    (mem_iInter.1 hx (⟨y, hy⟩, q)).1 (by
      simp only [mem_preimage, Metric.mem_ball]
      linarith)
  filter_upwards [inter_mem_nhdsWithin _ ((hO _).mem_nhds hxO)] with z hz
  have hzp := (mem_iInter.1 hz.1 (⟨y, hy⟩, q)).2 hz.2
  simp only [mem_preimage, Metric.mem_ball] at hzp
  calc dist (f z) (f x) ≤ dist (f z) y + dist (f x) y := dist_triangle_right _ _ _
    _ < ε := by linarith

/-- A Borel measurable map from a Polish space to a metric space is continuous on a comeagre set.
No separability of the target is assumed. -/
theorem Measurable.exists_mem_residual_continuousOn_of_polishSpace {X Y : Type*}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {f : X → Y} (hf : Measurable f) :
    ∃ C ∈ residual X, ContinuousOn f C :=
  exists_mem_residual_continuousOn_of_isSeparable_range hf.isSeparable_range_of_polishSpace
    fun _ hV => (hf hV.measurableSet).baireMeasurableSet
