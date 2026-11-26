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

public import FormalConjecturesForMathlib.Topology.Algebra.Group.Pettis
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Order.CompletePartialOrder

/-!
# An automatic continuity lemma

Let `T : G →* H` be a (not necessarily continuous) homomorphism with dense range from a Baire
topological group into a Polish group, and let `μ : H → Y` be a continuous map into a Polish space.
Fix a σ-algebra on `G` all of whose sets have the Baire property (the Borel σ-algebra, or the
σ-algebra of all sets with the Baire property). If all the maps `x ↦ μ (T g * T x * T g')` are
measurable, then `μ ∘ T` is continuous.

Idea: `h ≈ h'` iff `μ (a * h * b) = μ (a * h' * b)` for all `a, b` is a closed congruence on `H`.
The continuous map `Φ h = (μ (a * h * b))_{a, b ∈ D}` (`D` countable dense) separates the classes,
`Φ ∘ T` is Borel, and by Lusin's separation theorem for analytic sets the preimage under `T` of
every saturated open set is Borel (`AutomaticContinuity.measurableSet_preimage`, via
`IsOpen.exists_measurableSet_preimage_eq` and `AutomaticContinuity.Rel.of_dense`). Pettis' lemma
then gives continuity "modulo the congruence".
-/

@[expose] public section

namespace AutomaticContinuity

open Filter Topology Set

variable {G H Y : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  {mG : MeasurableSpace G}
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H]
  [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- The congruence on `H` induced by `μ`. -/
def Rel (μ : H → Y) (h h' : H) : Prop := ∀ a b, μ (a * h * b) = μ (a * h' * b)

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Rel.symm {μ : H → Y} {h h' : H} (r : Rel μ h h') : Rel μ h' h := fun a b => (r a b).symm

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Rel.trans {μ : H → Y} {h h' h'' : H} (r : Rel μ h h') (r' : Rel μ h' h'') :
    Rel μ h h'' := fun a b => (r a b).trans (r' a b)

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Rel.mul_left {μ : H → Y} {h h' : H} (r : Rel μ h h') (c : H) :
    Rel μ (c * h) (c * h') := fun a b => by
  have := r (a * c) b
  simpa [mul_assoc] using this

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem Rel.mul_right {μ : H → Y} {h h' : H} (r : Rel μ h h') (c : H) :
    Rel μ (h * c) (h' * c) := fun a b => by
  have := r a (c * b)
  simpa [mul_assoc] using this

/-- A set saturated for the congruence. -/
def Sat (μ : H → Y) (O : Set H) : Prop := ∀ h h', h ∈ O → Rel μ h h' → h' ∈ O

omit [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] in
/-- All maps `x ↦ μ (a * T x * b)` are Borel. -/
theorem measurable_translate {μ : H → Y} (T : G →* H) (hT : DenseRange T) (hμ : Continuous μ)
    (hB : ∀ g g', Measurable fun x => μ (T g * T x * T g')) (a b : H) :
    Measurable fun x => μ (a * T x * b) := by
  obtain ⟨u, hu, hua⟩ := mem_closure_iff_seq_limit.mp (hT a)
  obtain ⟨v, hv, hvb⟩ := mem_closure_iff_seq_limit.mp (hT b)
  choose g hg using hu
  choose g' hg' using hv
  refine measurable_of_tendsto_metrizable (fun k => hB (g k) (g' k)) ?_
  rw [tendsto_pi_nhds]
  intro x
  have hc : Continuous fun p : H × H => μ (p.1 * T x * p.2) := by fun_prop
  have := (hc.tendsto (a, b)).comp (hua.prodMk_nhds hvb)
  simpa [Function.comp_def, hg, hg'] using this

/-- **Lusin separation for an open set.** If a continuous map `Φ` on a Polish space never takes
the same value inside and outside an open set `O`, then `O` is the preimage of a Borel set. -/
theorem _root_.IsOpen.exists_measurableSet_preimage_eq {X Z : Type*} [TopologicalSpace X]
    [PolishSpace X] [TopologicalSpace Z] [T2Space Z] [MeasurableSpace Z] [OpensMeasurableSpace Z]
    {Φ : X → Z} (hΦ : Continuous Φ) {O : Set X} (hO : IsOpen O)
    (hsep : ∀ x ∈ O, ∀ x' ∉ O, Φ x ≠ Φ x') : ∃ B, MeasurableSet B ∧ Φ ⁻¹' B = O := by
  have hdisj : Disjoint (Φ '' O) (Φ '' Oᶜ) := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨x', hx', e⟩
    exact hsep x hx x' hx' e.symm
  obtain ⟨B, h1B, h2B, hBm⟩ := (hO.analyticSet_image hΦ).measurablySeparable
    ((hO.isClosed_compl.analyticSet).image_of_continuous hΦ) hdisj
  refine ⟨B, hBm, Set.Subset.antisymm (fun x hx => ?_) fun x hx => h1B ⟨x, hx, rfl⟩⟩
  by_contra hx'
  exact Set.disjoint_left.mp h2B ⟨x, hx', rfl⟩ hx

omit [PolishSpace H] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Two elements are congruent as soon as `μ (a * h * b) = μ (a * h' * b)` for `a, b` in a dense
set. -/
theorem Rel.of_dense [T2Space Y] {μ : H → Y} (hμ : Continuous μ) {D : Set H} (hD : Dense D)
    {h h' : H} (e : ∀ a ∈ D, ∀ b ∈ D, μ (a * h * b) = μ (a * h' * b)) : Rel μ h h' := by
  have hf : Continuous fun p : H × H => μ (p.1 * h * p.2) := by fun_prop
  have hf' : Continuous fun p : H × H => μ (p.1 * h' * p.2) := by fun_prop
  exact fun a b => congrFun (hf.ext_on (hD.prod hD) hf' fun p hp => e p.1 hp.1 p.2 hp.2) (a, b)

omit [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] in
/-- The preimage under `T` of a saturated open set is Borel. -/
theorem measurableSet_preimage {μ : H → Y} (T : G →* H) (hT : DenseRange T) (hμ : Continuous μ)
    (hB : ∀ g g', Measurable fun x => μ (T g * T x * T g')) {O : Set H} (hO : IsOpen O)
    (hsat : Sat μ O) : MeasurableSet (T ⁻¹' O) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  let Φ : H → (D × D → Y) := fun h p => μ (p.1 * h * p.2)
  obtain ⟨B, hBm, hΦB⟩ := hO.exists_measurableSet_preimage_eq (Φ := Φ)
    (continuous_pi fun p => by fun_prop) fun h hh h' hh' e => hh' (hsat h h' hh
      (Rel.of_dense hμ hDd fun a ha b hb => congrFun e (⟨a, ha⟩, ⟨b, hb⟩)))
  rw [← hΦB]
  exact (measurable_pi_iff.mpr fun p => measurable_translate T hT hμ hB p.1 p.2) hBm

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Multiplying by elements congruent to `1` on both sides does not change the class. -/
theorem Rel.inv_mul_mul {μ : H → Y} {k₁ k₂ : H} (hk₁ : Rel μ k₁ 1) (hk₂ : Rel μ k₂ 1) (x : H) :
    Rel μ (k₁⁻¹ * x * k₂) x := by
  have hk₁' : Rel μ k₁⁻¹ 1 := by simpa using (hk₁.mul_left k₁⁻¹).symm
  have r₁ : Rel μ (k₁⁻¹ * x * k₂) (k₁⁻¹ * x) := by simpa using hk₂.mul_left (k₁⁻¹ * x)
  have r₂ : Rel μ (k₁⁻¹ * x) x := by simpa using hk₁'.mul_right x
  exact r₁.trans r₂

/-- The saturation `{h | ∃ k ≈ 1, h * k⁻¹ ∈ W}` of a set `W` for the congruence. -/
def saturation (μ : H → Y) (W : Set H) : Set H := {h | ∃ k, Rel μ k 1 ∧ h * k⁻¹ ∈ W}

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem subset_saturation (μ : H → Y) (W : Set H) : W ⊆ saturation μ W :=
  fun h hh => ⟨1, fun _ _ => rfl, by simpa using hh⟩

omit [PolishSpace H] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
theorem isOpen_saturation (μ : H → Y) {W : Set H} (hW : IsOpen W) :
    IsOpen (saturation μ W) := by
  have : saturation μ W = ⋃ k ∈ {k | Rel μ k 1}, (fun h : H => h * k⁻¹) ⁻¹' W := by
    ext h; simp [saturation]
  rw [this]
  exact isOpen_biUnion fun k _ => hW.preimage (by fun_prop)

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- The saturation of a set is saturated. -/
theorem sat_saturation (μ : H → Y) (W : Set H) : Sat μ (saturation μ W) := by
  rintro h h' ⟨k, hk, hmem⟩ r
  refine ⟨(h * k⁻¹)⁻¹ * h', ?_, by simpa [mul_assoc] using hmem⟩
  -- `k * h⁻¹ * h' ≈ k * h⁻¹ * h = k ≈ 1`
  have r₁ : Rel μ ((h * k⁻¹)⁻¹ * h') ((h * k⁻¹)⁻¹ * h) := r.symm.mul_left _
  rw [show (h * k⁻¹)⁻¹ * h = k by group] at r₁
  exact r₁.trans hk

omit [TopologicalSpace H] [IsTopologicalGroup H] [PolishSpace H] [TopologicalSpace Y]
  [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- If `c⁻¹ * x` and `c⁻¹ * y` lie in the saturation of `W` and `W⁻¹ * W ⊆ V` with `V`
saturated, then `x⁻¹ * y ∈ V`. -/
theorem inv_mul_mem_of_mem_saturation {μ : H → Y} {W V : Set H}
    (hW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁⁻¹ * w₂ ∈ V) (hsat : Sat μ V) {c x y : H}
    (hx : c⁻¹ * x ∈ saturation μ W) (hy : c⁻¹ * y ∈ saturation μ W) : x⁻¹ * y ∈ V := by
  obtain ⟨k₁, hk₁, hm₁⟩ := hx
  obtain ⟨k₂, hk₂, hm₂⟩ := hy
  rw [show x⁻¹ * y = k₁⁻¹ * ((c⁻¹ * x * k₁⁻¹)⁻¹ * (c⁻¹ * y * k₂⁻¹)) * k₂ by group]
  exact hsat _ _ (hW _ hm₁ _ hm₂) (Rel.inv_mul_mul hk₁ hk₂ _).symm

omit [PolishSpace H] [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- In a topological group every neighbourhood `V` of `1` contains `W⁻¹ * W` for an open
`W ∋ 1`. -/
theorem exists_isOpen_inv_mul_mem {V : Set H} (hV : V ∈ 𝓝 (1 : H)) :
    ∃ W : Set H, IsOpen W ∧ (1 : H) ∈ W ∧ ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁⁻¹ * w₂ ∈ V := by
  obtain ⟨W, hWo, hW1, hW⟩ := exists_open_nhds_one_split hV
  exact ⟨W ∩ W⁻¹, hWo.inter hWo.inv, ⟨hW1, by simpa using hW1⟩,
    fun w₁ hw₁ w₂ hw₂ => hW _ hw₁.2 _ hw₂.1⟩

omit [IsTopologicalGroup G] [PolishSpace H] [TopologicalSpace Y] [PolishSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] in
/-- For any map `f` from a Baire group into a separable group and any open `W ∋ 1`, the preimage
of some left translate `c * W` is not meagre. -/
theorem exists_not_isMeagre_preimage_inv_mul_mem [TopologicalSpace.SeparableSpace H] (f : G → H)
    {W : Set H} (hW : IsOpen W) (h1 : (1 : H) ∈ W) :
    ∃ c : H, ¬ IsMeagre (f ⁻¹' {h | c⁻¹ * h ∈ W}) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense H
  have : Countable D := hDc.to_subtype
  by_contra! hall
  have huniv : (⋃ c : D, f ⁻¹' {h | (c : H)⁻¹ * h ∈ W}) = univ := by
    refine eq_univ_of_forall fun x => mem_iUnion.2 ?_
    have ho : IsOpen {c : H | c⁻¹ * f x ∈ W} := hW.preimage (by fun_prop)
    obtain ⟨c, hc₁, hc₂⟩ := hDd.inter_open_nonempty _ ho ⟨f x, by simpa using h1⟩
    exact ⟨⟨c, hc₂⟩, hc₁⟩
  have hU : IsMeagre (⋃ c : D, f ⁻¹' {h | (c : H)⁻¹ * h ∈ W}) := isMeagre_iUnion fun c => hall c
  rw [huniv] at hU
  exact not_isMeagre_of_isOpen isOpen_univ ⟨(1 : G), trivial⟩ hU

/-- The preimage under `T` of a saturated open neighbourhood of `1` is a neighbourhood of `1`. -/
theorem preimage_mem_nhds {μ : H → Y} (T : G →* H) (hT : DenseRange T) (hμ : Continuous μ)
    (hBP : ∀ s : Set G, MeasurableSet s → BaireMeasurableSet s)
    (hB : ∀ g g', Measurable fun x => μ (T g * T x * T g')) {V : Set H} (hV : IsOpen V)
    (hsat : Sat μ V) (h1 : (1 : H) ∈ V) : T ⁻¹' V ∈ 𝓝 (1 : G) := by
  obtain ⟨W, hWo, hW1, hWV⟩ := exists_isOpen_inv_mul_mem (hV.mem_nhds h1)
  have hSo := isOpen_saturation μ hWo
  obtain ⟨c, hc⟩ := exists_not_isMeagre_preimage_inv_mul_mem T hSo (subset_saturation μ W hW1)
  have hmeas : MeasurableSet (T ⁻¹' {h | c⁻¹ * h ∈ saturation μ W}) :=
    measurableSet_preimage T hT hμ hB (hSo.preimage (by fun_prop))
      fun h h' hh r => sat_saturation μ W _ _ hh (r.mul_left _)
  refine mem_of_superset ((hBP _ hmeas).inv_mul_mem_nhds_one hc) ?_
  rintro _ ⟨x, hx, y, hy, rfl⟩
  simpa using inv_mul_mem_of_mem_saturation (x := T x⁻¹) hWV hsat hx hy

/-- **Automatic continuity.** If all two-sided translates of `μ ∘ T` are Borel, then `μ ∘ T` is
continuous. -/
theorem continuous_comp {μ : H → Y} (T : G →* H) (hT : DenseRange T) (hμ : Continuous μ)
    (hBP : ∀ s : Set G, MeasurableSet s → BaireMeasurableSet s)
    (hB : ∀ g g', Measurable fun x => μ (T g * T x * T g')) : Continuous fun x => μ (T x) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_nhds]
  intro V₀ hV₀ hx₀
  have hV : IsOpen {h : H | μ (T x₀ * h) ∈ V₀} := hV₀.preimage (by fun_prop)
  have hsat : Sat μ {h : H | μ (T x₀ * h) ∈ V₀} := by
    intro h h' hh r
    have := r (T x₀) 1
    simp only [mul_one] at this
    show μ (T x₀ * h') ∈ V₀
    rw [← this]; exact hh
  have h1 : (1 : H) ∈ {h : H | μ (T x₀ * h) ∈ V₀} := by simpa using hx₀
  have hN := preimage_mem_nhds T hT hμ hBP hB hV hsat h1
  have hc : Tendsto (fun x : G => x₀⁻¹ * x) (𝓝 x₀) (𝓝 1) := by
    have : Continuous fun x : G => x₀⁻¹ * x := by fun_prop
    simpa using this.tendsto x₀
  filter_upwards [hc hN] with x hx
  have hx' : μ (T x₀ * T (x₀⁻¹ * x)) ∈ V₀ := hx
  rw [← map_mul] at hx'
  simpa using hx'

end AutomaticContinuity
