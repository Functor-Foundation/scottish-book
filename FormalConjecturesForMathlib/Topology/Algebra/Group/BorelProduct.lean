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
public import FormalConjecturesForMathlib.Topology.Algebra.Group.PolynomialMap
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.SetTheory.Cardinal.Free
public import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Borel pointwise products of homomorphisms on complete metric groups, without separability

Let `G` be a complete metric group, not assumed separable, and let `V : G → Y` be a Borel map into
a metric space. To prove that `V` is continuous it suffices to prove, for every closed separable
subgroup `S` of `G`, that the restriction of `V` to `S` is continuous as soon as it is continuous
on a comeagre subset of `S` (`continuous_of_measurable_of_forall_separable_subgroup`). Indeed a
convergent sequence and its limit lie in such a subgroup `S`, which is a Polish group, the
restriction of `V` to `S` is Borel, hence has separable range
(`Measurable.isSeparable_range_of_polishSpace`), hence is continuous on a comeagre subset of `S`
(`Measurable.exists_mem_residual_continuousOn_restrict`). The subgroup `S` is separable by
`TopologicalSpace.IsSeparable.subgroupClosure` (a separable set generates a separable subgroup).

Two applications to pointwise products of homomorphisms `G → K` (`K` any metric group):

* `MonoidHom.continuous_mul_of_measurable`: a Borel product of two homomorphisms is continuous;
* `MonoidHom.continuous_prod_ofFn_of_measurable`: a Borel product of finitely many homomorphisms
  with values in a nilpotent subgroup is continuous.

The first rests on `MonoidHom.continuous_mul_of_continuousOn_residual`: the product of two
homomorphisms from a first-countable Baire topological group to any topological group is
continuous if its restriction to some comeagre set is continuous. Its conjugation step
`MonoidHom.continuous_conj_of_continuousOn_residual` combines
`MonoidHom.continuousOn_conj_of_continuousOn` (continuity of `x ↦ U₁ x * U₁ y * (U₁ x)⁻¹` on a
comeagre set) with `continuous_of_continuousOn_residual_of_forall_eq_mul_left` (a map continuous on
a comeagre set and equivariant under left translations up to continuous maps is continuous).
-/

public section

open Filter Topology Set TopologicalSpace

namespace MonoidHom

section Two

variable {P K : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [BaireSpace P]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] in
/-- A sequence and its limit can be translated on the left into a comeagre set. -/
private theorem exists_left {C : Set P} (hC : C ∈ residual P) (u : ℕ → P) (p : P) :
    ∃ g, g * p ∈ C ∧ ∀ k, g * u k ∈ C := by
  have h : ∀ a : P, {g | g * a ∈ C} ∈ residual P := fun a => by
    have := (Homeomorph.mulRight a).residual_map_eq
    have h2 : C ∈ (residual P).map (Homeomorph.mulRight a) := by rw [this]; exact hC
    exact h2
  have hall : {g | g * p ∈ C} ∩ ⋂ k, {g | g * u k ∈ C} ∈ residual P :=
    inter_mem (h p) (countable_iInter_mem.mpr fun k => h (u k))
  obtain ⟨g, hg1, hg2⟩ := (dense_of_mem_residual hall).nonempty
  exact ⟨g, hg1, fun k => Set.mem_iInter.mp hg2 k⟩

omit [Group K] [TopologicalSpace K] [IsTopologicalGroup K] in
/-- A sequence and its limit can be translated on the right into a comeagre set. -/
private theorem exists_right {C : Set P} (hC : C ∈ residual P) (u : ℕ → P) (p : P) :
    ∃ g, p * g ∈ C ∧ ∀ k, u k * g ∈ C := by
  have h : ∀ a : P, {g | a * g ∈ C} ∈ residual P := fun a => by
    have := (Homeomorph.mulLeft a).residual_map_eq
    have h2 : C ∈ (residual P).map (Homeomorph.mulLeft a) := by rw [this]; exact hC
    exact h2
  have hall : {g | p * g ∈ C} ∩ ⋂ k, {g | u k * g ∈ C} ∈ residual P :=
    inter_mem (h p) (countable_iInter_mem.mpr fun k => h (u k))
  obtain ⟨g, hg1, hg2⟩ := (dense_of_mem_residual hall).nonempty
  exact ⟨g, hg1, fun k => Set.mem_iInter.mp hg2 k⟩

omit [Group P] [IsTopologicalGroup P] [BaireSpace P] [Group K] [IsTopologicalGroup K] in
/-- Convergence along a sequence inside a set of continuity. -/
private theorem tendsto_on {f : P → K} {C : Set P} (hf : ContinuousOn f C) {v : ℕ → P} {q : P}
    (hv : Tendsto v atTop (𝓝 q)) (hq : q ∈ C) (hvC : ∀ k, v k ∈ C) :
    Tendsto (fun k => f (v k)) atTop (𝓝 (f q)) :=
  (hf q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hvC⟩)

omit [BaireSpace P] in
/-- If the pointwise product `U₁ * U₂` of two homomorphisms is continuous on `C`, then
`x ↦ U₁ x * U₁ y * (U₁ x)⁻¹` is continuous on `C ∩ {x | x * y ∈ C}`. -/
theorem continuousOn_conj_of_continuousOn (U₁ U₂ : P →* K) {C : Set P}
    (hU : ContinuousOn (fun x => U₁ x * U₂ x) C) (y : P) :
    ContinuousOn (fun x => U₁ x * U₁ y * (U₁ x)⁻¹) (C ∩ {x | x * y ∈ C}) := by
  have h1 : ContinuousOn (fun x => U₁ (x * y) * U₂ (x * y)) (C ∩ {x | x * y ∈ C}) :=
    hU.comp (f := fun x : P => x * y) (by fun_prop) fun x hx => hx.2
  refine ((h1.mul (continuousOn_const (c := (U₂ y)⁻¹))).mul (hU.mono inter_subset_left).inv).congr
    fun x _ => ?_
  simp only [Pi.mul_apply, Pi.inv_apply, map_mul]
  group

variable [FirstCountableTopology P]

/-- A map `F` from a first-countable Baire topological group is continuous if it is continuous on
a comeagre set and every `F x` is obtained from `F (g * x)` by a continuous map `ψ g`. -/
theorem _root_.continuous_of_continuousOn_residual_of_forall_eq_mul_left {X : Type*}
    [TopologicalSpace X] {F : P → X} {C : Set P} (hC : C ∈ residual P) (hF : ContinuousOn F C)
    (ψ : P → X → X) (hψ : ∀ g, Continuous (ψ g)) (hequi : ∀ g x, F x = ψ g (F (g * x))) :
    Continuous F := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  obtain ⟨g, hgp, hgu⟩ := exists_left hC u p
  have hlim : Tendsto (fun k => F (g * u k)) atTop (𝓝 (F (g * p))) :=
    tendsto_on hF (hu.const_mul g) hgp hgu
  rw [hequi g p]
  exact (((hψ g).tendsto _).comp hlim).congr fun k => (hequi g (u k)).symm

/-- If the pointwise product `U₁ * U₂` of two homomorphisms is continuous on a comeagre set, then
`x ↦ U₁ x * U₁ y * (U₁ x)⁻¹` is continuous for every `y`. -/
theorem continuous_conj_of_continuousOn_residual (U₁ U₂ : P →* K) {C : Set P}
    (hC : C ∈ residual P) (hU : ContinuousOn (fun x => U₁ x * U₂ x) C) (y : P) :
    Continuous fun x => U₁ x * U₁ y * (U₁ x)⁻¹ := by
  refine continuous_of_continuousOn_residual_of_forall_eq_mul_left
    (inter_mem hC (preimage_mul_right_mem_residual hC y))
    (continuousOn_conj_of_continuousOn U₁ U₂ hU y)
    (fun g z => (U₁ g)⁻¹ * z * U₁ g) (fun g => by fun_prop) fun g x => ?_
  simp only [map_mul]
  group

/-- The pointwise product of two homomorphisms from a first-countable Baire topological group to
any topological group is continuous if its restriction to some comeagre set is continuous. -/
theorem continuous_mul_of_continuousOn_residual (U₁ U₂ : P →* K) {C : Set P}
    (hC : C ∈ residual P) (hU : ContinuousOn (fun x => U₁ x * U₂ x) C) :
    Continuous fun x => U₁ x * U₂ x := by
  have hV : ∀ g x, U₁ x * U₂ x =
      (U₁ x * U₁ g * (U₁ x)⁻¹)⁻¹ * (U₁ (x * g) * U₂ (x * g)) * (U₂ g)⁻¹ := by
    intro g x
    simp only [map_mul]
    group
  rw [continuous_iff_seqContinuous]
  intro u p hu
  obtain ⟨g, hgp, hgu⟩ := exists_right hC u p
  have h1 : Tendsto (fun k => U₁ (u k * g) * U₂ (u k * g)) atTop
      (𝓝 (U₁ (p * g) * U₂ (p * g))) :=
    tendsto_on hU ((continuous_id.mul continuous_const).tendsto p |>.comp hu) hgp hgu
  have h2 : Tendsto (fun k => (U₁ (u k) * U₁ g * (U₁ (u k))⁻¹)⁻¹) atTop
      (𝓝 (U₁ p * U₁ g * (U₁ p)⁻¹)⁻¹) :=
    (((continuous_conj_of_continuousOn_residual U₁ U₂ hC hU g).tendsto p).comp hu).inv
  have h3 := (h2.mul h1).mul (tendsto_const_nhds (x := (U₂ g)⁻¹))
  rw [← hV g p] at h3
  refine h3.congr fun k => ?_
  exact (hV g (u k)).symm

end Two

end MonoidHom

/- ### Separable subgroups and restrictions of Borel maps -/

section Auxiliary

/-- The subgroup generated by a separable subset of a topological group is separable. -/
theorem TopologicalSpace.IsSeparable.subgroupClosure {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {s : Set G} (hs : IsSeparable s) :
    IsSeparable (Subgroup.closure s : Set G) := by
  obtain ⟨D, hDc, hsD⟩ := hs
  have : Countable D := hDc.to_subtype
  have hcl : (Subgroup.closure D : Set G).Countable := by
    rw [FreeGroup.closure_eq_range, MonoidHom.coe_range]
    exact countable_range _
  refine ⟨_, hcl, ?_⟩
  rw [← Subgroup.topologicalClosure_coe, SetLike.coe_subset_coe, Subgroup.closure_le]
  exact hsD.trans (closure_mono Subgroup.subset_closure)

/-- The restriction of a Borel map on a complete metric space to a closed separable subset is
continuous on a comeagre subset of it. -/
theorem Measurable.exists_mem_residual_continuousOn_restrict {X Y : Type*} [MetricSpace X]
    [CompleteSpace X] [MeasurableSpace X] [BorelSpace X] [MetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {V : X → Y} (hV : Measurable V) {T : Set X} (hTc : IsClosed T)
    (hTs : IsSeparable T) : ∃ C ∈ residual T, ContinuousOn (fun x : T => V x) C := by
  have : CompleteSpace T := hTc.completeSpace_coe
  have : SeparableSpace T := hTs.separableSpace
  exact (hV.comp measurable_subtype_coe).exists_mem_residual_continuousOn_of_polishSpace

end Auxiliary

/- ### Reduction to closed separable subgroups -/

section Reduction

variable {G Y : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  [MeasurableSpace G] [BorelSpace G] [MetricSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]

/-- **Reduction to Polish subgroups.** A Borel map `V` from a complete metric group `G` (not
assumed separable) to a metric space is continuous, provided that for every closed separable
subgroup `S` of `G` the restriction of `V` to `S` is continuous as soon as it is continuous on a
comeagre subset of `S`. -/
theorem continuous_of_measurable_of_forall_separable_subgroup {V : G → Y} (hV : Measurable V)
    (H : ∀ S : Subgroup G, IsClosed (S : Set G) → IsSeparable (S : Set G) →
      ∀ C ∈ residual S, ContinuousOn (fun x : S => V x) C → Continuous fun x : S => V x) :
    Continuous V := by
  rw [continuous_iff_seqContinuous]
  intro u p hu
  -- the closed subgroup generated by the sequence and its limit
  let s : Set G := insert p (range u)
  let S : Subgroup G := (Subgroup.closure s).topologicalClosure
  have hSc : IsClosed (S : Set G) := Subgroup.isClosed_topologicalClosure _
  have hSs : IsSeparable (S : Set G) :=
    ((countable_range u).insert p).isSeparable.subgroupClosure.closure
  -- the restriction of `V` to `S` is Borel on a Polish space, so continuous on a comeagre set
  obtain ⟨C, hC, hCc⟩ := hV.exists_mem_residual_continuousOn_restrict hSc hSs
  have hcont := H S hSc hSs C hC hCc
  have hmem : ∀ x ∈ s, x ∈ S := fun x hx =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure hx)
  let u' : ℕ → S := fun k => ⟨u k, hmem _ (mem_insert_of_mem _ (mem_range_self k))⟩
  let p' : S := ⟨p, hmem _ (mem_insert _ _)⟩
  have hu' : Tendsto u' atTop (𝓝 p') := tendsto_subtype_rng.2 hu
  exact (hcont.tendsto p').comp hu'

variable {K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K] [MeasurableSpace K]
  [OpensMeasurableSpace K]

/-- A Borel pointwise product of two homomorphisms from a complete metric group to a metric group
is continuous. Neither group is assumed separable, and the homomorphisms themselves are not
assumed measurable. -/
theorem MonoidHom.continuous_mul_of_measurable (U₁ U₂ : G →* K)
    (hU : Measurable fun x => U₁ x * U₂ x) : Continuous fun x => U₁ x * U₂ x :=
  continuous_of_measurable_of_forall_separable_subgroup hU fun S hSc _ C hC hCc => by
    have : CompleteSpace S := hSc.completeSpace_coe
    exact MonoidHom.continuous_mul_of_continuousOn_residual (U₁.comp S.subtype)
      (U₂.comp S.subtype) hC hCc

/-- A Borel pointwise product of finitely many homomorphisms from a complete metric group to a
metric group, with values in a nilpotent subgroup `Γ`, is continuous. Neither group is assumed
separable, and the homomorphisms themselves are not assumed measurable. -/
theorem MonoidHom.continuous_prod_ofFn_of_measurable (Γ : Subgroup K) [Group.IsNilpotent Γ]
    {n : ℕ} (U : Fin n → G →* K) (hΓ : ∀ i x, U i x ∈ Γ)
    (hU : Measurable fun x => (List.ofFn fun i => U i x).prod) :
    Continuous fun x => (List.ofFn fun i => U i x).prod :=
  continuous_of_measurable_of_forall_separable_subgroup hU fun S hSc _ C hC hCc => by
    have : CompleteSpace S := hSc.completeSpace_coe
    exact MonoidHom.continuous_prod_ofFn_of_continuousOn_residual Γ
      (fun i => (U i).comp S.subtype) (fun i x => hΓ i x) hC hCc

end Reduction
