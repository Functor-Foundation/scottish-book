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

public import FormalConjecturesForMathlib.GroupTheory.InvariantMean
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Invariant finitely additive extensions of outer measures

Let a group `G` with a left-invariant mean act on `X` by permutations preserving an outer measure
`μ`. Then there is a `G`-invariant, finitely additive `ν : Set X → ℝ≥0∞`, defined on all subsets,
which agrees with `μ` on the Carathéodory-measurable sets. No σ-finiteness is assumed.

The proof (Banach's method): the Hahn–Banach theorem extends the integral against `μ` from
integrable functions to the bounded functions supported in a set of finite measure, dominated by
the upper integral; averaging the translates with the invariant mean makes the extension
`G`-invariant; sets not contained in a measurable set of finite measure get the value `∞`.

## Main definitions

* `MeasureTheory.boundedFiniteSupport ν`: the real functions which are bounded and vanish outside
  a measurable set of finite `ν`-measure.
* `MeasureTheory.upperIntegral ν f`: the infimum of the integrals of the integrable majorants
  of `f`.
* `MeasureTheory.compPerm ρ hρ g`: the translate `f ↦ f ∘ ρ g` of `boundedFiniteSupport ν` by a
  measure-preserving permutation, as a linear map.
* `MeasureTheory.indicatorExtension M`: the set function `A ↦ M (A.indicator 1)` on sets of finite
  outer measure (`∞` elsewhere) induced by an additive functional `M` on `boundedFiniteSupport ν`.

## Main results

* `MeasureTheory.OuterMeasure.isCaratheodory_preimage_of_forall_image_eq`: a permutation
  preserving an outer measure preserves its Carathéodory-measurable sets.
* `MeasureTheory.OuterMeasure.measurePreserving_toMeasure`: a measurable equivalence preserving
  an outer measure preserves the induced measure.
* `MeasureTheory.OuterMeasure.measurePreserving_toMeasure_of_forall_image_eq`: the same for a
  permutation preserving an outer measure, on its Carathéodory-measurable sets.
* `MeasureTheory.indicator_one_mem_boundedFiniteSupport_of_lt_top`: indicators of sets of finite
  outer measure lie in `boundedFiniteSupport ν`.
* `MeasureTheory.exists_linearMap_boundedFiniteSupport`: the integral extends from the
  integrable functions to a linear functional on `boundedFiniteSupport ν` which is dominated by
  the integral of every integrable majorant.
* `MeasureTheory.exists_invariant_addMonoidHom_boundedFiniteSupport`: if a group with a
  left-invariant mean acts by measure-preserving permutations, the extension can be chosen
  invariant and positive.
* `MeasureTheory.indicatorExtension_empty`, `MeasureTheory.indicatorExtension_union`,
  `MeasureTheory.indicatorExtension_image`, `MeasureTheory.indicatorExtension_of_measurableSet`:
  the set function induced by a positive, invariant extension of the integral is finitely
  additive, invariant, and agrees with `ν` on measurable sets.
* `MeasureTheory.OuterMeasure.exists_invariant_additive_extension`: the main theorem.
-/

@[expose] public section

open Set Filter
open scoped ENNReal

namespace MeasureTheory

variable {X G : Type*}

namespace OuterMeasure

/-- A permutation preserving an outer measure preserves its Carathéodory-measurable sets. -/
theorem isCaratheodory_preimage_of_forall_image_eq {μ : OuterMeasure X} {σ : Equiv.Perm X}
    (hσ : ∀ s, μ (σ '' s) = μ s) {s : Set X} (hs : μ.IsCaratheodory s) :
    μ.IsCaratheodory (σ ⁻¹' s) := by
  intro t
  rw [← hσ t, ← hσ (t ∩ _), ← hσ (t \ _), Set.image_inter_preimage, Set.image_sdiff_preimage]
  exact hs _

/-- The inverse of a permutation preserving an outer measure preserves it as well. -/
theorem apply_symm_image_of_forall_image_eq {μ : OuterMeasure X} {σ : Equiv.Perm X}
    (hσ : ∀ s, μ (σ '' s) = μ s) (s : Set X) : μ (σ.symm '' s) = μ s := by
  rw [← hσ, Equiv.image_symm_image]

/-- A measurable equivalence preserving an outer measure preserves the induced measure. -/
theorem measurePreserving_toMeasure [MeasurableSpace X] {μ : OuterMeasure X}
    (h : ‹MeasurableSpace X› ≤ μ.caratheodory) (σ : X ≃ᵐ X) (hσ : ∀ s, μ (σ ⁻¹' s) = μ s) :
    MeasurePreserving σ (μ.toMeasure h) (μ.toMeasure h) :=
  ⟨σ.measurable, Measure.ext fun s hs ↦ by
    rw [Measure.map_apply σ.measurable hs, toMeasure_apply _ _ hs,
      toMeasure_apply _ _ (σ.measurable hs), hσ]⟩

/-- A permutation preserving an outer measure `μ` preserves the measure induced by `μ` on its
Carathéodory-measurable sets. -/
theorem measurePreserving_toMeasure_of_forall_image_eq [MeasurableSpace X] {μ : OuterMeasure X}
    (hm : ‹MeasurableSpace X› = μ.caratheodory) {σ : Equiv.Perm X}
    (hσ : ∀ s, μ (σ '' s) = μ s) : MeasurePreserving σ (μ.toMeasure hm.le) (μ.toMeasure hm.le) := by
  refine measurePreserving_toMeasure hm.le
    { toEquiv := σ
      measurable_toFun := fun _ hs ↦ by
        rw [hm] at hs ⊢
        exact isCaratheodory_preimage_of_forall_image_eq hσ hs
      measurable_invFun := fun _ hs ↦ by
        rw [hm] at hs ⊢
        exact isCaratheodory_preimage_of_forall_image_eq (σ := σ.symm)
          (apply_symm_image_of_forall_image_eq hσ) hs } fun s ↦ ?_
  show μ (σ ⁻¹' s) = μ s
  rw [← Equiv.image_symm_eq_preimage, apply_symm_image_of_forall_image_eq hσ]

end OuterMeasure

section BoundedFiniteSupport

variable [MeasurableSpace X] (ν : Measure X)

/-- The bounded real functions which vanish outside a measurable set of finite measure. -/
def boundedFiniteSupport : Submodule ℝ (X → ℝ) where
  carrier := {f | ∃ E, MeasurableSet E ∧ ν E < ∞ ∧ (∀ x ∉ E, f x = 0) ∧ ∃ C, ∀ x, |f x| ≤ C}
  add_mem' := by
    rintro f f' ⟨E, hE, hEν, hfE, C, hC⟩ ⟨E', hE', hEν', hfE', C', hC'⟩
    refine ⟨E ∪ E', hE.union hE',
      (measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 ⟨hEν, hEν'⟩), fun x hx ↦ ?_, C + C',
      fun x ↦ (abs_add_le _ _).trans (add_le_add (hC x) (hC' x))⟩
    simp only [mem_union, not_or] at hx
    simp [hfE x hx.1, hfE' x hx.2]
  zero_mem' := ⟨∅, MeasurableSet.empty, by simp, fun _ _ ↦ rfl, 0, fun _ ↦ by simp⟩
  smul_mem' := by
    rintro c f ⟨E, hE, hEν, hfE, C, hC⟩
    refine ⟨E, hE, hEν, fun x hx ↦ by simp [hfE x hx], |c| * C, fun x ↦ ?_⟩
    simpa [abs_mul] using mul_le_mul_of_nonneg_left (hC x) (abs_nonneg c)

variable {ν}

/-- A function in `boundedFiniteSupport ν` lies between `-C` and `C` times the indicator of a
measurable set of finite measure. -/
theorem exists_le_indicator_of_mem_boundedFiniteSupport {f : X → ℝ}
    (hf : f ∈ boundedFiniteSupport ν) : ∃ E, MeasurableSet E ∧ ν E < ∞ ∧ ∃ C, 0 ≤ C ∧
      f ≤ E.indicator (fun _ ↦ C) ∧ -E.indicator (fun _ ↦ C) ≤ f := by
  obtain ⟨E, hE, hEν, hfE, C, hC⟩ := hf
  refine ⟨E, hE, hEν, max C 0, le_max_right _ _, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    by_cases hx : x ∈ E
  · simpa [hx] using ((abs_le.mp (hC x)).2).trans (le_max_left C 0)
  · simp [hx, hfE x hx]
  · simpa [hx] using (neg_le_neg (le_max_left C 0)).trans (abs_le.mp (hC x)).1
  · simp [hx, hfE x hx]

/-- `boundedFiniteSupport ν` is invariant under measure-preserving maps. -/
theorem comp_mem_boundedFiniteSupport {f : X → ℝ} (hf : f ∈ boundedFiniteSupport ν) {σ : X → X}
    (hσ : MeasurePreserving σ ν ν) : f ∘ σ ∈ boundedFiniteSupport ν := by
  obtain ⟨E, hE, hEν, hfE, C, hC⟩ := hf
  exact ⟨σ ⁻¹' E, hσ.measurable hE, by rwa [hσ.measure_preimage hE.nullMeasurableSet],
    fun x hx ↦ hfE _ hx, C, fun x ↦ hC _⟩

/-- The indicator of a subset of a measurable set of finite measure lies in
`boundedFiniteSupport ν`. -/
theorem indicator_one_mem_boundedFiniteSupport {A E : Set X} (hE : MeasurableSet E)
    (hEν : ν E < ∞) (hAE : A ⊆ E) : A.indicator 1 ∈ boundedFiniteSupport ν := by
  refine ⟨E, hE, hEν, fun x hx ↦ by simp [show x ∉ A from fun h ↦ hx (hAE h)], 1, fun x ↦ ?_⟩
  by_cases hx : x ∈ A <;> simp [hx]

/-- The indicator of a set of finite outer measure lies in `boundedFiniteSupport ν`. -/
theorem indicator_one_mem_boundedFiniteSupport_of_lt_top {A : Set X} (hA : ν A < ∞) :
    A.indicator 1 ∈ boundedFiniteSupport ν :=
  indicator_one_mem_boundedFiniteSupport (measurableSet_toMeasurable ν A)
    (by rwa [measure_toMeasurable]) (subset_toMeasurable ν A)

end BoundedFiniteSupport

section UpperIntegral

variable [MeasurableSpace X] {ν : Measure X} {f f' g : X → ℝ}

variable (ν) in
/-- The upper integral of `f`: the infimum of the integrals of the integrable majorants of `f`
(junk value `0` if there are none). -/
noncomputable def upperIntegral (f : X → ℝ) : ℝ :=
  ⨅ g : {g : X → ℝ // Integrable g ν ∧ f ≤ g}, ∫ x, g.1 x ∂ν

/-- The indicator of a measurable set of finite measure times a constant is integrable. -/
theorem integrable_indicator_const {E : Set X} (hE : MeasurableSet E) (hEν : ν E < ∞) (C : ℝ) :
    Integrable (E.indicator fun _ ↦ C) ν :=
  (integrable_indicator_iff hE).2 (integrableOn_const hEν.ne)

/-- The upper integral is at most the integral of any integrable majorant. -/
theorem upperIntegral_le (hf : f ∈ boundedFiniteSupport ν) (hg : Integrable g ν) (hfg : f ≤ g) :
    upperIntegral ν f ≤ ∫ x, g x ∂ν := by
  refine ciInf_le ?_ (⟨g, hg, hfg⟩ : {g : X → ℝ // Integrable g ν ∧ f ≤ g})
  obtain ⟨E, hE, hEν, C, -, -, h2⟩ := exists_le_indicator_of_mem_boundedFiniteSupport hf
  refine ⟨∫ x, -E.indicator (fun _ ↦ C) x ∂ν, ?_⟩
  rintro _ ⟨g, rfl⟩
  exact integral_mono (integrable_indicator_const hE hEν C).neg g.2.1 (h2.trans g.2.2)

/-- A lower bound for the integrals of all integrable majorants bounds the upper integral. -/
theorem le_upperIntegral (hf : f ∈ boundedFiniteSupport ν) {r : ℝ}
    (h : ∀ g, Integrable g ν → f ≤ g → r ≤ ∫ x, g x ∂ν) : r ≤ upperIntegral ν f := by
  obtain ⟨E, hE, hEν, C, -, h1, -⟩ := exists_le_indicator_of_mem_boundedFiniteSupport hf
  have : Nonempty {g : X → ℝ // Integrable g ν ∧ f ≤ g} :=
    ⟨⟨E.indicator fun _ ↦ C, integrable_indicator_const hE hEν C, h1⟩⟩
  exact le_ciInf fun g ↦ h g.1 g.2.1 g.2.2

/-- The upper integral is subadditive on `boundedFiniteSupport ν`. -/
theorem upperIntegral_add_le (hf : f ∈ boundedFiniteSupport ν)
    (hf' : f' ∈ boundedFiniteSupport ν) :
    upperIntegral ν (f + f') ≤ upperIntegral ν f + upperIntegral ν f' := by
  have h1 : ∀ g', Integrable g' ν → f' ≤ g' →
      upperIntegral ν (f + f') - ∫ x, g' x ∂ν ≤ upperIntegral ν f := by
    intro g' hg' hfg'
    refine le_upperIntegral hf fun g hg hfg ↦ ?_
    have := upperIntegral_le (add_mem hf hf') (hg.add hg') (add_le_add hfg hfg')
    rw [integral_add' hg hg'] at this
    linarith
  have h2 : upperIntegral ν (f + f') - upperIntegral ν f ≤ upperIntegral ν f' :=
    le_upperIntegral hf' fun g' hg' hfg' ↦ by linarith [h1 g' hg' hfg']
  linarith

/-- The upper integral is positively subhomogeneous on `boundedFiniteSupport ν`. -/
theorem upperIntegral_smul_le (hf : f ∈ boundedFiniteSupport ν) {c : ℝ} (hc : 0 < c) :
    upperIntegral ν (c • f) ≤ c * upperIntegral ν f := by
  have : upperIntegral ν (c • f) / c ≤ upperIntegral ν f := le_upperIntegral hf fun g hg hfg ↦ by
    rw [div_le_iff₀ hc]
    have := upperIntegral_le (Submodule.smul_mem _ c hf) (hg.smul c)
      (fun x ↦ by simpa using mul_le_mul_of_nonneg_left (hfg x) hc.le)
    have e2 : ∫ x, (c • g) x ∂ν = c * ∫ x, g x ∂ν := by
      simp only [Pi.smul_apply, smul_eq_mul]
      exact integral_const_mul c g
    rw [e2] at this
    linarith [mul_comm c (∫ x, g x ∂ν)]
  rwa [div_le_iff₀ hc, mul_comm] at this

/-- The upper integral is positively homogeneous on `boundedFiniteSupport ν`. -/
theorem upperIntegral_smul (hf : f ∈ boundedFiniteSupport ν) {c : ℝ} (hc : 0 < c) :
    upperIntegral ν (c • f) = c * upperIntegral ν f := by
  refine le_antisymm (upperIntegral_smul_le hf hc) ?_
  have := upperIntegral_smul_le (Submodule.smul_mem _ c hf) (inv_pos.2 hc)
  rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul] at this
  have h2 := mul_le_mul_of_nonneg_left this hc.le
  rwa [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul] at h2

end UpperIntegral

section Extension

variable [MeasurableSpace X] {ν : Measure X}

/-- **Hahn–Banach extension of the integral.** The integral extends from the integrable functions
to a linear functional on `boundedFiniteSupport ν` which is bounded by the integral of every
integrable majorant. -/
theorem exists_linearMap_boundedFiniteSupport (ν : Measure X) :
    ∃ L : boundedFiniteSupport ν →ₗ[ℝ] ℝ,
      (∀ f : boundedFiniteSupport ν, Integrable f.1 ν → L f = ∫ x, f.1 x ∂ν) ∧
      ∀ (f : boundedFiniteSupport ν) g, Integrable g ν → f.1 ≤ g → L f ≤ ∫ x, g x ∂ν := by
  let W : Submodule ℝ (boundedFiniteSupport ν) :=
    { carrier := {f | Integrable f.1 ν}
      add_mem' := fun hf hg ↦ hf.add hg
      zero_mem' := show Integrable (0 : X → ℝ) ν from integrable_zero _ _ _
      smul_mem' := fun c _ hf ↦ hf.smul c }
  let ℓ : W →ₗ[ℝ] ℝ :=
    { toFun := fun f ↦ ∫ x, f.1.1 x ∂ν
      map_add' := fun f g ↦ integral_add' f.2 g.2
      map_smul' := fun c f ↦ by
        simp only [RingHom.id_apply]
        exact integral_smul c _ }
  obtain ⟨L, hLW, hLN⟩ := exists_extension_of_le_sublinear ⟨W, ℓ⟩ (fun f ↦ upperIntegral ν f.1)
    (fun c hc f ↦ upperIntegral_smul f.2 hc) (fun f f' ↦ upperIntegral_add_le f.2 f'.2) (by
      rintro ⟨f, hf⟩
      exact le_upperIntegral f.2 fun g hg hfg ↦ integral_mono hf hg hfg)
  exact ⟨L, fun f hf ↦ hLW ⟨f, hf⟩, fun f g hg hfg ↦ (hLN f).trans (upperIntegral_le f.2 hg hfg)⟩

/-- A linear functional on `boundedFiniteSupport ν` bounded by the integral of every integrable
majorant is bounded by `C * ν E` on functions bounded by `C` and vanishing outside `E`. -/
theorem abs_apply_le_of_forall_le_integral {L : boundedFiniteSupport ν →ₗ[ℝ] ℝ}
    (hL : ∀ (f : boundedFiniteSupport ν) g, Integrable g ν → f.1 ≤ g → L f ≤ ∫ x, g x ∂ν)
    (f : boundedFiniteSupport ν) {E : Set X} {C : ℝ} (hE : MeasurableSet E) (hEν : ν E < ∞)
    (hfE : ∀ x ∉ E, f.1 x = 0) (hC : ∀ x, |f.1 x| ≤ C) : |L f| ≤ C * ν.real E := by
  have L_ind : ∀ u : boundedFiniteSupport ν, (∀ x ∉ E, u.1 x = 0) → (∀ x, u.1 x ≤ C) →
      L u ≤ C * ν.real E := by
    intro u hu hu'
    refine (hL u _ (integrable_indicator_const hE hEν C) fun x ↦ ?_).trans_eq ?_
    · by_cases hx : x ∈ E
      · simpa [hx] using hu' x
      · simp [hx, hu x hx]
    · rw [integral_indicator_const C hE, smul_eq_mul, mul_comm]
  rw [abs_le]
  constructor
  · have := L_ind (-f) (fun x hx ↦ by simp [hfE x hx])
      (fun x ↦ show -f.1 x ≤ C from neg_le.mpr (neg_le_of_abs_le (hC x)))
    rw [_root_.map_neg] at this
    linarith
  · exact L_ind f hfE fun x ↦ (le_abs_self _).trans (hC x)

variable [Group G]

/-- The translate `f ∘ ρ g` of a function of `boundedFiniteSupport ν` by a measure-preserving
permutation `ρ g`, as a linear map. -/
def compPerm (ρ : G →* Equiv.Perm X) (hρ : ∀ g, MeasurePreserving (ρ g) ν ν) (g : G) :
    boundedFiniteSupport ν →ₗ[ℝ] boundedFiniteSupport ν where
  toFun f := ⟨f.1 ∘ ρ g, comp_mem_boundedFiniteSupport f.2 (hρ g)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {ρ : G →* Equiv.Perm X} {hρ : ∀ g, MeasurePreserving (ρ g) ν ν}

@[simp]
theorem coe_compPerm (g : G) (f : boundedFiniteSupport ν) :
    (compPerm ρ hρ g f : X → ℝ) = f.1 ∘ ρ g :=
  rfl

theorem compPerm_compPerm (g h : G) (f : boundedFiniteSupport ν) :
    compPerm ρ hρ g (compPerm ρ hρ h f) = compPerm ρ hρ (h * g) f := by
  ext x
  simp [map_mul]

/-- If `L` is bounded by the integral of every integrable majorant, the orbit
`g ↦ L (f ∘ ρ g)` is bounded. -/
theorem isBoundedFun_apply_compPerm {L : boundedFiniteSupport ν →ₗ[ℝ] ℝ}
    (hL : ∀ (f : boundedFiniteSupport ν) g, Integrable g ν → f.1 ≤ g → L f ≤ ∫ x, g x ∂ν)
    (f : boundedFiniteSupport ν) : IsBoundedFun fun g ↦ L (compPerm ρ hρ g f) := by
  obtain ⟨f, E, hE, hEν, hfE, C, hC⟩ := f
  refine ⟨C * ν.real E, fun g ↦ ?_⟩
  have := abs_apply_le_of_forall_le_integral hL (compPerm ρ hρ g ⟨f, E, hE, hEν, hfE, C, hC⟩)
    ((hρ g).measurable hE) (by rwa [(hρ g).measure_preimage hE.nullMeasurableSet])
    (fun x hx ↦ hfE _ hx) (fun x ↦ hC _)
  rwa [measureReal_def, (hρ g).measure_preimage hE.nullMeasurableSet, ← measureReal_def] at this

/-- A functional agreeing with the integral on integrable functions is invariant on integrable
functions under measure-preserving permutations. -/
theorem apply_compPerm_of_integrable {L : boundedFiniteSupport ν →ₗ[ℝ] ℝ}
    (hL : ∀ f : boundedFiniteSupport ν, Integrable f.1 ν → L f = ∫ x, f.1 x ∂ν)
    {f : boundedFiniteSupport ν} (hf : Integrable f.1 ν) (g : G) :
    L (compPerm ρ hρ g f) = ∫ x, f.1 x ∂ν := by
  let e : X ≃ᵐ X :=
    { toEquiv := ρ g
      measurable_toFun := (hρ g).measurable
      measurable_invFun := by simpa [Equiv.Perm.inv_def] using (hρ g⁻¹).measurable }
  rw [hL _ (((hρ g).integrable_comp_emb e.measurableEmbedding).2 hf)]
  exact (hρ g).integral_comp e.measurableEmbedding f.1

/-- **Invariant extension of the integral.** If a group with a left-invariant mean acts by
measure-preserving permutations, the integral extends from the integrable functions to an
additive, positive, invariant functional on `boundedFiniteSupport ν`. -/
theorem exists_invariant_addMonoidHom_boundedFiniteSupport (hG : Nonempty (LeftInvariantMean G))
    (ρ : G →* Equiv.Perm X) (hρ : ∀ g, MeasurePreserving (ρ g) ν ν) :
    ∃ M : boundedFiniteSupport ν →+ ℝ,
      (∀ f : boundedFiniteSupport ν, Integrable f.1 ν → M f = ∫ x, f.1 x ∂ν) ∧
      (∀ f : boundedFiniteSupport ν, 0 ≤ f.1 → 0 ≤ M f) ∧
      ∀ g (f f' : boundedFiniteSupport ν), f'.1 = f.1 ∘ ρ g → M f' = M f := by
  obtain ⟨m⟩ := hG
  obtain ⟨L, L_int, L_le⟩ := exists_linearMap_boundedFiniteSupport ν
  let Φ : boundedFiniteSupport ν →ₗ[ℝ] (G → ℝ) := LinearMap.pi fun g ↦ L ∘ₗ compPerm ρ hρ g
  have hΦ : ∀ f, IsBoundedFun (Φ.toAddMonoidHom f) := isBoundedFun_apply_compPerm L_le
  refine ⟨m.averageHom Φ.toAddMonoidHom hΦ, fun f hf ↦ ?_, fun f hf ↦ ?_, fun h f f' hf' ↦ ?_⟩
  · have : Φ f = fun _ ↦ ∫ x, f.1 x ∂ν := funext (apply_compPerm_of_integrable L_int hf)
    simpa [this] using m.map_const _
  · rw [LeftInvariantMean.averageHom_apply, ← m.map_const 0]
    refine m.mono' _ _ (IsBoundedFun.const 0) (hΦ f) fun g ↦ ?_
    have := L_le (-compPerm ρ hρ g f) 0 (integrable_zero _ _ _) (fun x ↦ by simpa using hf _)
    simp only [_root_.map_neg, Pi.zero_apply, integral_zero] at this
    change 0 ≤ L (compPerm ρ hρ g f)
    linarith
  · have hf'' : f' = compPerm ρ hρ h f := Subtype.ext hf'
    change m.toFun (fun g ↦ L (compPerm ρ hρ g f')) = m.toFun (fun g ↦ L (compPerm ρ hρ g f))
    simp only [hf'', compPerm_compPerm]
    exact m.map_mul_left' h _ (hΦ f)

end Extension

/-! ### The set function induced by a functional on `boundedFiniteSupport ν` -/

section IndicatorExtension

variable [MeasurableSpace X] {ν : Measure X} (M : boundedFiniteSupport ν →+ ℝ)

open Classical in
/-- The set function induced by an additive functional `M` on `boundedFiniteSupport ν`: the value
of `M` on the indicator of `A` if `ν A < ∞`, and `∞` otherwise. -/
noncomputable def indicatorExtension (A : Set X) : ℝ≥0∞ :=
  if h : ν A < ∞ then
    ENNReal.ofReal (M ⟨A.indicator 1, indicator_one_mem_boundedFiniteSupport_of_lt_top h⟩)
  else ∞

/-- The set function induced by `M` vanishes on the empty set. -/
theorem indicatorExtension_empty : indicatorExtension M ∅ = 0 := by
  have : (⟨(∅ : Set X).indicator 1, indicator_one_mem_boundedFiniteSupport_of_lt_top
      (by simp)⟩ : boundedFiniteSupport ν) = 0 := by
    ext x; simp
  simp only [indicatorExtension, measure_empty, ENNReal.zero_lt_top, dif_pos, this, map_zero,
    ENNReal.ofReal_zero]

variable {M}

/-- The set function induced by a positive `M` is finitely additive. -/
theorem indicatorExtension_union (hM : ∀ f : boundedFiniteSupport ν, 0 ≤ f.1 → 0 ≤ M f)
    {A B : Set X} (hAB : Disjoint A B) :
    indicatorExtension M (A ∪ B) = indicatorExtension M A + indicatorExtension M B := by
  have hM' : ∀ C (h : ν C < ∞),
      0 ≤ M ⟨C.indicator 1, indicator_one_mem_boundedFiniteSupport_of_lt_top h⟩ :=
    fun C _ ↦ hM _ fun x ↦ by by_cases hx : x ∈ C <;> simp [hx]
  unfold indicatorExtension
  by_cases hU : ν (A ∪ B) < ∞
  · have hA := (measure_mono subset_union_left).trans_lt hU
    have hB := (measure_mono subset_union_right).trans_lt hU
    rw [dif_pos hU, dif_pos hA, dif_pos hB, ← ENNReal.ofReal_add (hM' A hA) (hM' B hB), ← map_add]
    congr 2
    ext x
    simp [Set.indicator_union_of_disjoint hAB]
  · rw [dif_neg hU]
    have : ¬ν A < ∞ ∨ ¬ν B < ∞ := by
      by_contra! h
      exact hU ((measure_union_le _ _).trans_lt (ENNReal.add_lt_top.2 h))
    rcases this with h | h
    · rw [dif_neg h, top_add]
    · rw [dif_neg h, add_top]

/-- The set function induced by an `M` invariant under a measure-preserving permutation `σ` is
`σ`-invariant. -/
theorem indicatorExtension_image {σ : Equiv.Perm X} (hσ : MeasurePreserving σ ν ν)
    (hσ' : MeasurePreserving σ.symm ν ν)
    (hM : ∀ f f' : boundedFiniteSupport ν, f'.1 = f.1 ∘ σ → M f' = M f) (A : Set X) :
    indicatorExtension M (σ '' A) = indicatorExtension M A := by
  let e : X ≃ᵐ X := ⟨σ.symm, hσ'.measurable, hσ.measurable⟩
  have hνA : ν (σ '' A) = ν A := by
    rw [Equiv.image_eq_preimage_symm]
    exact hσ'.measure_preimage_equiv (f := e) A
  unfold indicatorExtension
  by_cases h : ν A < ∞
  · rw [dif_pos (hνA ▸ h), dif_pos h]
    refine congrArg ENNReal.ofReal (hM _ _ ?_).symm
    ext x
    by_cases hx : x ∈ A <;> simp [hx]
  · rw [dif_neg (hνA ▸ h), dif_neg h]

/-- The set function induced by an `M` agreeing with the integral on integrable functions agrees
with `ν` on measurable sets. -/
theorem indicatorExtension_of_measurableSet
    (hM : ∀ f : boundedFiniteSupport ν, Integrable f.1 ν → M f = ∫ x, f.1 x ∂ν)
    {A : Set X} (hA : MeasurableSet A) : indicatorExtension M A = ν A := by
  unfold indicatorExtension
  by_cases hfin : ν A < ∞
  · rw [dif_pos hfin, hM _ ((integrable_indicator_iff hA).2 (integrableOn_const hfin.ne))]
    show ENNReal.ofReal (∫ x, A.indicator (fun _ ↦ (1 : ℝ)) x ∂ν) = ν A
    rw [integral_indicator_const _ hA, measureReal_def, smul_eq_mul, mul_one,
      ENNReal.ofReal_toReal hfin.ne]
  · rw [dif_neg hfin, eq_comm, ← top_le_iff, ← not_lt]
    exact hfin

end IndicatorExtension

namespace OuterMeasure

variable [Group G]

/-- **Invariant finitely additive extension of an outer measure.** -/
theorem exists_invariant_additive_extension (hG : Nonempty (LeftInvariantMean G))
    (ρ : G →* Equiv.Perm X) (μ : OuterMeasure X) (hρ : ∀ g s, μ (ρ g '' s) = μ s) :
    ∃ ν : Set X → ℝ≥0∞, ν ∅ = 0 ∧ (∀ A B, Disjoint A B → ν (A ∪ B) = ν A + ν B) ∧
      (∀ g A, ν (ρ g '' A) = ν A) ∧ ∀ A, MeasurableSet[μ.caratheodory] A → ν A = μ A := by
  let _ : MeasurableSpace X := μ.caratheodory
  have he : ∀ g, MeasurePreserving (ρ g) (μ.toMeasure le_rfl) (μ.toMeasure le_rfl) := fun g ↦
    measurePreserving_toMeasure_of_forall_image_eq rfl (hρ g)
  obtain ⟨M, M_int, M_nonneg, M_inv⟩ := exists_invariant_addMonoidHom_boundedFiniteSupport hG ρ he
  refine ⟨indicatorExtension M, indicatorExtension_empty M,
    fun A B ↦ indicatorExtension_union M_nonneg,
    fun g ↦ indicatorExtension_image (he g) ?_ (M_inv g),
    fun A hA ↦ (indicatorExtension_of_measurableSet M_int hA).trans (toMeasure_apply _ _ hA)⟩
  simpa [map_inv, Equiv.Perm.inv_def] using he g⁻¹

end OuterMeasure

end MeasureTheory
