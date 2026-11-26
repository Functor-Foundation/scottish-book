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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Compare
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# From the cube to `ℝⁿ`

The logistic map `s ↦ 1 / (1 + exp (-s))` in every coordinate is a smooth bijection of `ℝⁿ` onto the
open unit cube with smooth inverse (the logit), so it preserves null sets in both directions.
Transporting a finite measure without atoms and of full support to the cube and comparing it with
a multiple of Lebesgue measure there (`exists_homeomorph_absolutelyContinuous_cube`) gives a
homeomorphism `H` of `ℝⁿ` with `μ.map H` and Lebesgue measure mutually absolutely continuous.

The two measures compared on the cube are `μ.map toCube` (`posOnCube_map_toCube`,
`map_toCube_eq_zero_of_disjoint`, `map_toCube_Icc`) and `c • volume.restrict (Icc 0 1)`
(`posOnCube_smul_volume_Icc`, `smul_volume_Icc_eq_zero_of_disjoint`), and the homeomorphism of the
cube is carried back to `ℝⁿ` by `conjCube` (`map_conjCube_apply`).

The conclusion is weaker than that of the theorem of Oxtoby and Ulam (Ann. of Math. (2) 42 (1941)
874–920), which gives `μ.map H = λ` on the cube for measures that are also null on the boundary:
here the two measures only have the same null sets. See also C. Goffman and G. Pedrick, Proc. AMS 52
(1975) 196–198, and J. C. Oxtoby and V. S. Prasad, Pacific J. Math. 77 (1978) 483–497. The argument
here (null hyperplanes in a generic direction, approximate cuts with summable relative errors,
alternating corrections of the two sides, uniform limit) was written without consulting these
proofs; we do not claim that it is new.
-/

@[expose] public section

open MeasureTheory Measure Set Function Real
open scoped ENNReal

namespace OxtobyUlam

/-- The logistic function. -/
noncomputable def logistic (s : ℝ) : ℝ := 1 / (1 + exp (-s))

/-- The logit function. -/
noncomputable def logit (u : ℝ) : ℝ := log (u / (1 - u))

theorem logistic_pos (s : ℝ) : 0 < logistic s := by unfold logistic; positivity

theorem logistic_lt_one (s : ℝ) : logistic s < 1 := by
  unfold logistic
  rw [div_lt_one (by positivity)]
  linarith [exp_pos (-s)]

theorem logit_logistic (s : ℝ) : logit (logistic s) = s := by
  unfold logit logistic
  have h1 : (0 : ℝ) < 1 + exp (-s) := by positivity
  have : 1 / (1 + exp (-s)) / (1 - 1 / (1 + exp (-s))) = exp s := by
    field_simp
    rw [add_sub_cancel_left, mul_comm, ← exp_add]; simp
  rw [this, log_exp]

theorem logistic_logit {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : logistic (logit u) = u := by
  unfold logit logistic
  have h1' : 0 < 1 - u := by linarith
  rw [← log_inv, exp_log (by positivity)]
  field_simp
  ring

theorem differentiable_logistic : Differentiable ℝ logistic := by
  unfold logistic
  exact (differentiable_const 1).div ((differentiable_const 1).add (differentiable_exp.comp
    differentiable_neg)) fun s ↦ by positivity

theorem differentiableAt_logit {u : ℝ} (h0 : 0 < u) (h1 : u < 1) : DifferentiableAt ℝ logit u := by
  have h1' : 1 - u ≠ 0 := by linarith
  have hd : DifferentiableAt ℝ (fun v : ℝ ↦ v / (1 - v)) u :=
    differentiableAt_id.div ((differentiableAt_const 1).sub differentiableAt_id) h1'
  exact hd.log (div_ne_zero h0.ne' h1')

variable {n : ℕ}

/-- Coordinatewise logistic map. -/
noncomputable def toCube (x : Fin n → ℝ) : Fin n → ℝ := fun i ↦ logistic (x i)

/-- Coordinatewise logit map. -/
noncomputable def fromCube (y : Fin n → ℝ) : Fin n → ℝ := fun i ↦ logit (y i)

theorem toCube_mem (x : Fin n → ℝ) : toCube x ∈ cubeIoo := fun _ _ ↦
  ⟨logistic_pos _, logistic_lt_one _⟩

theorem fromCube_toCube (x : Fin n → ℝ) : fromCube (toCube x) = x := by
  ext i; exact logit_logistic _

theorem toCube_fromCube {y : Fin n → ℝ} (hy : y ∈ cubeIoo) : toCube (fromCube y) = y := by
  ext i; exact logistic_logit (hy i (mem_univ i)).1 (hy i (mem_univ i)).2

theorem toCube_injective : Injective (toCube (n := n)) :=
  fun x y h ↦ by rw [← fromCube_toCube x, h, fromCube_toCube]

theorem differentiable_toCube : Differentiable ℝ (toCube (n := n)) :=
  differentiable_pi.2 fun i ↦ differentiable_logistic.comp (differentiable_apply i)

theorem continuous_toCube : Continuous (toCube (n := n)) := differentiable_toCube.continuous

theorem differentiableOn_fromCube : DifferentiableOn ℝ (fromCube (n := n)) cubeIoo := by
  intro y hy
  refine (differentiableAt_pi.2 fun i ↦ ?_).differentiableWithinAt
  exact (differentiableAt_logit (hy i (mem_univ i)).1 (hy i (mem_univ i)).2).comp y
    (differentiableAt_apply i y)

theorem continuousOn_fromCube : ContinuousOn (fromCube (n := n)) cubeIoo :=
  differentiableOn_fromCube.continuousOn

theorem isOpen_cubeIoo : IsOpen (cubeIoo : Set (Fin n → ℝ)) :=
  isOpen_set_pi finite_univ fun _ _ ↦ isOpen_Ioo

theorem cubeIoo_subset_Icc : (cubeIoo : Set (Fin n → ℝ)) ⊆ Icc 0 1 := fun _ hy ↦
  ⟨fun i ↦ (hy i (mem_univ i)).1.le, fun i ↦ (hy i (mem_univ i)).2.le⟩

theorem image_toCube_eq_preimage (N : Set (Fin n → ℝ)) :
    toCube '' N = cubeIoo ∩ fromCube ⁻¹' N := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact ⟨toCube_mem x, by rw [mem_preimage, fromCube_toCube]; exact hx⟩
  · rintro ⟨hy, hyN⟩; exact ⟨fromCube y, hyN, toCube_fromCube hy⟩

/-- The logistic map preserves Lebesgue null sets in both directions. -/
theorem volume_image_toCube_eq_zero_iff (N : Set (Fin n → ℝ)) :
    volume (toCube '' N) = 0 ↔ volume N = 0 := by
  constructor
  · intro h
    have := addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (differentiableOn_fromCube.mono (image_subset_iff.2 fun x _ ↦ toCube_mem x)) h
    rwa [image_image, show (fun x ↦ fromCube (toCube x)) = id from funext fromCube_toCube,
      image_id] at this
  · intro h
    exact addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      differentiable_toCube.differentiableOn h

theorem image_toCube_subset_Icc (N : Set (Fin n → ℝ)) : toCube '' N ⊆ Icc 0 1 :=
  image_subset_iff.2 fun x _ ↦ cubeIoo_subset_Icc (toCube_mem x)

theorem measurableEmbedding_toCube : MeasurableEmbedding (toCube (n := n)) :=
  continuous_toCube.measurableEmbedding toCube_injective

/- ### The image of a measure on `ℝⁿ` under the logistic map -/

section MapToCube

variable (μ : Measure (Fin n → ℝ))

theorem map_toCube_apply (S : Set (Fin n → ℝ)) : μ.map toCube S = μ (toCube ⁻¹' S) :=
  measurableEmbedding_toCube.map_apply μ S

instance [NullSingletonClass μ] : NullSingletonClass (μ.map (toCube (n := n))) :=
  ⟨fun y ↦ by
    rw [map_toCube_apply]; exact (subsingleton_singleton.preimage toCube_injective).measure_zero μ⟩

/-- The image of `μ` under the logistic map does not charge sets disjoint from the open cube. -/
theorem map_toCube_eq_zero_of_disjoint {S : Set (Fin n → ℝ)} (hS : Disjoint S cubeIoo) :
    μ.map toCube S = 0 := by
  rw [map_toCube_apply, show toCube ⁻¹' S = ∅ from eq_empty_iff_forall_notMem.2 fun x hx ↦
    hS.notMem_of_mem_right (toCube_mem x) hx, measure_empty]

theorem map_toCube_Icc : μ.map toCube (Icc 0 1) = μ univ := by
  rw [map_toCube_apply, preimage_eq_univ_iff.2 (range_subset_iff.2 fun x ↦
    cubeIoo_subset_Icc (toCube_mem x))]

theorem posOnCube_map_toCube (hpos : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → 0 < μ U) :
    PosOnCube (μ.map toCube) := by
  rintro U hU ⟨y, hy⟩ hsub
  rw [map_toCube_apply]
  exact hpos _ (hU.preimage continuous_toCube) ⟨fromCube y, by
    rw [mem_preimage, toCube_fromCube (hsub hy)]; exact hy⟩

end MapToCube

/- ### A multiple of Lebesgue measure on the closed unit cube -/

section SmulVolumeIcc

variable {c : ℝ≥0∞}

theorem volume_Icc_zero_one_pi : volume (Icc (0 : Fin n → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

theorem volume_cubeIoo : volume (cubeIoo : Set (Fin n → ℝ)) = 1 := by
  rw [cubeIoo, Real.volume_pi_Ioo]; simp

/-- The boundary of the unit cube is Lebesgue null. -/
theorem volume_Icc_diff_cubeIoo : volume (Icc (0 : Fin n → ℝ) 1 \ cubeIoo) = 0 := by
  rw [measure_sdiff cubeIoo_subset_Icc isOpen_cubeIoo.measurableSet.nullMeasurableSet
    (by rw [volume_cubeIoo]; simp), volume_Icc_zero_one_pi, volume_cubeIoo, tsub_self]

theorem smul_volume_Icc_apply (S : Set (Fin n → ℝ)) :
    (c • volume.restrict (Icc 0 1)) S = c * volume (S ∩ Icc 0 1) := by
  rw [Measure.smul_apply, Measure.restrict_apply' measurableSet_Icc, smul_eq_mul]

theorem isFiniteMeasure_smul_volume_Icc (hc : c ≠ ⊤) :
    IsFiniteMeasure (c • volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
  ⟨by rw [smul_volume_Icc_apply, univ_inter, volume_Icc_zero_one_pi, mul_one]; exact hc.lt_top⟩

instance [NeZero n] : NullSingletonClass (c • volume.restrict (Icc (0 : Fin n → ℝ) 1)) :=
  ⟨fun y ↦ by rw [smul_volume_Icc_apply, measure_mono_null inter_subset_left
    (measure_singleton y), mul_zero]⟩

theorem posOnCube_smul_volume_Icc (hc : c ≠ 0) :
    PosOnCube (c • volume.restrict (Icc (0 : Fin n → ℝ) 1)) := by
  intro U hU hne hsub
  rw [smul_volume_Icc_apply, inter_eq_left.2 (hsub.trans cubeIoo_subset_Icc)]
  exact ENNReal.mul_pos hc (hU.measure_pos volume hne).ne'

/-- A multiple of Lebesgue measure on the closed cube does not charge sets disjoint from the open
cube. -/
theorem smul_volume_Icc_eq_zero_of_disjoint {S : Set (Fin n → ℝ)} (hS : Disjoint S cubeIoo) :
    (c • volume.restrict (Icc 0 1)) S = 0 := by
  have hsub : S ∩ Icc 0 1 ⊆ Icc 0 1 \ cubeIoo := fun y hy ↦ ⟨hy.2, hS.notMem_of_mem_left hy.1⟩
  rw [smul_volume_Icc_apply, measure_mono_null hsub volume_Icc_diff_cubeIoo, mul_zero]

theorem smul_volume_Icc_eq_zero_iff (hc : c ≠ 0) {S : Set (Fin n → ℝ)} (hS : S ⊆ Icc 0 1) :
    (c • volume.restrict (Icc 0 1)) S = 0 ↔ volume S = 0 := by
  rw [smul_volume_Icc_apply, inter_eq_left.2 hS, mul_eq_zero, or_iff_right hc]

end SmulVolumeIcc

/- ### Conjugating a homeomorphism of the cube by the logistic map -/

section ConjCube

variable (H₀ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hfix : ∀ x, x ∉ cubeIoo → H₀ x = x)

/-- A homeomorphism `H₀` of `ℝⁿ` fixing every point outside the open unit cube, conjugated by the
logistic map: the homeomorphism `fromCube ∘ H₀ ∘ toCube` of `ℝⁿ`. -/
noncomputable def conjCube : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toFun x := fromCube (H₀ (toCube x))
  invFun y := fromCube (H₀.symm (toCube y))
  left_inv x := by
    simp only
    rw [toCube_fromCube (mapsTo_cubeIoo hfix (toCube_mem x)), Homeomorph.symm_apply_apply,
      fromCube_toCube]
  right_inv y := by
    simp only
    rw [toCube_fromCube (mapsTo_cubeIoo (fun z hz ↦ symm_eq_self_of_fix (hfix z hz))
      (toCube_mem y)), Homeomorph.apply_symm_apply, fromCube_toCube]
  continuous_toFun := continuousOn_fromCube.comp_continuous
    (H₀.continuous.comp continuous_toCube) fun x ↦ mapsTo_cubeIoo hfix (toCube_mem x)
  continuous_invFun := continuousOn_fromCube.comp_continuous
    (H₀.symm.continuous.comp continuous_toCube) fun y ↦
      mapsTo_cubeIoo (fun z hz ↦ symm_eq_self_of_fix (hfix z hz)) (toCube_mem y)

theorem conjCube_apply (x : Fin n → ℝ) : conjCube H₀ hfix x = fromCube (H₀ (toCube x)) := rfl

theorem preimage_conjCube (N : Set (Fin n → ℝ)) :
    conjCube H₀ hfix ⁻¹' N = toCube ⁻¹' (H₀ ⁻¹' (toCube '' N)) := by
  ext x
  rw [mem_preimage, conjCube_apply, mem_preimage, mem_preimage, image_toCube_eq_preimage]
  exact ⟨fun hx ↦ ⟨mapsTo_cubeIoo hfix (toCube_mem x), hx⟩, And.right⟩

/-- Pushing `μ` forward by the conjugate equals pushing its logistic image forward by `H₀`,
evaluated on the logistic image of the set. -/
theorem map_conjCube_apply (μ : Measure (Fin n → ℝ)) (N : Set (Fin n → ℝ)) :
    μ.map (conjCube H₀ hfix) N = (μ.map toCube).map H₀ (toCube '' N) := by
  have h1 := MeasurableEquiv.map_apply (μ := μ) (conjCube H₀ hfix).toMeasurableEquiv N
  have h2 := MeasurableEquiv.map_apply (μ := μ.map toCube) H₀.toMeasurableEquiv (toCube '' N)
  simp only [Homeomorph.toMeasurableEquiv_coe] at h1 h2
  rw [h1, h2, map_toCube_apply, preimage_conjCube]

end ConjCube

/-- **OU≈ on `ℝⁿ` (`n ≠ 0`).** -/
theorem exists_homeomorph_equiv_volume_of_neZero [NeZero n] (μ : Measure (Fin n → ℝ))
    [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hpos : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), μ.map H ≪ volume ∧ volume ≪ μ.map H := by
  have hc : μ univ ≠ 0 := (hpos univ isOpen_univ univ_nonempty).ne'
  have := isFiniteMeasure_smul_volume_Icc (n := n) (measure_ne_top μ univ)
  have hbd : Disjoint (Icc (0 : Fin n → ℝ) 1)ᶜ cubeIoo :=
    disjoint_compl_left_iff_subset.2 cubeIoo_subset_Icc
  obtain ⟨H₀, hfix, hac1, hac2⟩ := exists_homeomorph_absolutelyContinuous_cube
    (posOnCube_map_toCube μ hpos) (posOnCube_smul_volume_Icc hc)
    (map_toCube_eq_zero_of_disjoint μ hbd) (smul_volume_Icc_eq_zero_of_disjoint hbd)
    (map_toCube_eq_zero_of_disjoint μ disjoint_sdiff_left)
    (smul_volume_Icc_eq_zero_of_disjoint disjoint_sdiff_left)
    (by rw [map_toCube_Icc, smul_volume_Icc_apply, inter_self, volume_Icc_zero_one_pi, mul_one])
  refine ⟨conjCube H₀ hfix, fun N hN ↦ ?_, fun N hN ↦ ?_⟩
  · rw [map_conjCube_apply]
    exact hac1 ((smul_volume_Icc_eq_zero_iff hc (image_toCube_subset_Icc N)).2
      ((volume_image_toCube_eq_zero_iff N).2 hN))
  · rw [map_conjCube_apply] at hN
    exact (volume_image_toCube_eq_zero_iff N).1
      ((smul_volume_Icc_eq_zero_iff hc (image_toCube_subset_Icc N)).1 (hac2 hN))

/-- **OU≈ on `ℝⁿ`.** A finite Borel measure without atoms, positive on nonempty open sets, is
carried by a homeomorphism to a measure with the same null sets as Lebesgue measure. -/
theorem exists_homeomorph_equiv_volume (μ : Measure (Fin n → ℝ)) [IsFiniteMeasure μ]
    [NullSingletonClass μ] (hpos : ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ H : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), μ.map H ≪ volume ∧ volume ≪ μ.map H := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have h := hpos univ isOpen_univ univ_nonempty
    have : (univ : Set (Fin 0 → ℝ)) = {0} := eq_singleton_iff_unique_mem.2
      ⟨mem_univ _, fun x _ ↦ funext fun i ↦ i.elim0⟩
    rw [this, measure_singleton] at h
    exact lt_irrefl _ h
  · have : NeZero n := ⟨hn.ne'⟩
    exact exists_homeomorph_equiv_volume_of_neZero μ hpos

/-- Transfer along a volume-preserving homeomorphism. -/
theorem exists_homeomorph_equiv_volume_of_homeomorph {X : Type*} [TopologicalSpace X]
    [MeasureSpace X] [BorelSpace X] (e : X ≃ₜ (Fin n → ℝ)) (he : MeasurePreserving e volume volume)
    (μ : Measure X) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (hpos : ∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) :
    ∃ H : X ≃ₜ X, μ.map H ≪ volume ∧ volume ≪ μ.map H := by
  set μ' := μ.map e with hμ'
  have hμ'app : ∀ S, μ' S = μ (e ⁻¹' S) := fun S ↦ by
    have := MeasurableEquiv.map_apply (μ := μ) e.toMeasurableEquiv S
    simpa using this
  have : NullSingletonClass μ' := ⟨fun y ↦ by
    rw [hμ'app, show e ⁻¹' {y} = {e.symm y} by
        ext x; simp only [mem_preimage, mem_singleton_iff]; rw [Homeomorph.eq_symm_apply],
      measure_singleton]⟩
  obtain ⟨H', h1, h2⟩ := exists_homeomorph_equiv_volume μ' fun U hU hne ↦ by
    rw [hμ'app]
    exact hpos _ (hU.preimage e.continuous) (hne.preimage e.surjective)
  have hvol : (volume : Measure X) = (volume : Measure (Fin n → ℝ)).map e.symm := by
    rw [← he.map_eq, Measure.map_map e.symm.continuous.measurable e.continuous.measurable]
    simp
  have hmap : μ.map ((e.trans H').trans e.symm) = (μ'.map H').map e.symm := by
    rw [hμ', Measure.map_map H'.continuous.measurable e.continuous.measurable,
      Measure.map_map e.symm.continuous.measurable (H'.continuous.comp e.continuous).measurable]
    rfl
  refine ⟨(e.trans H').trans e.symm, ?_, ?_⟩ <;> rw [hmap, hvol]
  exacts [h1.map e.symm.continuous.measurable, h2.map e.symm.continuous.measurable]

theorem measurable_fromCube : Measurable (fromCube (n := n)) := by
  unfold fromCube logit
  fun_prop

/-- On a space homeomorphic to `ℝⁿ` there is a finite measure without atoms, positive on nonempty
open sets. -/
theorem exists_finite_pos_measure [NeZero n] {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [BorelSpace X] (e : X ≃ₜ (Fin n → ℝ)) :
    ∃ γ : Measure X, IsFiniteMeasure γ ∧ NullSingletonClass γ ∧
      ∀ U : Set X, IsOpen U → U.Nonempty → 0 < γ U := by
  set γ₀ : Measure (Fin n → ℝ) := (volume.restrict cubeIoo).map fromCube with hγ₀
  have hγ₀app : ∀ S, MeasurableSet S → γ₀ S = volume (toCube '' S) := fun S hS ↦ by
    rw [hγ₀, Measure.map_apply measurable_fromCube hS,
      Measure.restrict_apply (measurable_fromCube hS), image_toCube_eq_preimage, inter_comm]
  refine ⟨γ₀.map e.symm, ?_, ⟨fun x ↦ ?_⟩, fun U hU hne ↦ ?_⟩
  · refine ⟨?_⟩
    rw [Measure.map_apply e.symm.continuous.measurable MeasurableSet.univ, preimage_univ,
      hγ₀app _ MeasurableSet.univ]
    refine lt_of_le_of_lt (measure_mono
      (image_subset_iff.2 fun x _ ↦ toCube_mem x : toCube '' univ ⊆ cubeIoo)) ?_
    rw [cubeIoo, Real.volume_pi_Ioo]; simp
  · rw [Measure.map_apply e.symm.continuous.measurable (measurableSet_singleton x),
      show e.symm ⁻¹' {x} = {e x} by ext y; simp [Homeomorph.symm_apply_eq],
      hγ₀app _ (measurableSet_singleton _), image_singleton, measure_singleton]
  · rw [Measure.map_apply e.symm.continuous.measurable hU.measurableSet,
      hγ₀app _ (hU.preimage e.symm.continuous).measurableSet, image_toCube_eq_preimage]
    obtain ⟨x, hx⟩ := hne
    refine (continuousOn_fromCube.isOpen_inter_preimage isOpen_cubeIoo
      (hU.preimage e.symm.continuous)).measure_pos volume ⟨toCube (e x), toCube_mem _, ?_⟩
    simp [fromCube_toCube, hx]

/-- The homeomorphism `EuclideanSpace ℝ (Fin n) ≃ₜ (Fin n → ℝ)`, volume preserving. -/
theorem euclidean_equiv_volume (n : ℕ) :
    MeasurePreserving ((EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph) volume volume :=
  PiLp.volume_preserving_ofLp (ι := Fin n)

end OxtobyUlam
