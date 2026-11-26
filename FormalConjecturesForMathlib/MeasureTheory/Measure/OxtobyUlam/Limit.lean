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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# The limit of the construction

`A j, B j` are homeomorphisms of a complete metric space, the identity off `U`. Every point of `U`
lies, for each `j`, in a closed "cell" `P` whose images under `A j'` and `B j'` no longer change
for `j' ≥ j + 1` and are `(1/2) ^ j`-small; the same with the roles of `A` and `B` exchanged.
Then `B j ∘ (A j)⁻¹` converges uniformly to a homeomorphism `H` with `H (A (j+1) '' P) = B (j+1) '' P`
for every such cell.
-/

@[expose] public section

open Set Filter Topology Metric

namespace OxtobyUlam

variable {X : Type*} [MetricSpace X]

/-- The approximating maps. -/
def seqMap (A B : ℕ → X ≃ₜ X) (j : ℕ) (x : X) : X := B j ((A j).symm x)

/-- A closed set whose images are frozen from `j + 1` on. -/
def Frozen (A B : ℕ → X ≃ₜ X) (j : ℕ) (P : Set X) : Prop :=
  IsClosed P ∧ ∀ j' ≥ j + 1, A j' '' P = A (j + 1) '' P ∧ B j' '' P = B (j + 1) '' P

/-- A frozen set with small images at `j + 1`. -/
def FrozenCell (A B : ℕ → X ≃ₜ X) (j : ℕ) (P : Set X) : Prop :=
  Frozen A B j P ∧
    (∀ y ∈ A (j + 1) '' P, ∀ z ∈ A (j + 1) '' P, dist y z < (1 / 2 : ℝ) ^ j) ∧
    (∀ y ∈ B (j + 1) '' P, ∀ z ∈ B (j + 1) '' P, dist y z < (1 / 2 : ℝ) ^ j)

theorem Frozen.swap {A B : ℕ → X ≃ₜ X} {j : ℕ} {P : Set X} (h : Frozen A B j P) :
    Frozen B A j P :=
  ⟨h.1, fun j' hj' ↦ ⟨(h.2 j' hj').2, (h.2 j' hj').1⟩⟩

theorem FrozenCell.swap {A B : ℕ → X ≃ₜ X} {j : ℕ} {P : Set X} (h : FrozenCell A B j P) :
    FrozenCell B A j P :=
  ⟨h.1.swap, h.2.2, h.2.1⟩

/-- The hypotheses of the limit construction. -/
structure Cells (U : Set X) (A B : ℕ → X ≃ₜ X) : Prop where
  fixA : ∀ j x, x ∉ U → A j x = x
  fixB : ∀ j x, x ∉ U → B j x = x
  coverA : ∀ j, ∀ x ∈ U, ∃ P, FrozenCell A B j P ∧ x ∈ A (j + 1) '' P
  coverB : ∀ j, ∀ x ∈ U, ∃ P, FrozenCell A B j P ∧ x ∈ B (j + 1) '' P

variable {U : Set X} {A B : ℕ → X ≃ₜ X}

theorem Cells.swap (h : Cells U A B) : Cells U B A :=
  ⟨h.fixB, h.fixA, fun j x hx ↦ (h.coverB j x hx).imp fun _ hP ↦ ⟨hP.1.swap, hP.2⟩,
    fun j x hx ↦ (h.coverA j x hx).imp fun _ hP ↦ ⟨hP.1.swap, hP.2⟩⟩

theorem symm_eq_self_of_fix {e : X ≃ₜ X} {x : X} (h : e x = x) : e.symm x = x := by
  rw [Homeomorph.symm_apply_eq]; exact h.symm

theorem Cells.seqMap_of_not_mem (h : Cells U A B) (j : ℕ) {x : X} (hx : x ∉ U) :
    seqMap A B j x = x := by
  rw [seqMap, symm_eq_self_of_fix (h.fixA j x hx), h.fixB j x hx]

/-- Inside a frozen cell the approximating maps land in the frozen image. -/
theorem seqMap_mem_of_frozen {j : ℕ} {P : Set X} (hP : Frozen A B j P) {j' : ℕ}
    (hj' : j + 1 ≤ j') {x : X} (hx : x ∈ A (j + 1) '' P) : seqMap A B j' x ∈ B (j + 1) '' P := by
  rw [← (hP.2 j' hj').1] at hx
  rw [← (hP.2 j' hj').2]
  obtain ⟨y, hy, rfl⟩ := hx
  exact ⟨y, hy, by simp [seqMap]⟩

theorem Cells.dist_lt (h : Cells U A B) (j : ℕ) {j' : ℕ} (hj' : j + 1 ≤ j') (x : X) :
    dist (seqMap A B (j + 1) x) (seqMap A B j' x) < (1 / 2 : ℝ) ^ j := by
  by_cases hx : x ∈ U
  · obtain ⟨P, hP, hxP⟩ := h.coverA j x hx
    exact hP.2.2 _ (seqMap_mem_of_frozen hP.1 le_rfl hxP) _ (seqMap_mem_of_frozen hP.1 hj' hxP)
  · rw [h.seqMap_of_not_mem _ hx, h.seqMap_of_not_mem _ hx, dist_self]; positivity

section Complete

variable [CompleteSpace X] [Nonempty X]

omit [CompleteSpace X] [Nonempty X] in
theorem Cells.cauchySeq (h : Cells U A B) (x : X) : CauchySeq fun j ↦ seqMap A B j x := by
  rw [Metric.cauchySeq_iff']
  intro ε hε
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨j + 1, fun j' hj' ↦ ?_⟩
  rw [dist_comm]
  exact (h.dist_lt j hj' x).trans hj

omit [CompleteSpace X] in
/-- The limit map. -/
noncomputable def limMap (A B : ℕ → X ≃ₜ X) (x : X) : X := limUnder atTop fun j ↦ seqMap A B j x

theorem Cells.tendsto (h : Cells U A B) (x : X) :
    Tendsto (fun j ↦ seqMap A B j x) atTop (𝓝 (limMap A B x)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h.cauchySeq x))

theorem Cells.dist_le (h : Cells U A B) (j : ℕ) (x : X) :
    dist (seqMap A B (j + 1) x) (limMap A B x) ≤ (1 / 2 : ℝ) ^ j :=
  le_of_tendsto (tendsto_const_nhds.dist (h.tendsto x))
    (eventually_atTop.2 ⟨j + 1, fun _ hj' ↦ (h.dist_lt j hj' x).le⟩)

theorem Cells.continuous (h : Cells U A B) : Continuous (limMap A B) := by
  have hT : TendstoUniformly (fun j ↦ seqMap A B (j + 1)) (limMap A B) atTop := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    refine eventually_atTop.2 ⟨j₀, fun j hj x ↦ ?_⟩
    rw [dist_comm]
    calc dist (seqMap A B (j + 1) x) (limMap A B x) ≤ (1 / 2 : ℝ) ^ j := h.dist_le j x
      _ ≤ (1 / 2 : ℝ) ^ j₀ := pow_le_pow_of_le_one (by norm_num) (by norm_num) hj
      _ < ε := hj₀
  exact hT.continuous (Eventually.of_forall (f := atTop) (fun j ↦
    show Continuous (seqMap A B (j + 1)) from
      (B (j + 1)).continuous.comp (A (j + 1)).symm.continuous)).frequently

theorem Cells.limMap_of_not_mem (h : Cells U A B) {x : X} (hx : x ∉ U) : limMap A B x = x :=
  tendsto_nhds_unique (h.tendsto x) (by simp [h.seqMap_of_not_mem _ hx])

/-- The limit maps a frozen cell into its frozen image. -/
theorem Cells.limMap_mem (h : Cells U A B) {j : ℕ} {P : Set X} (hP : Frozen A B j P)
    {x : X} (hx : x ∈ A (j + 1) '' P) : limMap A B x ∈ B (j + 1) '' P :=
  ((B (j + 1)).isClosedMap P hP.1).mem_of_tendsto (h.tendsto x)
    (eventually_atTop.2 ⟨j + 1, fun _ hj' ↦ seqMap_mem_of_frozen hP hj' hx⟩)

/-- The two limits are inverse to each other. -/
theorem Cells.limMap_limMap (h : Cells U A B) (y : X) : limMap A B (limMap B A y) = y := by
  by_cases hy : y ∈ U
  · refine eq_of_forall_dist_le fun ε hε ↦ ?_
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
    obtain ⟨P, hP, hyP⟩ := h.coverB j y hy
    have h1 : limMap B A y ∈ A (j + 1) '' P := h.swap.limMap_mem hP.1.swap hyP
    have h2 : limMap A B (limMap B A y) ∈ B (j + 1) '' P := h.limMap_mem hP.1 h1
    exact (hP.2.2 _ h2 _ hyP).le.trans hj.le
  · rw [h.swap.limMap_of_not_mem hy, h.limMap_of_not_mem hy]

/-- **The limit homeomorphism.** -/
noncomputable def Cells.homeo (h : Cells U A B) : X ≃ₜ X where
  toFun := limMap A B
  invFun := limMap B A
  left_inv := h.swap.limMap_limMap
  right_inv := h.limMap_limMap
  continuous_toFun := h.continuous
  continuous_invFun := h.swap.continuous

theorem Cells.homeo_apply (h : Cells U A B) (x : X) : h.homeo x = limMap A B x := rfl

/-- The limit homeomorphism maps every frozen cell onto its frozen image. -/
theorem Cells.homeo_image (h : Cells U A B) {j : ℕ} {P : Set X} (hP : Frozen A B j P) :
    h.homeo '' (A (j + 1) '' P) = B (j + 1) '' P := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ h.limMap_mem hP hx) fun y hy ↦ ?_
  exact ⟨limMap B A y, h.swap.limMap_mem hP.swap hy, h.limMap_limMap y⟩

theorem Cells.homeo_of_not_mem (h : Cells U A B) {x : X} (hx : x ∉ U) : h.homeo x = x :=
  h.limMap_of_not_mem hx

end Complete

end OxtobyUlam
