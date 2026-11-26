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

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Topology.Metrizable.Basic

/-!
# Szlenk derivations

For a real normed space `X`, a set `A` in the weak-* dual and `ε : ℝ`:

* `WeakDual.Szlenk.derivation ε A` (diameter form): the points of `A` all of whose weak-*
  neighbourhoods contain two points of `A` at norm distance greater than `ε`;
* `WeakDual.Szlenk.pointDerivation ε A` (point form): the points `x ∈ A` all of whose weak-*
  neighbourhoods contain a point of `A` at norm distance greater than `ε` from `x`;
* `WeakDual.Szlenk.iterate` and `WeakDual.Szlenk.pointIterate`: their transfinite iterations
  (via `OrdinalApprox.gfpApprox`, as `CantorBendixson.iteratedDerivedSet`).

The diameter form preserves weak-* closed sets (`isClosed_iterate`), which is what the countability
of the Szlenk index of a space with separable dual needs, and the embedding lemma below is proved
for it; the point form is convenient for lower bounds (Dirac functionals on `C(K, ℝ)`, see
`SzlenkContinuousMap`). Every point iterate is contained in the diameter iterate
(`pointIterate_subset_iterate`).

If `X` and its dual are separable (the first follows from the second,
`NormedSpace.separableSpace_of_separableSpace_strongDual`), the diameter iterates of a weak-*
compact set become empty at a countable ordinal (`exists_lt_omega_one_iterate_eq_empty`): by Baire
category each nonempty compact stage loses a point (`exists_mem_notMem_derivation`), and a strictly
decreasing transfinite sequence of closed sets in a second-countable space is countable. The first
step covers the weak-* dual by preimages of small norm balls around a dense sequence
(`iUnion_preimage_closedBall_denseSeq_eq_univ`), finds a relatively open piece of the compact set
inside one of them (`IsCompact.exists_isOpen_nonempty_inter_subset`), and concludes with
`notMem_derivation_of_forall_norm_sub_le`.

* `TopologicalSpace.countable_setOf_nonempty_diff_succ`: an antitone family of closed sets in a
  second-countable space strictly decreases at only countably many successor steps.
* `Set.Countable.exists_lt_omega_one_notMem`: a countable set of ordinals misses some countable
  ordinal.

If `T : X →L[ℝ] Y` satisfies `c * ‖x‖ ≤ ‖T x‖` and `‖T‖ ≤ M`, the iterates of a ball of `X*` are
images under the restriction `T*` of iterates of a ball of `Y*` with parameter `ε / (2 * M)`
and radius `r / c` in place of `r` (`iterate_closedBall_subset_image_restrict`): the one-step
inclusion (`derivation_image_subset`) uses compactness of the complement of a tube around a fibre
of `T*` (`IsCompact.compl_image_diff_mem_nhds`) and small neighbourhoods of the points outside a
derivation (`exists_isOpen_forall_norm_sub_le_of_notMem_derivation`) to find a neighbourhood of a
point outside the image of a derivation on which the image is close to the point
(`exists_mem_nhds_norm_sub_le_of_notMem_image_derivation`), and concludes with
`notMem_derivation_of_forall_norm_sub_le_half`; the limit step uses directed
intersections of compact fibres (`IsCompact.iInter_image_subset_image_iInter`, applied to the
compact iterates, `isCompact_iterate`), and Hahn–Banach enters only through
`closedBall_subset_image_restrict`, via `ContinuousLinearMap.exists_comp_eq_of_mul_norm_le` (with
`ContinuousLinearMap.injective_of_mul_norm_le` and
`ContinuousLinearMap.norm_apply_le_div_mul_of_mul_norm_le`). Informally, the Szlenk index of `X`
is at most that of `Y`.

## References

* W. Szlenk, *The non-existence of a separable reflexive Banach space universal for all separable
  reflexive Banach spaces*, Studia Math. 30 (1968), 53–61.
-/

@[expose] public section

open Topology Set Filter OrdinalApprox Cardinal Ordinal

noncomputable section

namespace WeakDual.Szlenk

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The Szlenk derivation (diameter form): the points `x ∈ A` all of whose weak-* neighbourhoods
contain two points of `A` at norm distance greater than `ε`. -/
def derivation (ε : ℝ) : Set (WeakDual ℝ X) →o Set (WeakDual ℝ X) where
  toFun A := {x | x ∈ A ∧ ∀ W ∈ 𝓝 x, ∃ y ∈ A ∩ W, ∃ z ∈ A ∩ W,
    ε < ‖toStrongDual y - toStrongDual z‖}
  monotone' A B h x hx := ⟨h hx.1, fun W hW => by
    obtain ⟨y, hy, z, hz, hd⟩ := hx.2 W hW
    exact ⟨y, ⟨h hy.1, hy.2⟩, z, ⟨h hz.1, hz.2⟩, hd⟩⟩

/-- The Szlenk derivation (point form): the points `x ∈ A` all of whose weak-* neighbourhoods
contain a point of `A` at norm distance greater than `ε` from `x`. -/
def pointDerivation (ε : ℝ) : Set (WeakDual ℝ X) →o Set (WeakDual ℝ X) where
  toFun A := {x | x ∈ A ∧ ∀ W ∈ 𝓝 x, ∃ y ∈ A ∩ W, ε < ‖toStrongDual y - toStrongDual x‖}
  monotone' A B h x hx := ⟨h hx.1, fun W hW => by
    obtain ⟨y, hy, hd⟩ := hx.2 W hW
    exact ⟨y, ⟨h hy.1, hy.2⟩, hd⟩⟩

/-- The closed unit ball of the dual, as a set in the weak-* dual: the set whose Szlenk iterates
are compared in the applications. -/
abbrev dualBall (X : Type*) [NormedAddCommGroup X] [NormedSpace ℝ X] : Set (WeakDual ℝ X) :=
  toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) 1

/-- Transfinite iteration of the diameter Szlenk derivation. -/
def iterate (ε : ℝ) (A : Set (WeakDual ℝ X)) : Ordinal → Set (WeakDual ℝ X) :=
  gfpApprox (derivation ε) A

/-- Transfinite iteration of the point Szlenk derivation. -/
def pointIterate (ε : ℝ) (A : Set (WeakDual ℝ X)) : Ordinal → Set (WeakDual ℝ X) :=
  gfpApprox (pointDerivation ε) A

variable {ε ε' : ℝ} {A B : Set (WeakDual ℝ X)} {a : Ordinal}

theorem derivation_subset (ε : ℝ) (A : Set (WeakDual ℝ X)) : derivation ε A ⊆ A :=
  fun _ hx => hx.1

theorem pointDerivation_subset (ε : ℝ) (A : Set (WeakDual ℝ X)) : pointDerivation ε A ⊆ A :=
  fun _ hx => hx.1

theorem pointDerivation_subset_derivation (ε : ℝ) (A : Set (WeakDual ℝ X)) :
    pointDerivation ε A ⊆ derivation ε A := fun x hx => ⟨hx.1, fun W hW => by
  obtain ⟨y, hy, hd⟩ := hx.2 W hW
  exact ⟨y, hy, x, ⟨hx.1, mem_of_mem_nhds hW⟩, hd⟩⟩

theorem derivation_anti (h : ε ≤ ε') (A : Set (WeakDual ℝ X)) :
    derivation ε' A ⊆ derivation ε A := fun x hx => ⟨hx.1, fun W hW => by
  obtain ⟨y, hy, z, hz, hd⟩ := hx.2 W hW
  exact ⟨y, hy, z, hz, h.trans_lt hd⟩⟩

theorem pointDerivation_anti (h : ε ≤ ε') (A : Set (WeakDual ℝ X)) :
    pointDerivation ε' A ⊆ pointDerivation ε A := fun x hx => ⟨hx.1, fun W hW => by
  obtain ⟨y, hy, hd⟩ := hx.2 W hW
  exact ⟨y, hy, h.trans_lt hd⟩⟩

theorem isClosed_derivation (hA : IsClosed A) : IsClosed (derivation ε A) := by
  refine isClosed_of_closure_subset fun x hx => ⟨hA.closure_subset
    (closure_mono (derivation_subset ε A) hx), fun W hW => ?_⟩
  obtain ⟨V, hVW, hVo, hxV⟩ := mem_nhds_iff.1 hW
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff.1 hx V hVo hxV
  obtain ⟨y, hy, y', hy', hd⟩ := hz.2 V (hVo.mem_nhds hzV)
  exact ⟨y, ⟨hy.1, hVW hy.2⟩, y', ⟨hy'.1, hVW hy'.2⟩, hd⟩

/-- A point `x ∈ A` outside the Szlenk derivation `derivation ε A` has an open neighbourhood `O`
such that any two points of `A ∩ O` are at norm distance at most `ε`. -/
theorem exists_isOpen_forall_norm_sub_le_of_notMem_derivation {x : WeakDual ℝ X} (hxA : x ∈ A)
    (hx : x ∉ derivation ε A) : ∃ O, IsOpen O ∧ x ∈ O ∧
      ∀ y ∈ A ∩ O, ∀ z ∈ A ∩ O, ‖toStrongDual y - toStrongDual z‖ ≤ ε := by
  have : ∃ W ∈ 𝓝 x, ∀ y ∈ A ∩ W, ∀ z ∈ A ∩ W, ‖toStrongDual y - toStrongDual z‖ ≤ ε := by
    by_contra h
    push Not at h
    exact hx ⟨hxA, h⟩
  obtain ⟨W, hW, hWs⟩ := this
  obtain ⟨O, hOW, hOo, hxO⟩ := mem_nhds_iff.1 hW
  exact ⟨O, hOo, hxO, fun y hy z hz ↦ hWs y ⟨hy.1, hOW hy.2⟩ z ⟨hz.1, hOW hz.2⟩⟩

/-- Conversely, a point `x` with a neighbourhood `U` such that any two points of `A ∩ U` are at
norm distance at most `ε` is not in the Szlenk derivation `derivation ε A`. -/
theorem notMem_derivation_of_forall_norm_sub_le {x : WeakDual ℝ X} {U : Set (WeakDual ℝ X)}
    (hU : U ∈ 𝓝 x) (h : ∀ y ∈ A ∩ U, ∀ z ∈ A ∩ U, ‖toStrongDual y - toStrongDual z‖ ≤ ε) :
    x ∉ derivation ε A := fun hx => by
  obtain ⟨y, hy, z, hz, hd⟩ := hx.2 U hU
  exact (h y hy z hz).not_gt hd

/-- A point `x` with a neighbourhood `U` such that all points of `A ∩ U` lie within norm distance
`ε / 2` of a fixed `c` is not in the Szlenk derivation `derivation ε A`. -/
theorem notMem_derivation_of_forall_norm_sub_le_half {x c : WeakDual ℝ X}
    {U : Set (WeakDual ℝ X)} (hU : U ∈ 𝓝 x)
    (h : ∀ y ∈ A ∩ U, ‖toStrongDual y - toStrongDual c‖ ≤ ε / 2) : x ∉ derivation ε A :=
  notMem_derivation_of_forall_norm_sub_le hU fun y hy z hz => by
    have := norm_sub_le_norm_sub_add_norm_sub (toStrongDual y) (toStrongDual c) (toStrongDual z)
    rw [norm_sub_rev (toStrongDual c)] at this
    linarith [h y hy, h z hz]

@[simp] theorem iterate_zero : iterate ε A 0 = A := gfpApprox_zero _

@[simp] theorem iterate_succ (a : Ordinal) :
    iterate ε A (a + 1) = derivation ε (iterate ε A a) :=
  gfpApprox_add_one _ (derivation_subset ε A) a

theorem iterate_limit (ha : Order.IsSuccLimit a) :
    iterate ε A a = ⋂ b : Iio a, iterate ε A b := by
  simpa [iterate] using gfpApprox_of_isSuccLimit (derivation ε) (x := A) ha

@[simp] theorem pointIterate_zero : pointIterate ε A 0 = A := gfpApprox_zero _

@[simp] theorem pointIterate_succ (a : Ordinal) :
    pointIterate ε A (a + 1) = pointDerivation ε (pointIterate ε A a) :=
  gfpApprox_add_one _ (pointDerivation_subset ε A) a

theorem pointIterate_limit (ha : Order.IsSuccLimit a) :
    pointIterate ε A a = ⋂ b : Iio a, pointIterate ε A b := by
  simpa [pointIterate] using gfpApprox_of_isSuccLimit (pointDerivation ε) (x := A) ha

theorem iterate_antitone (ε : ℝ) (A : Set (WeakDual ℝ X)) : Antitone (iterate ε A) :=
  gfpApprox_anti_right _

theorem pointIterate_antitone (ε : ℝ) (A : Set (WeakDual ℝ X)) :
    Antitone (pointIterate ε A) :=
  gfpApprox_anti_right _

theorem iterate_subset (a : Ordinal) : iterate ε A a ⊆ A := gfpApprox_le _

theorem pointIterate_subset (a : Ordinal) : pointIterate ε A a ⊆ A := gfpApprox_le _

theorem iterate_mono (h : A ⊆ B) (a : Ordinal) : iterate ε A a ⊆ iterate ε B a :=
  gfpApprox_mono_mid _ h a

theorem pointIterate_mono (h : A ⊆ B) (a : Ordinal) :
    pointIterate ε A a ⊆ pointIterate ε B a :=
  gfpApprox_mono_mid _ h a

theorem isClosed_iterate (hA : IsClosed A) (a : Ordinal) : IsClosed (iterate ε A a) := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa using hA
  | add_one a ih => simpa using isClosed_derivation ih
  | limit a ha ih =>
    rw [iterate_limit ha]
    exact isClosed_iInter fun b => ih b b.2

/-- The Szlenk iterates of a weak-* compact set are weak-* compact. -/
theorem isCompact_iterate (hA : IsCompact A) (a : Ordinal) : IsCompact (iterate ε A a) :=
  hA.of_isClosed_subset (isClosed_iterate hA.isClosed a) (iterate_subset a)

/-- Comparison of two families of iterates driven by operators `f ≤ g`. -/
private theorem gfpApprox_le_of_le {f g : Set (WeakDual ℝ X) →o Set (WeakDual ℝ X)}
    (hf : ∀ S, f S ⊆ S) (hg : ∀ S, g S ⊆ S) (hfg : ∀ S, f S ⊆ g S)
    {A B : Set (WeakDual ℝ X)} (hAB : A ⊆ B) (a : Ordinal) :
    gfpApprox f A a ⊆ gfpApprox g B a := by
  induction a using Ordinal.limitRecOn with
  | zero => simpa [gfpApprox_zero] using hAB
  | add_one a ih =>
    rw [gfpApprox_add_one _ (hf A), gfpApprox_add_one _ (hg B)]
    exact (f.monotone ih).trans (hfg _)
  | limit a ha ih =>
    rw [gfpApprox_of_isSuccLimit _ ha, gfpApprox_of_isSuccLimit _ ha]
    exact iInf_mono fun b => ih b b.2

theorem pointIterate_subset_iterate (h : A ⊆ B) (a : Ordinal) :
    pointIterate ε A a ⊆ iterate ε B a :=
  gfpApprox_le_of_le (pointDerivation_subset ε) (derivation_subset ε)
    (pointDerivation_subset_derivation ε) h a

theorem iterate_anti (h : ε ≤ ε') (hAB : A ⊆ B) (a : Ordinal) :
    iterate ε' A a ⊆ iterate ε B a :=
  gfpApprox_le_of_le (derivation_subset ε') (derivation_subset ε) (derivation_anti h) hAB a

theorem pointIterate_anti (h : ε ≤ ε') (hAB : A ⊆ B) (a : Ordinal) :
    pointIterate ε' A a ⊆ pointIterate ε B a :=
  gfpApprox_le_of_le (pointDerivation_subset ε') (pointDerivation_subset ε)
    (pointDerivation_anti h) hAB a

/-! ### Countability of the index when the dual is separable -/

/-- **Baire category in a compact set.** If a nonempty compact subset `A` of a Hausdorff space is
covered by countably many closed sets `C n`, then some `C n` contains a nonempty relatively open
subset `A ∩ U` of `A`. -/
theorem _root_.IsCompact.exists_isOpen_nonempty_inter_subset {Z : Type*} [TopologicalSpace Z]
    [T2Space Z] {A : Set Z} (hA : IsCompact A) (hne : A.Nonempty) {C : ℕ → Set Z}
    (hC : ∀ n, IsClosed (C n)) (hcov : A ⊆ ⋃ n, C n) :
    ∃ n U, IsOpen U ∧ (A ∩ U).Nonempty ∧ A ∩ U ⊆ C n := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : Nonempty A := hne.to_subtype
  obtain ⟨n, a, ha⟩ := nonempty_interior_of_iUnion_of_closed
    (f := fun n => ((↑) : A → Z) ⁻¹' C n) (fun n => (hC n).preimage continuous_subtype_val)
    (eq_univ_of_forall fun a => by simpa using hcov a.2)
  obtain ⟨U, hUo, hUeq⟩ := isOpen_induced_iff.1 (isOpen_interior (s := ((↑) : A → Z) ⁻¹' C n))
  refine ⟨n, U, hUo, ⟨a, a.2, ?_⟩, fun y hy => ?_⟩
  · have h' : a ∈ interior (((↑) : A → Z) ⁻¹' C n) := ha
    rw [← hUeq] at h'
    exact h'
  · have h' : (⟨y, hy.1⟩ : A) ∈ ((↑) : A → Z) ⁻¹' U := hy.2
    rw [hUeq] at h'
    exact interior_subset (s := ((↑) : A → Z) ⁻¹' C n) h'

/-- If the dual of `X` is separable, the weak-* preimages of the closed norm balls of radius
`r > 0` around the points of a dense sequence of the dual cover the weak-* dual. -/
theorem iUnion_preimage_closedBall_denseSeq_eq_univ
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)] {r : ℝ} (hr : 0 < r) :
    ⋃ n, toStrongDual ⁻¹' Metric.closedBall (TopologicalSpace.denseSeq (StrongDual ℝ X) n) r =
      (univ : Set (WeakDual ℝ X)) := by
  refine eq_univ_of_forall fun a => mem_iUnion.2 ?_
  obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq (StrongDual ℝ X)).exists_dist_lt
    (toStrongDual a) hr
  exact ⟨n, show toStrongDual a ∈ _ from Metric.mem_closedBall.2 hn.le⟩

/-- If the dual of `X` is separable, the Szlenk derivation of a nonempty weak-* compact set is a
proper subset (Baire category in the compact set). -/
theorem exists_mem_notMem_derivation [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    {ε : ℝ} (hε : 0 < ε) {A : Set (WeakDual ℝ X)} (hA : IsCompact A) (hne : A.Nonempty) :
    ∃ x ∈ A, x ∉ derivation ε A := by
  set d := TopologicalSpace.denseSeq (StrongDual ℝ X)
  obtain ⟨n, U, hUo, ⟨a, haA, haU⟩, hsub⟩ := hA.exists_isOpen_nonempty_inter_subset hne
    (fun n => WeakDual.isClosed_closedBall (d n) (ε / 3))
    ((subset_univ A).trans (iUnion_preimage_closedBall_denseSeq_eq_univ (r := ε / 3)
      (by positivity)).ge)
  refine ⟨a, haA, notMem_derivation_of_forall_norm_sub_le (hUo.mem_nhds haU) fun y hy z hz => ?_⟩
  have h1 : dist (toStrongDual y) (d n) ≤ ε / 3 := hsub hy
  have h2 : dist (toStrongDual z) (d n) ≤ ε / 3 := hsub hz
  rw [← dist_eq_norm]
  linarith [dist_triangle_right (toStrongDual y) (toStrongDual z) (d n)]

/-- In a second-countable space, an antitone family of closed sets indexed by a successor order
strictly decreases from `i` to `Order.succ i` for at most countably many `i`. -/
theorem _root_.TopologicalSpace.countable_setOf_nonempty_diff_succ {Z ι : Type*}
    [TopologicalSpace Z] [SecondCountableTopology Z] [LinearOrder ι] [SuccOrder ι]
    {s : ι → Set Z} (hs : Antitone s) (hc : ∀ i, IsClosed (s i)) :
    {i | (s i \ s (Order.succ i)).Nonempty}.Countable := by
  open TopologicalSpace in
  have key : ∀ i : {i | (s i \ s (Order.succ i)).Nonempty}, ∃ x ∈ s i, ∃ u ∈ countableBasis Z,
      x ∈ u ∧ Disjoint u (s (Order.succ i)) := by
    rintro ⟨i, x, hx, hxs⟩
    obtain ⟨u, hu, hxu, huO⟩ :=
      (isBasis_countableBasis Z).exists_subset_of_mem_open hxs (hc _).isOpen_compl
    exact ⟨x, hx, u, hu, hxu, disjoint_compl_left.mono_left huO⟩
  choose x hx u hu hxu hdisj using key
  have : Countable (countableBasis Z) := (countable_countableBasis Z).to_subtype
  refine countable_coe_iff.1 (Function.Injective.countable
    (f := fun i => (⟨u i, hu i⟩ : countableBasis Z)) fun i j h => ?_)
  have h' : u i = u j := congrArg Subtype.val h
  by_contra hij
  wlog hlt : (i : ι) < j generalizing i j
  · exact this j i h.symm h'.symm (Ne.symm hij)
      ((Subtype.coe_injective.ne hij).lt_or_gt.resolve_left hlt)
  exact (hdisj i).ne_of_mem (h' ▸ hxu j) (hs (Order.succ_le_of_lt hlt) (hx j)) rfl

/-- A countable set of ordinals misses some countable ordinal. -/
theorem _root_.Set.Countable.exists_lt_omega_one_notMem {S : Set Ordinal} (hS : S.Countable) :
    ∃ β < ω₁, β ∉ S := by
  have : Countable ↥(S ∩ Iio ω₁) := (hS.mono inter_subset_left).to_subtype
  have hβ : ⨆ s : ↥(S ∩ Iio ω₁), ((s : Ordinal) + 1) < ω₁ := Ordinal.iSup_lt_omega_one fun s =>
    by simpa [Order.succ_eq_add_one] using (isSuccLimit_omega 1).succ_lt s.2.2
  exact ⟨_, hβ, fun h => (Ordinal.le_iSup (fun s : ↥(S ∩ Iio ω₁) => (s : Ordinal) + 1)
    ⟨_, h, hβ⟩).not_gt (Order.lt_add_one_iff.2 le_rfl)⟩

/-- If `X` and its dual are separable, the Szlenk iterates of a weak-* compact set become empty
at a countable ordinal. -/
theorem exists_lt_omega_one_iterate_eq_empty [TopologicalSpace.SeparableSpace X]
    [TopologicalSpace.SeparableSpace (StrongDual ℝ X)]
    {ε : ℝ} (hε : 0 < ε) {A : Set (WeakDual ℝ X)} (hA : IsCompact A) :
    ∃ β < ω₁, iterate ε A β = ∅ := by
  have : CompactSpace A := isCompact_iff_compactSpace.mp hA
  have : TopologicalSpace.MetrizableSpace A := WeakDual.metrizable_of_isCompact ℝ X A hA
  let := TopologicalSpace.metrizableSpaceMetric A
  have : SecondCountableTopology A := inferInstance
  have hcl : ∀ α, IsClosed (iterate ε A α) := isClosed_iterate hA.isClosed
  obtain ⟨β, hβ, hβS⟩ := (TopologicalSpace.countable_setOf_nonempty_diff_succ
    (s := fun α => ((↑) : A → WeakDual ℝ X) ⁻¹' iterate ε A α)
    (fun _ _ h => preimage_mono (iterate_antitone ε A h))
    fun α => (hcl α).preimage continuous_subtype_val).exists_lt_omega_one_notMem
  refine ⟨β, hβ, not_nonempty_iff_eq_empty.1 fun hne => hβS ?_⟩
  obtain ⟨x, hx, hxd⟩ := exists_mem_notMem_derivation hε
    (hA.of_isClosed_subset (hcl β) (iterate_subset β)) hne
  exact ⟨⟨x, iterate_subset β hx⟩, hx, by simpa [Order.succ_eq_add_one] using hxd⟩


/-! ### Monotonicity under isomorphic embeddings -/

section Embedding

universe u

variable {X Y : Type u} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]


/-- If `f` is continuous on a compact set `K` with values in a Hausdorff space and an open set
`V` contains the fibre `K ∩ f ⁻¹' {b}`, then the complement of `f '' (K \ V)` is a neighbourhood
of `b`: the points of `K` that `f` maps close to `b` lie in `V`. -/
theorem _root_.IsCompact.compl_image_diff_mem_nhds {α β : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [T2Space β] {f : α → β} {K V : Set α} {b : β} (hK : IsCompact K)
    (hf : ContinuousOn f K) (hV : IsOpen V) (hKV : K ∩ f ⁻¹' {b} ⊆ V) :
    (f '' (K \ V))ᶜ ∈ 𝓝 b := by
  have hC : IsCompact (f '' (K \ V)) := (hK.diff hV).image_of_continuousOn (hf.mono sdiff_subset)
  refine hC.isClosed.isOpen_compl.mem_nhds ?_
  rintro ⟨x, ⟨hxK, hxV⟩, hxb⟩
  exact hxV (hKV ⟨hxK, hxb⟩)

/-- A continuous map into a `T1` space commutes, up to inclusion, with directed intersections of
compact sets: a point in the image of each `K i` is the image of a point in all of them. -/
theorem _root_.IsCompact.iInter_image_subset_image_iInter {α β ι : Type*} [TopologicalSpace α]
    [T2Space α] [TopologicalSpace β] [T1Space β] [Nonempty ι] {f : α → β} (hf : Continuous f)
    {K : ι → Set α} (hK : ∀ i, IsCompact (K i)) (hd : Directed (· ⊇ ·) K) :
    ⋂ i, f '' K i ⊆ f '' ⋂ i, K i := by
  intro e he
  have hc (i : ι) : IsCompact (K i ∩ f ⁻¹' {e}) :=
    (hK i).inter_right (isClosed_singleton.preimage hf)
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed _
    (fun i j => let ⟨k, hik, hjk⟩ := hd i j
      ⟨k, inter_subset_inter_left _ hik, inter_subset_inter_left _ hjk⟩)
    (fun i => let ⟨x, hx, hxe⟩ := mem_iInter.1 he i; ⟨x, hx, hxe⟩) hc fun i => (hc i).isClosed
  exact ⟨x, mem_iInter.2 fun i => (mem_iInter.1 hx i).1,
    (mem_iInter.1 hx (Classical.arbitrary ι)).2⟩

/-- If `e` is not the image under a continuous `M`-Lipschitz map `R` (in the dual norms) of a
point of `derivation δ K`, `K` compact, then near `e` all points of `R '' K` are images of points
of `K` that `R` maps within norm distance `M * δ` of `e`. -/
theorem exists_mem_nhds_norm_sub_le_of_notMem_image_derivation
    {R : WeakDual ℝ Y → WeakDual ℝ X} (hR : Continuous R) {M : ℝ} (hM : 0 ≤ M)
    (hRM : ∀ y z, ‖toStrongDual (R y) - toStrongDual (R z)‖ ≤
      M * ‖toStrongDual y - toStrongDual z‖)
    {δ : ℝ} {K : Set (WeakDual ℝ Y)} (hK : IsCompact K) {e : WeakDual ℝ X}
    (he : e ∉ R '' derivation δ K) :
    ∃ W ∈ 𝓝 e, ∀ y ∈ K, R y ∈ W → ‖toStrongDual (R y) - toStrongDual e‖ ≤ M * δ := by
  -- the fibre of `e` in `K` misses the derivation, so each of its points has a small neighbourhood
  have key (x : WeakDual ℝ Y) (hx : x ∈ K ∩ R ⁻¹' {e}) :=
    exists_isOpen_forall_norm_sub_le_of_notMem_derivation hx.1 fun h ↦ he ⟨x, h, hx.2⟩
  choose! O hOo hxO hOs using key
  -- the points of `K` that `R` maps close to `e` lie in the union of these neighbourhoods
  refine ⟨_, hK.compl_image_diff_mem_nhds hR.continuousOn (isOpen_biUnion hOo)
    fun x hx ↦ mem_biUnion hx (hxO x hx), fun y hyK hyW ↦ ?_⟩
  obtain ⟨x, hx, hyO⟩ := mem_iUnion₂.1 (not_not.1 fun h ↦ hyW ⟨y, ⟨hyK, h⟩, rfl⟩)
  calc ‖toStrongDual (R y) - toStrongDual e‖
      = ‖toStrongDual (R y) - toStrongDual (R x)‖ := by rw [(hx.2 : R x = e)]
    _ ≤ M * ‖toStrongDual y - toStrongDual x‖ := hRM y x
    _ ≤ M * δ := by gcongr; exact hOs x hx y ⟨hyK, hyO⟩ x ⟨hx.1, hxO x hx⟩

/-- One step: the derivation of the image of a compact set under a continuous `M`-Lipschitz map
(in the dual norms) is contained in the image of a derivation with parameter `ε / (2 * M)`. -/
theorem derivation_image_subset {R : WeakDual ℝ Y → WeakDual ℝ X} (hR : Continuous R)
    {M : ℝ} (hM : 0 < M)
    (hRM : ∀ y z, ‖toStrongDual (R y) - toStrongDual (R z)‖ ≤
      M * ‖toStrongDual y - toStrongDual z‖)
    {ε : ℝ} {K : Set (WeakDual ℝ Y)} (hK : IsCompact K) :
    derivation ε (R '' K) ⊆ R '' derivation (ε / (2 * M)) K := by
  intro e he
  by_contra hno
  obtain ⟨W, hW, hWs⟩ := exists_mem_nhds_norm_sub_le_of_notMem_image_derivation hR hM.le hRM hK hno
  refine notMem_derivation_of_forall_norm_sub_le_half (c := e) hW ?_ he
  rintro _ ⟨⟨y, hyK, rfl⟩, hyW⟩
  calc ‖toStrongDual (R y) - toStrongDual e‖ ≤ M * (ε / (2 * M)) := hWs y hyK hyW
    _ = ε / 2 := by field_simp

/-- Transfinite version of `derivation_image_subset`. -/
theorem iterate_image_subset {R : WeakDual ℝ Y → WeakDual ℝ X} (hR : Continuous R)
    {M : ℝ} (hM : 0 < M)
    (hRM : ∀ y z, ‖toStrongDual (R y) - toStrongDual (R z)‖ ≤
      M * ‖toStrongDual y - toStrongDual z‖)
    {ε : ℝ} {K : Set (WeakDual ℝ Y)} (hK : IsCompact K) (a : Ordinal) :
    iterate ε (R '' K) a ⊆ R '' iterate (ε / (2 * M)) K a := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iterate_succ, iterate_succ]
    exact ((derivation ε).monotone ih).trans
      (derivation_image_subset hR hM hRM (isCompact_iterate hK a))
  | limit a ha ih =>
    have : Nonempty (Iio a) := ⟨⟨0, ha.bot_lt⟩⟩
    rw [iterate_limit ha, iterate_limit ha]
    exact (iInter_mono fun b : Iio a => ih b b.2).trans (IsCompact.iInter_image_subset_image_iInter
      hR (fun b => isCompact_iterate hK b)
      ((iterate_antitone _ _).comp_monotone (Subtype.mono_coe _)).directed_ge)

/-- Restriction of functionals along a continuous linear map `T : X →L[ℝ] Y`, as a map of weak-*
duals (the adjoint `T*`). -/
noncomputable def restrict (T : X →L[ℝ] Y) (u : WeakDual ℝ Y) : WeakDual ℝ X :=
  StrongDual.toWeakDual ((toStrongDual u).comp T)

@[simp] theorem restrict_apply (T : X →L[ℝ] Y) (u : WeakDual ℝ Y) (x : X) :
    restrict T u x = u (T x) := rfl

theorem toStrongDual_restrict (T : X →L[ℝ] Y) (u : WeakDual ℝ Y) :
    toStrongDual (restrict T u) = (toStrongDual u).comp T := rfl

theorem continuous_restrict (T : X →L[ℝ] Y) : Continuous (restrict T) :=
  WeakDual.continuous_of_continuous_eval fun x => WeakDual.eval_continuous (T x)

theorem norm_restrict_sub_le (T : X →L[ℝ] Y) {M : ℝ} (hTM : ‖T‖ ≤ M) (u v : WeakDual ℝ Y) :
    ‖toStrongDual (restrict T u) - toStrongDual (restrict T v)‖ ≤
      M * ‖toStrongDual u - toStrongDual v‖ := by
  rw [toStrongDual_restrict, toStrongDual_restrict, ← ContinuousLinearMap.sub_comp, mul_comm]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (by gcongr)

/-- A continuous linear map bounded below, `c * ‖x‖ ≤ ‖T x‖` with `0 < c`, is injective. -/
theorem _root_.ContinuousLinearMap.injective_of_mul_norm_le (T : X →L[ℝ] Y) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) : Function.Injective T := by
  intro x y hxy
  have h0 : c * ‖x - y‖ ≤ 0 := by simpa [map_sub, hxy] using hT (x - y)
  have : ‖x - y‖ = 0 := le_antisymm (by nlinarith [norm_nonneg (x - y)]) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

/-- If `c * ‖x‖ ≤ ‖T x‖`, a functional of norm `≤ r` on `X` is bounded by `r / c` times `‖T x‖`. -/
theorem _root_.ContinuousLinearMap.norm_apply_le_div_mul_of_mul_norm_le (T : X →L[ℝ] Y) {c : ℝ}
    (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) {r : ℝ} (hr : 0 ≤ r) {f : StrongDual ℝ X}
    (hf : ‖f‖ ≤ r) (x : X) : ‖f x‖ ≤ r / c * ‖T x‖ := by
  rw [div_mul_eq_mul_div, le_div_iff₀ hc]
  calc ‖f x‖ * c ≤ (r * ‖x‖) * c := by
        gcongr
        exact (f.le_opNorm x).trans (by gcongr)
    _ = r * (c * ‖x‖) := by ring
    _ ≤ r * ‖T x‖ := by gcongr; exact hT x

/-- **Hahn–Banach along an embedding**: if `c * ‖x‖ ≤ ‖T x‖`, every functional `f` of norm `≤ r`
on `X` is `g ∘ T` for a functional `g` of norm `≤ r / c` on `Y`. -/
theorem _root_.ContinuousLinearMap.exists_comp_eq_of_mul_norm_le (T : X →L[ℝ] Y) {c : ℝ}
    (hc : 0 < c) (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) {r : ℝ} (hr : 0 ≤ r) {f : StrongDual ℝ X}
    (hf : ‖f‖ ≤ r) : ∃ g : StrongDual ℝ Y, ‖g‖ ≤ r / c ∧ g.comp T = f := by
  set e := LinearEquiv.ofInjective (T : X →ₗ[ℝ] Y) (T.injective_of_mul_norm_le hc hT)
  set g₀ : LinearMap.range (T : X →ₗ[ℝ] Y) →ₗ[ℝ] ℝ := (f : X →ₗ[ℝ] ℝ) ∘ₗ e.symm.toLinearMap
  have he : ∀ x, ((e x : LinearMap.range (T : X →ₗ[ℝ] Y)) : Y) = T x := fun _ ↦ rfl
  have hbound : ∀ y, ‖g₀ y‖ ≤ r / c * ‖y‖ := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    simpa [g₀, he] using T.norm_apply_le_div_mul_of_mul_norm_le hc hT hr hf x
  obtain ⟨g, hg, hnorm⟩ := exists_extension_norm_eq _ (g₀.mkContinuous (r / c) hbound)
  refine ⟨g, hnorm ▸ LinearMap.mkContinuous_norm_le g₀ (div_nonneg hr hc.le) hbound, ?_⟩
  ext x
  simpa [g₀, he] using hg (e x)

/-- Hahn–Banach: if `c * ‖x‖ ≤ ‖T x‖`, every functional of norm `≤ r` on `X` is the restriction
of a functional of norm `≤ r / c` on `Y`. -/
theorem closedBall_subset_image_restrict (T : X →L[ℝ] Y) {c : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) {r : ℝ} (hr : 0 ≤ r) :
    toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) r ⊆
      restrict T '' (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) (r / c)) := by
  intro w hw
  rw [mem_preimage, mem_closedBall_zero_iff] at hw
  obtain ⟨g, hg, hgT⟩ := T.exists_comp_eq_of_mul_norm_le hc hT hr hw
  refine ⟨StrongDual.toWeakDual g, ?_, WeakDual.toStrongDual.injective hgT⟩
  rwa [mem_preimage, mem_closedBall_zero_iff]

/-- **Monotonicity of Szlenk iterates under isomorphic embeddings.** If `c * ‖x‖ ≤ ‖T x‖` and
`‖T‖ ≤ M`, the iterates of the `r`-ball of `X*` are restrictions of iterates (with parameter
`ε / (2 * M)`) of the `r / c`-ball of `Y*`. -/
theorem iterate_closedBall_subset_image_restrict (T : X →L[ℝ] Y) {c M : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (hM : 0 < M) (hTM : ‖T‖ ≤ M) {r : ℝ} (hr : 0 ≤ r) (ε : ℝ)
    (a : Ordinal) :
    iterate ε (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) r) a ⊆
      restrict T '' iterate (ε / (2 * M))
        (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) (r / c)) a :=
  (iterate_mono (closedBall_subset_image_restrict T hc hT hr) a).trans
    (iterate_image_subset (continuous_restrict T) hM (norm_restrict_sub_le T hTM)
      (WeakDual.isCompact_closedBall _ _) a)

/-- If the iterates of a dual ball of `Y` vanish, so do those of `X` at the same ordinal,
for any isomorphic embedding `X → Y`. -/
theorem iterate_closedBall_eq_empty_of_embedding (T : X →L[ℝ] Y) {c M : ℝ} (hc : 0 < c)
    (hT : ∀ x, c * ‖x‖ ≤ ‖T x‖) (hM : 0 < M) (hTM : ‖T‖ ≤ M) {r : ℝ} (hr : 0 ≤ r) {ε : ℝ}
    {a : Ordinal}
    (h : iterate (ε / (2 * M))
      (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ Y) (r / c)) a = ∅) :
    iterate ε (toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) r) a = ∅ := by
  have := iterate_closedBall_subset_image_restrict T hc hT hM hTM hr ε a
  rw [h, image_empty] at this
  exact subset_empty_iff.1 this

end Embedding

end WeakDual.Szlenk
