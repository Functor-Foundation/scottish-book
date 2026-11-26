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

public import FormalConjecturesForMathlib.Analysis.Normed.Module.Szlenk
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.UrysohnsLemma

/-!
# Szlenk iterates of the dual ball of `C(K, ℝ)`

For a compact Hausdorff space `K`, the Dirac functionals `WeakDual.Szlenk.dirac k : f ↦ f k` form a
weak-* continuous family in the dual unit ball of `C(K, ℝ)`, and distinct ones are at norm distance
at least `2` (Urysohn). Hence the Cantor–Bendixson derivatives of `K` map into the Szlenk iterates:
`dirac '' (sᵈ[a]) ⊆ pointIterate ε (unit ball) a` for every `ε < 2`
(`image_dirac_iteratedDerivedSet_subset_pointIterate`). Informally, the Szlenk index of `C(K, ℝ)`
is at least the Cantor–Bendixson rank of `K` (no index is defined here; the statements are about
the iterates).
-/

@[expose] public section

open Topology Set Filter Ordinal CantorBendixson

namespace WeakDual.Szlenk


universe u

variable {K : Type u} [TopologicalSpace K]

/-- The Dirac functional `f ↦ f k` on `C(K, ℝ)`, as an element of the weak-* dual. -/
noncomputable def dirac (k : K) : WeakDual ℝ C(K, ℝ) :=
  StrongDual.toWeakDual (ContinuousMap.evalCLM ℝ k)

@[simp] theorem dirac_apply (k : K) (f : C(K, ℝ)) : dirac k f = f k := rfl

theorem continuous_dirac : Continuous (dirac : K → WeakDual ℝ C(K, ℝ)) :=
  WeakDual.continuous_of_continuous_eval fun f => f.continuous

theorem norm_dirac_le [CompactSpace K] (k : K) : ‖toStrongDual (dirac k)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    simpa using f.norm_coe_le_norm k

/-- Distinct Dirac functionals are at norm distance at least `2`. -/
theorem two_le_norm_dirac_sub_dirac [CompactSpace K] [T2Space K] {k l : K} (h : k ≠ l) :
    2 ≤ ‖toStrongDual (dirac k) - toStrongDual (dirac l)‖ := by
  obtain ⟨f, hfl, hfk, hf⟩ := exists_continuous_zero_one_of_isClosed isClosed_singleton
    isClosed_singleton (disjoint_singleton.2 h.symm)
  set g : C(K, ℝ) := (2 : ℝ) • f - 1
  have hg : ‖g‖ ≤ 1 := by
    refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
    obtain ⟨h0, h1⟩ := hf x
    simp only [g, ContinuousMap.sub_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
      Real.norm_eq_abs, abs_le, _root_.smul_eq_mul]
    constructor <;> linarith
  have hval : (toStrongDual (dirac k) - toStrongDual (dirac l)) g = 2 := by
    have h1 : f k = 1 := hfk rfl
    have h0 : f l = 0 := hfl rfl
    simp [g, h1, h0]
  calc (2 : ℝ) = ‖(toStrongDual (dirac k) - toStrongDual (dirac l)) g‖ := by
        rw [hval]; norm_num
    _ ≤ ‖toStrongDual (dirac k) - toStrongDual (dirac l)‖ * ‖g‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖toStrongDual (dirac k) - toStrongDual (dirac l)‖ :=
        mul_le_of_le_one_right (by positivity) hg

/-- The Dirac functionals at the points of the `a`-th Cantor–Bendixson derivative of `s ⊆ K`
lie in the `a`-th point Szlenk iterate (for any `ε < 2`) of the unit ball of `C(K, ℝ)*`. -/
theorem image_dirac_iteratedDerivedSet_subset_pointIterate [CompactSpace K] [T2Space K] {ε : ℝ}
    (hε : ε < 2) (s : Set K) (a : Ordinal) :
    dirac '' (sᵈ[a]) ⊆
      pointIterate ε (dualBall C(K, ℝ)) a := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    rintro _ ⟨k, -, rfl⟩
    simpa using norm_dirac_le k
  | add_one a ih =>
    rintro _ ⟨k, hk, rfl⟩
    rw [iteratedDerivedSet_succ, relDerivedSet_apply] at hk
    rw [pointIterate_succ]
    refine ⟨ih ⟨k, hk.2, rfl⟩, fun W hW => ?_⟩
    obtain ⟨l, ⟨hlW, hls⟩, hlk⟩ :=
      accPt_iff_nhds.1 hk.1 _ (continuous_dirac.continuousAt.preimage_mem_nhds hW)
    exact ⟨dirac l, ⟨ih ⟨l, hls, rfl⟩, hlW⟩,
      hε.trans_le (two_le_norm_dirac_sub_dirac hlk)⟩
  | limit a ha ih =>
    rintro _ ⟨k, hk, rfl⟩
    rw [iteratedDerivedSet_limit ha] at hk
    rw [pointIterate_limit ha]
    exact mem_iInter.2 fun b => ih b b.2 ⟨k, mem_iInter.1 hk b, rfl⟩

/-- Diameter form of `image_dirac_iteratedDerivedSet_subset_pointIterate`. -/
theorem image_dirac_iteratedDerivedSet_subset_iterate [CompactSpace K] [T2Space K] {ε : ℝ}
    (hε : ε < 2) (s : Set K) (a : Ordinal) :
    dirac '' (sᵈ[a]) ⊆
      iterate ε (dualBall C(K, ℝ)) a :=
  (image_dirac_iteratedDerivedSet_subset_pointIterate hε s a).trans
    (pointIterate_subset_iterate subset_rfl a)

/-- If the `a`-th Cantor–Bendixson derivative of `K` is nonempty, so is the `a`-th Szlenk
iterate of the unit ball of `C(K, ℝ)*` for every `ε < 2`. -/
theorem iterate_closedBall_nonempty_of_iteratedDerivedSet [CompactSpace K] [T2Space K] {ε : ℝ}
    (hε : ε < 2) {a : Ordinal} (h : ((univ : Set K)ᵈ[a]).Nonempty) :
    (iterate ε (dualBall C(K, ℝ)) a).Nonempty :=
  (h.image dirac).mono (image_dirac_iteratedDerivedSet_subset_iterate hε univ a)

end WeakDual.Szlenk
