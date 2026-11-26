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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Topology.MetricSpace.Bounded
public import Mathlib.Data.Real.Pointwise

/-!
# Factor projections of a bounded metric space commute

This file formalizes Section 4 of A. Lytchak, *A question of Ulam and a theorem of de Rham*
(arXiv:2610.00200, 2026).

* `AddMonoidHom.commute_of_isLProjection`: two `L`-projections on an additive group with a
  "norm" commute (Lytchak, Lemma 4.1; Cunningham). Only the triangle inequality, symmetry and
  definiteness of the norm are used.
* `Metric.L2Splitting.fst_comp_fst_comm`: in a bounded metric space, the factor projections of
  any two `ℓ²`-splittings at the same base point commute (Lytchak, Proposition 4.2). The norm is
  the oscillation `sup f - inf f` on the span of the squared-distance kernels, for which every
  pull-back by a factor projection is an `L`-projection.
-/

@[expose] public section

/-! ### `L`-projections commute -/

namespace AddMonoidHom

variable {E : Type*} [AddCommGroup E]

/-- `P` is an `L`-projection for `N`: an idempotent with `N v = N (P v) + N (v - P v)`. -/
def IsLProjection (N : E → ℝ) (P : E →+ E) : Prop :=
  (∀ v, P (P v) = P v) ∧ ∀ v, N v = N (P v) + N (v - P v)

/-- The complementary projection `v ↦ v - P v`. -/
def complProj (P : E →+ E) : E →+ E := AddMonoidHom.id E - P

@[simp] lemma complProj_apply (P : E →+ E) (v : E) : complProj P v = v - P v := rfl

variable {N : E → ℝ}

lemma IsLProjection.compl {P : E →+ E} (hP : IsLProjection N P) : IsLProjection N (complProj P) :=
  ⟨fun v ↦ by simp [hP.1 v], fun v ↦ by simp [hP.2 v, add_comm]⟩

/-- An `L`-projection `Q` maps the image of an `L`-projection `P` into itself (the main step of
Lytchak's proof of Lemma 4.1). -/
lemma IsLProjection.apply_mem_range (htri : ∀ u v, N (u + v) ≤ N u + N v)
    (hneg : ∀ v, N (-v) = N v) (hdef : ∀ v, N v = 0 → v = 0) {P Q : E →+ E}
    (hP : IsLProjection N P) (hQ : IsLProjection N Q) {v : E} (hv : P v = v) :
    P (Q v) = Q v := by
  have h0 : N 0 = 0 := by have := hP.2 0; simp at this; linarith
  set w := Q v - P (Q v) with hw
  have key : (v - Q v) - P (v - Q v) = -w := by
    rw [map_sub, hv, hw]; abel
  have h1 := hQ.2 v
  have h2 := hP.2 (Q v)
  have h3 := hP.2 (v - Q v)
  rw [key, hneg] at h3
  have h4 := htri (P (Q v)) (P (v - Q v))
  have h5 : P (Q v) + P (v - Q v) = v := by rw [← map_add, add_sub_cancel, hv]
  rw [h5] at h4
  have hnn : 0 ≤ N w := by
    have := htri w (-w); rw [add_neg_cancel, h0, hneg] at this; linarith
  have : N w = 0 := by linarith
  have := hdef w this
  rw [hw, sub_eq_zero] at this
  exact this.symm

/-- Two `L`-projections commute (Lytchak, Lemma 4.1; Cunningham 1960). The completeness of the
space is not used. -/
theorem commute_of_isLProjection (htri : ∀ u v, N (u + v) ≤ N u + N v)
    (hneg : ∀ v, N (-v) = N v) (hdef : ∀ v, N v = 0 → v = 0) {P Q : E →+ E}
    (hP : IsLProjection N P) (hQ : IsLProjection N Q) (v : E) : P (Q v) = Q (P v) := by
  -- `Q` preserves the image of `P`
  have h1 : P (Q (P v)) = Q (P v) := hP.apply_mem_range htri hneg hdef hQ (hP.1 v)
  -- `Q` preserves the kernel of `P`
  have h2 : P (Q (v - P v)) = 0 := by
    have hc : complProj P (v - P v) = v - P v := by simp [hP.1 v]
    have := hP.compl.apply_mem_range htri hneg hdef hQ hc
    simp only [complProj_apply] at this
    exact sub_eq_self.mp this
  have hv : v = P v + (v - P v) := by abel
  conv_lhs => rw [hv, map_add, map_add, h1, h2, add_zero]

end AddMonoidHom

/-! ### The oscillation norm -/

namespace Metric

variable {X : Type*} [MetricSpace X]

/-- The oscillation `sup f - inf f` of a real function. -/
noncomputable def oscillation (f : X → ℝ) : ℝ := (⨆ z, f z) - ⨅ z, f z

/-- `|k x z| ≤ d(o, x) d(o, z)` (Lytchak, (3.2)). -/
lemma abs_sqDistKernel_le (o x z : X) : |sqDistKernel o x z| ≤ dist o x * dist o z := by
  have h1 : dist o z ≤ dist o x + dist x z := dist_triangle o x z
  have h2 : dist o x ≤ dist o z + dist x z := by
    have := dist_triangle o z x; rwa [dist_comm z x] at this
  have h3 : dist x z ≤ dist o x + dist o z := by
    have := dist_triangle x o z; rwa [dist_comm x o] at this
  have hc := dist_nonneg (x := x) (y := z)
  rw [abs_le, sqDistKernel]
  constructor
  · have ha := dist_nonneg (x := o) (y := x)
    have hb := dist_nonneg (x := o) (y := z)
    nlinarith [mul_nonneg (sub_nonneg.mpr h3) (add_nonneg (add_nonneg ha hb) hc)]
  · have e1 : 0 ≤ dist x z - dist o x + dist o z := by linarith
    have e2 : 0 ≤ dist x z + dist o x - dist o z := by linarith
    nlinarith [mul_nonneg e1 e2]

variable {o : X}

/-- In a bounded space every function in the span of the kernels is bounded. -/
lemma exists_abs_le_of_mem_span (hX : Bornology.IsBounded (Set.univ : Set X)) {f : X → ℝ}
    (hf : f ∈ sqDistKernelSpan o) : ∃ C, ∀ z, |f z| ≤ C := by
  obtain ⟨D, hD⟩ := (Metric.isBounded_iff_subset_closedBall o).mp hX
  have hD' : ∀ z, dist o z ≤ D := fun z ↦ by
    have := hD (Set.mem_univ z); rw [mem_closedBall, dist_comm] at this; exact this
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    refine ⟨dist o x * D, fun z ↦ (abs_sqDistKernel_le o x z).trans ?_⟩
    exact mul_le_mul_of_nonneg_left (hD' z) dist_nonneg
  | zero => exact ⟨0, fun z ↦ by simp⟩
  | add f g _ _ hf hg =>
    obtain ⟨C, hC⟩ := hf; obtain ⟨C', hC'⟩ := hg
    exact ⟨C + C', fun z ↦ (abs_add_le _ _).trans (add_le_add (hC z) (hC' z))⟩
  | smul c f _ hf =>
    obtain ⟨C, hC⟩ := hf
    refine ⟨|c| * C, fun z ↦ ?_⟩
    rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left (hC z) (abs_nonneg c)

section Osc

variable {f g : X → ℝ}

omit [MetricSpace X] in
lemma iSup_neg_eq (f : X → ℝ) : (⨆ z, -f z) = -⨅ z, f z := by
  have := Real.mul_iInf_of_nonpos (r := -1) (by norm_num) f
  simp only [neg_one_mul] at this; exact this.symm

omit [MetricSpace X] in
lemma iInf_neg_eq (f : X → ℝ) : (⨅ z, -f z) = -⨆ z, f z := by
  have := Real.mul_iSup_of_nonpos (r := -1) (by norm_num) f
  simp only [neg_one_mul] at this; exact this.symm

omit [MetricSpace X] in
lemma bddAbove_of_abs_le {C : ℝ} (h : ∀ z, |f z| ≤ C) : BddAbove (Set.range f) :=
  ⟨C, by rintro _ ⟨z, rfl⟩; exact (le_abs_self _).trans (h z)⟩

omit [MetricSpace X] in
lemma bddBelow_of_abs_le {C : ℝ} (h : ∀ z, |f z| ≤ C) : BddBelow (Set.range f) :=
  ⟨-C, by rintro _ ⟨z, rfl⟩; exact (neg_le.mp ((neg_le_abs _).trans (h z)))⟩

omit [MetricSpace X] in
lemma oscillation_add_le [Nonempty X] {C C' : ℝ} (hf : ∀ z, |f z| ≤ C) (hg : ∀ z, |g z| ≤ C') :
    oscillation (f + g) ≤ oscillation f + oscillation g := by
  have hsup : (⨆ z, (f + g) z) ≤ (⨆ z, f z) + ⨆ z, g z :=
    ciSup_le fun z ↦ add_le_add (le_ciSup (bddAbove_of_abs_le hf) z)
      (le_ciSup (bddAbove_of_abs_le hg) z)
  have hinf : (⨅ z, f z) + (⨅ z, g z) ≤ ⨅ z, (f + g) z :=
    le_ciInf fun z ↦ add_le_add (ciInf_le (bddBelow_of_abs_le hf) z)
      (ciInf_le (bddBelow_of_abs_le hg) z)
  unfold oscillation; linarith

omit [MetricSpace X] in
lemma oscillation_neg : oscillation (-f) = oscillation f := by
  unfold oscillation
  simp only [Pi.neg_apply]
  rw [iSup_neg_eq, iInf_neg_eq]
  ring

omit [MetricSpace X] in
lemma eq_of_oscillation_eq_zero {C : ℝ} (hf : ∀ z, |f z| ≤ C)
    (h : oscillation f = 0) (z w : X) : f z = f w := by
  have h1 := le_ciSup (bddAbove_of_abs_le hf) z
  have h2 := ciInf_le (bddBelow_of_abs_le hf) w
  have h3 := le_ciSup (bddAbove_of_abs_le hf) w
  have h4 := ciInf_le (bddBelow_of_abs_le hf) z
  unfold oscillation at h
  linarith

/-- The supremum of `(a, b) ↦ g a + h b` over independent coordinates is the sum of suprema. -/
lemma iSup_eq_add_of_split [Nonempty X] {g h : X → ℝ} {C C' : ℝ} (hg : ∀ z, |g z| ≤ C)
    (hh : ∀ z, |h z| ≤ C') (s : L2Splitting X o) (hf : ∀ z, f z = g (s.fst z) + h (s.snd z))
    (hg' : ∀ z, g z = g (s.fst z)) (hh' : ∀ z, h z = h (s.snd z)) :
    (⨆ z, f z) = (⨆ z, g z) + ⨆ z, h z := by
  have hfb : ∀ z, |f z| ≤ C + C' := fun z ↦ by
    rw [hf]; exact (abs_add_le _ _).trans (add_le_add (hg _) (hh _))
  apply le_antisymm
  · refine ciSup_le fun z ↦ ?_
    rw [hf]
    exact add_le_add (le_ciSup (bddAbove_of_abs_le hg) _) (le_ciSup (bddAbove_of_abs_le hh) _)
  · have : ∀ a b, g a + h b ≤ ⨆ z, f z := fun a b ↦ by
      have := le_ciSup (bddAbove_of_abs_le hfb) (s.point a b)
      rwa [hf, s.fst_point, s.snd_point, ← hg', ← hh'] at this
    have : ∀ a, g a + ⨆ z, h z ≤ ⨆ z, f z := fun a ↦ by
      rw [← le_sub_iff_add_le']
      exact ciSup_le fun b ↦ by linarith [this a b]
    rw [← le_sub_iff_add_le]
    exact ciSup_le fun a ↦ by linarith [this a]

lemma iInf_eq_add_of_split [Nonempty X] {g h : X → ℝ} {C C' : ℝ} (hg : ∀ z, |g z| ≤ C)
    (hh : ∀ z, |h z| ≤ C') (s : L2Splitting X o) (hf : ∀ z, f z = g (s.fst z) + h (s.snd z))
    (hg' : ∀ z, g z = g (s.fst z)) (hh' : ∀ z, h z = h (s.snd z)) :
    (⨅ z, f z) = (⨅ z, g z) + ⨅ z, h z := by
  have := iSup_eq_add_of_split (f := -f) (g := -g) (h := -h) (by simpa using hg)
    (by simpa using hh) s (fun z ↦ by simp [hf z]; ring) (fun z ↦ by simp [← hg' z])
    (fun z ↦ by simp [← hh' z])
  simp only [Pi.neg_apply, iSup_neg_eq] at this
  linarith

end Osc

namespace L2Splitting

variable (hX : Bornology.IsBounded (Set.univ : Set X))
include hX

/-- The oscillation norm on `V`. -/
noncomputable def oscNorm (_hX : Bornology.IsBounded (Set.univ : Set X)) (o : X)
    (f : sqDistKernelSpan o) : ℝ :=
  oscillation (f : X → ℝ)

/-- The pull-back by a factor projection is an `L`-projection for the oscillation norm
(Lytchak, proof of Proposition 4.2). -/
lemma isLProjection_pullback (s : L2Splitting X o) :
    AddMonoidHom.IsLProjection (oscNorm hX o) s.pullback.toAddMonoidHom := by
  have : Nonempty X := ⟨o⟩
  refine ⟨fun v ↦ s.pullback_pullback v, fun v ↦ ?_⟩
  simp only [LinearMap.toAddMonoidHom_coe]
  rw [s.sub_pullback]
  obtain ⟨C, hC⟩ := exists_abs_le_of_mem_span hX (s.pullback v).2
  obtain ⟨C', hC'⟩ := exists_abs_le_of_mem_span hX (s.swap.pullback v).2
  have hf : ∀ z, (v : X → ℝ) z = (s.pullback v : X → ℝ) (s.fst z) +
      (s.swap.pullback v : X → ℝ) (s.snd z) := fun z ↦ by
    simp [s.fst_fst, s.snd_snd, s.eq_comp_fst_add_comp_snd v.2 z]
  have hg' : ∀ z, (s.pullback v : X → ℝ) z = (s.pullback v : X → ℝ) (s.fst z) := fun z ↦ by
    simp [s.fst_fst]
  have hh' : ∀ z, (s.swap.pullback v : X → ℝ) z = (s.swap.pullback v : X → ℝ) (s.snd z) :=
    fun z ↦ by simp [s.snd_snd]
  unfold oscNorm oscillation
  rw [iSup_eq_add_of_split hC hC' s hf hg' hh', iInf_eq_add_of_split hC hC' s hf hg' hh']
  ring

/-- In a bounded metric space, the factor projections of two `ℓ²`-splittings at the same base
point commute (Lytchak, Proposition 4.2 and Subsection 3.3). -/
theorem fst_comp_fst_comm (s t : L2Splitting X o) (z : X) :
    s.fst (t.fst z) = t.fst (s.fst z) := by
  have : Nonempty X := ⟨o⟩
  have htri : ∀ u v : sqDistKernelSpan o, oscNorm hX o (u + v) ≤ oscNorm hX o u + oscNorm hX o v :=
    fun u v ↦ by
      obtain ⟨C, hC⟩ := exists_abs_le_of_mem_span hX u.2
      obtain ⟨C', hC'⟩ := exists_abs_le_of_mem_span hX v.2
      exact oscillation_add_le hC hC'
  have hneg : ∀ v : sqDistKernelSpan o, oscNorm hX o (-v) = oscNorm hX o v :=
    fun v ↦ oscillation_neg
  have hdef : ∀ v : sqDistKernelSpan o, oscNorm hX o v = 0 → v = 0 := fun v hv ↦ by
    obtain ⟨C, hC⟩ := exists_abs_le_of_mem_span hX v.2
    ext w
    have := eq_of_oscillation_eq_zero hC hv w o
    rw [apply_base_eq_zero o v.2] at this
    simpa using this
  have hcomm := fun v ↦ AddMonoidHom.commute_of_isLProjection htri hneg hdef
    (isLProjection_pullback hX s) (isLProjection_pullback hX t) v
  apply sqDistKernel_injective o
  ext x
  have := congrArg (fun v : sqDistKernelSpan o ↦ (v : X → ℝ) z)
    (hcomm ⟨sqDistKernel o x, Submodule.subset_span ⟨x, rfl⟩⟩)
  simp only [LinearMap.toAddMonoidHom_coe, pullback_apply] at this
  rw [sqDistKernel_comm o (s.fst (t.fst z)), sqDistKernel_comm o (t.fst (s.fst z))]
  exact this.symm

end L2Splitting

end Metric
