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

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.RCLike.Lemmas

/-!
# A normed space with separable dual is separable

Let `𝕜` be `ℝ` or `ℂ`. If the (strong) dual of a normed space `X` over `𝕜` is separable, then so
is `X` (`NormedSpace.separableSpace_of_separableSpace_strongDual`). The proof is the classical one:
for a countable dense set of functionals `f` pick vectors `x_f` of norm less than one with
`‖f‖ / 2 ≤ ‖f x_f‖`; a functional of norm one vanishing on the closed span of the `x_f`
(Hahn–Banach on the quotient, `NormedSpace.exists_strongDual_norm_eq_one_of_notMem`) would be at
distance at least `1 / 4` from every `f`
(`ContinuousLinearMap.exists_norm_lt_one_and_opNorm_div_two_le`,
`ContinuousLinearMap.opNorm_le_three_mul_norm_sub_of_apply_eq_zero`).

`NormedSpace.separableSpace_strongDual_of_forall_tsum`: a dual in which every functional is an
absolutely summable combination of countably many functionals of norm at most one is separable.
-/

@[expose] public section

open Set TopologicalSpace

/- ### Almost norming vectors and functionals vanishing at them -/

namespace ContinuousLinearMap

/-- Every continuous linear map `f` on a normed space over a densely normed field has a vector `x`
with `‖x‖ < 1` and `‖f‖ / 2 ≤ ‖f x‖`. -/
theorem exists_norm_lt_one_and_opNorm_div_two_le {𝕜 E F : Type*} [DenselyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    (f : E →L[𝕜] F) : ∃ x : E, ‖x‖ < 1 ∧ ‖f‖ / 2 ≤ ‖f x‖ := by
  rcases eq_or_ne f 0 with rfl | hf
  · exact ⟨0, by simp, by simp⟩
  obtain ⟨x, hx1, hx2⟩ := f.exists_lt_apply_of_lt_opNorm (r := ‖f‖ / 2)
    (by linarith [norm_pos_iff.2 hf])
  exact ⟨x, hx1, hx2.le⟩

/-- If `g` vanishes at a vector `x` with `‖x‖ ≤ 1` at which `‖f‖ / 2 ≤ ‖f x‖`, then `f` is far
from `g`: `‖g‖ ≤ 3 ‖f - g‖`. -/
theorem opNorm_le_three_mul_norm_sub_of_apply_eq_zero {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    {f g : E →L[𝕜] F} {x : E} (hx : ‖x‖ ≤ 1) (hgx : g x = 0) (hfx : ‖f‖ / 2 ≤ ‖f x‖) :
    ‖g‖ ≤ 3 * ‖f - g‖ := by
  have h1 : ‖f x‖ ≤ ‖f - g‖ :=
    calc ‖f x‖ = ‖(f - g) x‖ := by simp [hgx]
      _ ≤ ‖f - g‖ * ‖x‖ := (f - g).le_opNorm x
      _ ≤ ‖f - g‖ := mul_le_of_le_one_right (norm_nonneg _) hx
  have h2 := norm_sub_norm_le g f
  rw [norm_sub_rev] at h2
  linarith

end ContinuousLinearMap

/- ### Separability -/

namespace NormedSpace

variable {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- Hahn–Banach for a closed subspace: a point outside a closed subspace `Y` is detected by a
functional of norm one vanishing on `Y`. -/
theorem exists_strongDual_norm_eq_one_of_notMem {Y : Submodule 𝕜 X}
    (hY : IsClosed (Y : Set X)) {x : X} (hx : x ∉ Y) :
    ∃ g : StrongDual 𝕜 X, ‖g‖ = 1 ∧ g x ≠ 0 ∧ ∀ y ∈ Y, g y = 0 := by
  have : IsClosed (Y.toAddSubgroup : Set X) := hY
  have hq : ‖Y.mkQL x‖ ≠ 0 := (QuotientAddGroup.norm_mk_eq_zero (S := Y.toAddSubgroup)).not.2 hx
  obtain ⟨f, hf1, hfx⟩ := exists_dual_vector 𝕜 (Y.mkQL x) hq
  set g : StrongDual 𝕜 X := f.comp Y.mkQL
  have hgx : g x ≠ 0 := by
    simp only [g, ContinuousLinearMap.comp_apply, hfx, ne_eq, RCLike.ofReal_eq_zero,
      norm_eq_zero]
    exact fun h => hq (by rw [h, norm_zero])
  have hg0 : ∀ y ∈ Y, g y = 0 := fun y hy => by
    simp [g, Submodule.mkQL_apply, (Submodule.Quotient.mk_eq_zero Y).2 hy]
  have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.2 fun h => hgx (by rw [h]; rfl)
  refine ⟨(‖g‖⁻¹ : 𝕜) • g, ?_, ?_, ?_⟩
  · rw [norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm, inv_mul_cancel₀ hgn]
  · simpa [hgn] using hgx
  · intro y hy; simp [hg0 y hy]

variable (𝕜) in
/-- A normed space over `ℝ` or `ℂ` whose strong dual is separable is itself separable. -/
theorem separableSpace_of_separableSpace_strongDual [SeparableSpace (StrongDual 𝕜 X)] :
    SeparableSpace X := by
  obtain ⟨s, hsc, hsd⟩ := exists_countable_dense (StrongDual 𝕜 X)
  choose xs hxs1 hxs2 using fun f : StrongDual 𝕜 X ↦ f.exists_norm_lt_one_and_opNorm_div_two_le
  set Y : Submodule 𝕜 X := (Submodule.span 𝕜 (xs '' s)).topologicalClosure
  have hYsep : IsSeparable (Y : Set X) := (hsc.image xs).isSeparable.span.closure
  suffices hY : ∀ x, x ∈ Y from isSeparable_univ_iff.1 (hYsep.mono fun x _ => hY x)
  intro x
  by_contra hxY
  obtain ⟨g, hg1, -, hg0⟩ :=
    exists_strongDual_norm_eq_one_of_notMem (Submodule.isClosed_topologicalClosure _) hxY
  obtain ⟨f, hfs, hf⟩ := hsd.exists_dist_lt g (by norm_num : (0 : ℝ) < 1 / 4)
  have h := f.opNorm_le_three_mul_norm_sub_of_apply_eq_zero (hxs1 f).le
    (hg0 (xs f) (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨f, hfs, rfl⟩)))
    (hxs2 f)
  rw [hg1, ← dist_eq_norm, dist_comm] at h
  linarith

variable {ι : Type*}

/-- If every functional is an absolutely summable combination `∑ c k • δ k` of functionals of norm
at most one (pointwise), the closed span of the `δ k` is the whole dual. -/
theorem closure_span_eq_univ_of_forall_tsum (δ : ι → StrongDual 𝕜 X) (hδ : ∀ k, ‖δ k‖ ≤ 1)
    (hw : ∀ φ : StrongDual 𝕜 X, ∃ c : ι → 𝕜, Summable (fun k => ‖c k‖) ∧
      ∀ x, φ x = ∑' k, c k * δ k x) :
    closure (Submodule.span 𝕜 (range δ) : Set (StrongDual 𝕜 X)) = univ := by
  refine eq_univ_of_forall fun φ => ?_
  obtain ⟨c, hc, hφ⟩ := hw φ
  have hsum : Summable fun k => c k • δ k :=
    hc.of_norm_bounded fun k => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hδ k)
  have heq : ∑' k, c k • δ k = φ := by
    ext x
    have h1 := (ContinuousLinearMap.apply 𝕜 𝕜 x).map_tsum hsum
    simp only [ContinuousLinearMap.apply_apply] at h1
    rw [h1, hφ x]
    rfl
  rw [← heq]
  exact mem_closure_of_tendsto hsum.hasSum (Filter.Eventually.of_forall fun s =>
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))

/-- A dual in which every functional is an absolutely summable combination of countably many
functionals of norm at most one is separable. -/
theorem separableSpace_strongDual_of_forall_tsum [Countable ι] (δ : ι → StrongDual 𝕜 X)
    (hδ : ∀ k, ‖δ k‖ ≤ 1)
    (hw : ∀ φ : StrongDual 𝕜 X, ∃ c : ι → 𝕜, Summable (fun k => ‖c k‖) ∧
      ∀ x, φ x = ∑' k, c k * δ k x) :
    SeparableSpace (StrongDual 𝕜 X) := by
  rw [← isSeparable_univ_iff, ← closure_span_eq_univ_of_forall_tsum δ hδ hw]
  exact (countable_range δ).isSeparable.span.closure

end NormedSpace
