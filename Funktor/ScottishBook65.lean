/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«65»

/-!
# Scottish Book Problem 65: Mazur's counterexample

Proof of `ScottishBook65.scottish_book_65`, following Mazur's addendum. In `C([0,1], ℝ)` the set
`monotoneMaps` of nondecreasing functions is convex, contains `0`, is closed and has empty
interior (a small bump at `0` breaks monotonicity), hence is nowhere dense. Every polynomial is a
difference of two nondecreasing functions (`p = (p + M x) - M x` with `M ≥ sup |p'|`), and
polynomials are dense (Weierstrass), so `monotoneMaps - monotoneMaps` is dense and not nowhere
dense. Also the variants: the symmetric convex hull, closed `W`, and the positive answer in finite
dimension.
-/

namespace Funktor.ScottishBook65

open Set Pointwise unitInterval Polynomial

/-- Nondecreasing continuous functions on `[0,1]`. -/
def monotoneMaps : Set C(I, ℝ) := {f | Monotone f}

lemma convex_monotoneMaps : Convex ℝ monotoneMaps := by
  intro f hf g hg a b ha hb _ x y hxy
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  have := hf hxy; have := hg hxy
  gcongr

lemma zero_mem_monotoneMaps : (0 : C(I, ℝ)) ∈ monotoneMaps := fun _ _ _ ↦ le_rfl

lemma isClosed_monotoneMaps : IsClosed monotoneMaps := by
  have : monotoneMaps = ⋂ (x : I) (y : I) (_ : x ≤ y), {f : C(I, ℝ) | f x ≤ f y} := by
    ext f; simp only [Set.mem_iInter]; exact Iff.rfl
  rw [this]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_eval_const x) (continuous_eval_const y)

lemma interior_monotoneMaps : interior monotoneMaps = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro f hf
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior f hf
  obtain ⟨δ, hδ, hδf⟩ := Metric.continuousAt_iff.1 f.continuous.continuousAt (ε / 4)
    (by linarith)
  set t : ℝ := min (δ / 2) 1 with ht
  have ht0 : 0 < t := lt_min (by linarith) one_pos
  have ht1 : t ≤ 1 := min_le_right _ _
  have htδ : t < δ := (min_le_left _ _).trans_lt (by linarith)
  set tI : I := ⟨t, ht0.le, ht1⟩
  let ψ : C(I, ℝ) := ⟨fun x ↦ max 0 (1 - (x : ℝ) / t), by fun_prop⟩
  have hψ : ∀ x, ‖ψ x‖ ≤ 1 := by
    intro x
    have hx := x.2.1
    have : 0 ≤ (x : ℝ) / t := div_nonneg hx ht0.le
    simp only [ψ, ContinuousMap.coe_mk, Real.norm_eq_abs]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (by linarith)
  set h : C(I, ℝ) := f + (ε / 2) • ψ
  have hdist : dist h f < ε := by
    rw [dist_eq_norm, show h - f = (ε / 2) • ψ by simp [h]]
    have : ‖(ε / 2) • ψ‖ ≤ ε / 2 := by
      rw [ContinuousMap.norm_le _ (by linarith)]
      intro x
      rw [ContinuousMap.smul_apply, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact mul_le_of_le_one_right (by linarith) (hψ x)
    linarith
  have hmono : Monotone h := interior_subset (hball (Metric.mem_ball.2 hdist))
  have h0 : h 0 = f 0 + ε / 2 := by simp [h, ψ]
  have ht : h tI = f tI := by
    simp [h, ψ, tI, div_self ht0.ne']
  have hclose : dist (f tI) (f 0) < ε / 4 :=
    hδf (by simpa [Subtype.dist_eq, tI, abs_of_pos ht0] using htδ)
  rw [Real.dist_eq, abs_lt] at hclose
  have := hmono (show (0 : I) ≤ tI from ht0.le)
  rw [h0, ht] at this
  linarith [hclose.2]

lemma isNowhereDense_monotoneMaps : IsNowhereDense monotoneMaps := by
  rw [IsNowhereDense, isClosed_monotoneMaps.closure_eq, interior_monotoneMaps]

/-- Every polynomial on `[0,1]` is a difference of two nondecreasing functions. -/
lemma toContinuousMapOn_mem_monotoneMaps_sub (p : ℝ[X]) :
    p.toContinuousMapOn I ∈ monotoneMaps - monotoneMaps := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    p.derivative.continuous.continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (by simp))
  have hlip : ∀ x y : I, x ≤ y → p.eval (x : ℝ) - p.eval (y : ℝ) ≤ M * ((y : ℝ) - (x : ℝ)) := by
    intro x y hxy
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
      (f := fun z ↦ p.eval z) (fun z _ ↦ p.differentiableAt) (fun z hz ↦ by
        rw [Polynomial.deriv]; exact hM z hz) x.2 y.2
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.2 (show (x : ℝ) ≤ y from hxy))] at this
    have := neg_abs_le (p.eval (y : ℝ) - p.eval (x : ℝ))
    linarith
  refine ⟨(p + C M * X).toContinuousMapOn I, ?_, (C M * X).toContinuousMapOn I, ?_, ?_⟩
  · intro x y hxy
    simp only [toContinuousMapOn_apply, toContinuousMap_apply, eval_add, eval_mul, eval_C, eval_X]
    have := hlip x y hxy
    linarith
  · intro x y hxy
    simp only [toContinuousMapOn_apply, toContinuousMap_apply, eval_mul, eval_C, eval_X]
    exact mul_le_mul_of_nonneg_left hxy hM0
  · ext x; simp

lemma closure_monotoneMaps_sub_eq_univ : closure (monotoneMaps - monotoneMaps) = univ := by
  have hsub : (polynomialFunctions I : Set C(I, ℝ)) ⊆ monotoneMaps - monotoneMaps := by
    intro f hf
    obtain ⟨p, -, rfl⟩ := Subalgebra.mem_map.1 hf
    exact toContinuousMapOn_mem_monotoneMaps_sub p
  have := closure_mono hsub
  rw [← Subalgebra.topologicalClosure_coe, polynomialFunctions_closure_eq_top',
    Algebra.coe_top] at this
  exact eq_univ_of_univ_subset this

/-- Scottish Book Problem 65 (Mazur): the negative answer. -/
theorem scottish_book_65 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (W : Set E),
      Convex ℝ W → (0 : E) ∈ W → IsNowhereDense W → IsNowhereDense (W - W) := by
  intro H
  have := H C(I, ℝ) monotoneMaps convex_monotoneMaps zero_mem_monotoneMaps
    isNowhereDense_monotoneMaps
  rw [IsNowhereDense, closure_monotoneMaps_sub_eq_univ, interior_univ] at this
  exact univ_nonempty.ne_empty this

/-- `W - W` lies in twice the smallest convex set containing `W` and symmetric with respect to
`0`: `x - y = 2 • ((1/2) • x + (1/2) • (-y))`. -/
lemma sub_subset_two_smul_convexHull {E : Type*} [AddCommGroup E] [Module ℝ E] (W : Set E) :
    W - W ⊆ (2 : ℝ) • convexHull ℝ (W ∪ -W) := by
  rintro _ ⟨x, hx, y, hy, rfl⟩
  refine ⟨(1/2 : ℝ) • x + (1/2 : ℝ) • (-y), convex_convexHull ℝ _
    (subset_convexHull ℝ _ (.inl hx)) (subset_convexHull ℝ _ (.inr (by simpa using hy)))
    (by norm_num) (by norm_num) (by norm_num), ?_⟩
  module

/-- For convex `W ∋ 0`, the smallest symmetric convex set containing `W` lies in `W - W`. -/
lemma convexHull_subset_sub {E : Type*} [AddCommGroup E] [Module ℝ E] {W : Set E}
    (hW : Convex ℝ W) (h0 : (0 : E) ∈ W) : convexHull ℝ (W ∪ -W) ⊆ W - W :=
  convexHull_min (union_subset (fun x hx ↦ ⟨x, hx, 0, h0, sub_zero x⟩)
    fun x hx ↦ ⟨0, h0, -x, hx, by simp⟩) (hW.sub hW)

/-- For convex `W ∋ 0`, `W - W` is nowhere dense iff the smallest symmetric convex set containing
`W` is; so the two readings of the problem agree. -/
lemma isNowhereDense_sub_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Set E}
    (hW : Convex ℝ W) (h0 : (0 : E) ∈ W) :
    IsNowhereDense (W - W) ↔ IsNowhereDense (convexHull ℝ (W ∪ -W)) := by
  refine ⟨fun h ↦ h.mono (convexHull_subset_sub hW h0), fun h ↦ ?_⟩
  refine IsNowhereDense.mono (sub_subset_two_smul_convexHull W) ?_
  simp only [IsNowhereDense, closure_smul₀' (two_ne_zero' ℝ)] at h ⊢
  rw [interior_smul₀ (two_ne_zero' ℝ), h, smul_set_empty]

/-- Scottish Book Problem 65, literal reading with the symmetric convex hull: also negative. -/
theorem scottish_book_65_symmetric_hull :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (W : Set E),
      Convex ℝ W → (0 : E) ∈ W → IsNowhereDense W → IsNowhereDense (convexHull ℝ (W ∪ -W)) :=
  fun H ↦ scottish_book_65 fun E _ _ _ W hW h0 hnd ↦
    (isNowhereDense_sub_iff hW h0).2 (H E W hW h0 hnd)

/-- Mazur's set is closed, so the answer stays negative for closed `W`. -/
theorem scottish_book_65_closed :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (W : Set E),
      Convex ℝ W → IsClosed W → (0 : E) ∈ W → IsNowhereDense W → IsNowhereDense (W - W) := by
  intro H
  have := H C(I, ℝ) monotoneMaps convex_monotoneMaps isClosed_monotoneMaps zero_mem_monotoneMaps
    isNowhereDense_monotoneMaps
  rw [IsNowhereDense, closure_monotoneMaps_sub_eq_univ, interior_univ] at this
  exact univ_nonempty.ne_empty this

/-- In finite dimension the answer is positive: `W - W` lies in the vector span of `W`, a proper
closed subspace (a convex set with empty interior has a proper affine span). -/
theorem scottish_book_65_finiteDimensional (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (W : Set E) (hW : Convex ℝ W)
    (hnd : IsNowhereDense W) : IsNowhereDense (W - W) := by
  rcases W.eq_empty_or_nonempty with rfl | hne
  · simp
  set K := vectorSpan ℝ W
  have hK : K ≠ ⊤ := fun hK ↦ by
    obtain ⟨x, hx⟩ := hW.interior_nonempty_iff_affineSpan_eq_top.2 <|
      (AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ E E hne).2 hK
    exact Eq.subset hnd (interior_mono subset_closure hx)
  refine IsNowhereDense.mono (s := K) ?_ ?_
  · rintro _ ⟨x, hx, y, hy, rfl⟩
    exact vsub_mem_vectorSpan ℝ hx hy
  rw [K.closed_of_finiteDimensional.isNowhereDense_iff, eq_empty_iff_forall_notMem]
  exact fun x hx ↦ hK (K.eq_top_of_nonempty_interior' ⟨x, hx⟩)

end Funktor.ScottishBook65
