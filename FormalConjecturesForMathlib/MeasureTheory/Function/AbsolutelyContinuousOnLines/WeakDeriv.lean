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

public import Mathlib
public import FormalConjecturesForMathlib.MeasureTheory.Function.AbsolutelyContinuousOnLines

/-!
# Absolutely continuous on lines implies a weak derivative

If `u` is absolutely continuous on almost every line parallel to the `i`-th axis in the cube
`[0, 1]ⁿ`, and both `u` and its pointwise partial derivative `v = ∂ᵢu` are integrable on the cube,
then `v` is the weak derivative of `u` in the open cube: `∫ u ∂ᵢφ = -∫ v φ` for every `C¹` function
`φ` whose (compact) support lies in the open cube
(`MeasureTheory.AbsolutelyContinuousOnLines.integral_mul_lineDeriv_eq_neg`). The proof is Fubini
along the `i`-th axis (`MeasureTheory.integral_eq_integral_integral_insertNth`) and integration by
parts for absolutely continuous functions on each line against a test function supported in an open
interval (`AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_neg_of_tsupport_subset`), applied
on each line through `AbsolutelyContinuousOnInterval.integral_insertNth_mul_lineDeriv_eq_neg`. The
auxiliary lemmas `ContDiff.continuous_lineDeriv`, `contDiff_insertNth` and
`MeasureTheory.IntegrableOn.integrable_mul_of_forall_notMem_eq_zero` give continuity of line
derivatives, smoothness of coordinate lines and integrability of the integrands;
`MeasureTheory.setIntegral_Icc_mul_eq_integral_integral_insertNth` (Fubini on a box for a product
whose second factor vanishes off the box) and `Fin.insertNth_notMem_Icc` (lines through points
outside a face miss the box) assemble them.
-/

@[expose] public section

open Set Filter Topology MeasureTheory


/-- The line derivative along the `i`-th coordinate vector is the derivative of the restriction to
the line, whether or not it exists. -/
theorem lineDeriv_single_insertNth {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (Fin (n + 1) → ℝ) → F) (i : Fin (n + 1)) (t : ℝ) (y : Fin n → ℝ) :
    lineDeriv ℝ u (i.insertNth t y) (Pi.single i 1) =
      deriv (fun s ↦ u (i.insertNth s y)) t := by
  have h : ∀ s : ℝ, i.insertNth t y + s • (Pi.single i 1 : Fin (n + 1) → ℝ) =
      i.insertNth (t + s) y := by
    intro s
    ext j
    rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
    · simp
    · simp [Fin.succAbove_ne]
  rw [lineDeriv]
  simp_rw [h]
  exact deriv_comp_const_add (fun s ↦ u (i.insertNth s y)) t 0 |>.trans (by simp)


/-- A compact set in the open cube projects onto a compact subset of `(0, 1)` in each coordinate. -/
theorem IsCompact.exists_Ioo_of_subset_pi_Ioo {n : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    (hKs : K ⊆ Set.pi univ fun _ ↦ Ioo 0 1) (i : Fin n) :
    ∃ c d : ℝ, 0 < c ∧ c < d ∧ d < 1 ∧ ∀ x ∈ K, x i ∈ Ioo c d := by
  rcases ((fun x : Fin n → ℝ ↦ x i) '' K).eq_empty_or_nonempty with h | h
  · refine ⟨1 / 3, 2 / 3, by norm_num, by norm_num, by norm_num, fun x hx ↦ ?_⟩
    exact absurd (h ▸ mem_image_of_mem (fun x : Fin n → ℝ ↦ x i) hx) (notMem_empty _)
  have hc : IsCompact ((fun x : Fin n → ℝ ↦ x i) '' K) := hK.image (continuous_apply i)
  obtain ⟨m, ⟨xm, hxm, rfl⟩, hm⟩ := hc.exists_isLeast h
  obtain ⟨M, ⟨xM, hxM, rfl⟩, hM⟩ := hc.exists_isGreatest h
  have h1 := hKs hxm i (mem_univ _)
  have h2 := hKs hxM i (mem_univ _)
  refine ⟨xm i / 2, (xM i + 1) / 2, by linarith [h1.1],
    by linarith [h1.1, h2.2, hm (mem_image_of_mem _ hxM)], by linarith [h2.2], fun x hx ↦ ⟨?_, ?_⟩⟩
  · linarith [hm (mem_image_of_mem (fun x ↦ x i) hx), h1.1]
  · linarith [hM (mem_image_of_mem (fun x ↦ x i) hx), h2.2]

theorem lineDeriv_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} (hφ : Differentiable ℝ φ) {x : E} (hx : x ∉ tsupport φ) (v : E) :
    lineDeriv ℝ φ x v = 0 := by
  rw [(hφ x).lineDeriv_eq_fderiv]
  have : fderiv ℝ φ x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ h)
  simp [this]

/-- **Fubini along the `i`-th coordinate**: the integral of an integrable function on `ℝⁿ⁺¹` is
the iterated integral over the lines parallel to the `i`-th axis. -/
theorem MeasureTheory.integral_eq_integral_integral_insertNth {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (i : Fin (n + 1)) {F : (Fin (n + 1) → ℝ) → E}
    (hF : Integrable F) : ∫ x, F x = ∫ y : Fin n → ℝ, ∫ t : ℝ, F (i.insertNth t y) := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  rw [← hp.integral_comp' F]
  rw [Measure.volume_eq_prod] at hp ⊢
  have hI := (hp.integrable_comp_emb (MeasurableEquiv.measurableEmbedding _)).2 hF
  rw [integral_prod_symm (fun z ↦ F ((MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm z)) hI]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]

/-- Integration by parts against a `C¹` function supported in `(c, d)`: if `g` is absolutely
continuous on `[c, d]`, then `∫ g ψ' = -∫ g' ψ` over the whole line. -/
theorem AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_neg_of_tsupport_subset
    {g ψ : ℝ → ℝ} {c d : ℝ} (hcd : c ≤ d) (hg : AbsolutelyContinuousOnInterval g c d)
    (hψ : ContDiff ℝ 1 ψ) (hψs : tsupport ψ ⊆ Ioo c d) :
    ∫ t, g t * deriv ψ t = -∫ t, deriv g t * ψ t := by
  have hψc : ψ c = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl c) (hψs h).1
  have hψd : ψ d = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl d) (hψs h).2
  have e₁ : ∫ t, g t * deriv ψ t = ∫ t in c..d, g t * deriv ψ t := by
    rw [intervalIntegral.integral_of_le hcd, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    have : t ∉ Function.support (deriv ψ) := fun h ↦
      ht (Ioo_subset_Ioc_self (hψs (support_deriv_subset h)))
    rw [Function.notMem_support.1 this, mul_zero]
  have e₂ : ∫ t, deriv g t * ψ t = ∫ t in c..d, deriv g t * ψ t := by
    rw [intervalIntegral.integral_of_le hcd, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro t ht
    rw [image_eq_zero_of_notMem_tsupport fun h ↦ ht (Ioo_subset_Ioc_self (hψs h)), mul_zero]
  rw [e₁, e₂, hg.integral_mul_deriv_eq_deriv_mul hψ.contDiffOn.absolutelyContinuousOnInterval,
    hψc, hψd]
  ring

/-- The line derivative of a `C¹` function in a fixed direction is continuous. -/
theorem ContDiff.continuous_lineDeriv {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {φ : E → F} (hφ : ContDiff ℝ 1 φ) (v : E) :
    Continuous fun x ↦ lineDeriv ℝ φ x v := by
  have hφd : Differentiable ℝ φ := hφ.differentiable one_ne_zero
  simp_rw [fun x ↦ (hφd x).lineDeriv_eq_fderiv (v := v)]
  exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const

/-- The line `t ↦ insertNth i t y` parallel to the `i`-th axis is smooth. -/
theorem contDiff_insertNth {n : ℕ} (k : WithTop ℕ∞) (i : Fin (n + 1)) (y : Fin n → ℝ) :
    ContDiff ℝ k fun t : ℝ ↦ (i.insertNth t y : Fin (n + 1) → ℝ) := by
  have : (fun t : ℝ ↦ (i.insertNth t y : Fin (n + 1) → ℝ)) =
      Function.update (i.insertNth (0 : ℝ) y : Fin (n + 1) → ℝ) i := by
    ext t; simp
  exact this ▸ contDiff_update k _ i

/-- The product of a function integrable on a compact set `K` and a continuous function vanishing
outside `K` is integrable. -/
theorem MeasureTheory.IntegrableOn.integrable_mul_of_forall_notMem_eq_zero {X : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {μ : Measure X} {K : Set X} {f g : X → ℝ} (hf : IntegrableOn f K μ) (hK : IsCompact K)
    (hg : Continuous g) (hg0 : ∀ x ∉ K, g x = 0) : Integrable (fun x ↦ f x * g x) μ :=
  (hf.mul_continuousOn hg.continuousOn hK).integrable_of_forall_notMem_eq_zero fun x hx ↦ by
    rw [hg0 x hx, mul_zero]

/-- **Fubini along the `i`-th coordinate on a box**: if `f` is integrable on the box `[a, b]` and
the continuous function `g` vanishes outside it, the integral of `f g` over the box is the iterated
integral over the lines parallel to the `i`-th axis. -/
theorem MeasureTheory.setIntegral_Icc_mul_eq_integral_integral_insertNth {n : ℕ}
    (i : Fin (n + 1)) {a b : Fin (n + 1) → ℝ} {f g : (Fin (n + 1) → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc a b)) (hg : Continuous g) (hg0 : ∀ x ∉ Icc a b, g x = 0) :
    ∫ x in Icc a b, f x * g x =
      ∫ y : Fin n → ℝ, ∫ t : ℝ, f (i.insertNth t y) * g (i.insertNth t y) := by
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by rw [hg0 x hx, mul_zero],
    integral_eq_integral_integral_insertNth i
      (hf.integrable_mul_of_forall_notMem_eq_zero isCompact_Icc hg hg0)]

/-- A line parallel to the `i`-th axis through a point `p` outside the face of the box `[q₁, q₂]`
misses the box. -/
theorem Fin.insertNth_notMem_Icc {n : ℕ} {α : Fin (n + 1) → Type*} [∀ j, Preorder (α j)]
    {i : Fin (n + 1)} {p : ∀ j, α (i.succAbove j)} {q₁ q₂ : ∀ j, α j}
    (hp : p ∉ Icc (fun j ↦ q₁ (i.succAbove j)) fun j ↦ q₂ (i.succAbove j)) (x : α i) :
    i.insertNth x p ∉ Icc q₁ q₂ :=
  fun h ↦ hp (Fin.insertNth_mem_Icc.1 h).2

/-- Integration by parts on the line parallel to the `i`-th axis through `y`: if `u` is absolutely
continuous on `[c, d]` along that line and the `C¹` function `φ` has `i`-th coordinate in `(c, d)`
on its support, then `∫ u ∂ᵢφ = -∫ ∂ᵢu φ` along the line. -/
theorem AbsolutelyContinuousOnInterval.integral_insertNth_mul_lineDeriv_eq_neg {n : ℕ}
    {u φ : (Fin (n + 1) → ℝ) → ℝ} {i : Fin (n + 1)} {y : Fin n → ℝ} {c d : ℝ}
    (hu : AbsolutelyContinuousOnInterval (fun t ↦ u (i.insertNth t y)) c d) (hcd : c ≤ d)
    (hφ : ContDiff ℝ 1 φ) (hK : ∀ x ∈ tsupport φ, x i ∈ Ioo c d) :
    ∫ t, u (i.insertNth t y) * lineDeriv ℝ φ (i.insertNth t y) (Pi.single i 1) =
      -∫ t, lineDeriv ℝ u (i.insertNth t y) (Pi.single i 1) * φ (i.insertNth t y) := by
  have hψs : tsupport (fun t ↦ φ (i.insertNth t y)) ⊆ Ioo c d := fun t ht ↦ by
    simpa using hK _ (tsupport_comp_subset_preimage φ (contDiff_insertNth 1 i y).continuous ht)
  simp only [lineDeriv_single_insertNth]
  exact hu.integral_mul_deriv_eq_neg_of_tsupport_subset hcd (hφ.comp (contDiff_insertNth 1 i y)) hψs

namespace MeasureTheory.AbsolutelyContinuousOnLines

/-- A function absolutely continuous on lines in the cube `[0, 1]ⁿ⁺¹` is absolutely continuous on
almost every line parallel to the `i`-th axis, on every compact subinterval of `(0, 1)`. -/
theorem ae_absolutelyContinuousOnInterval_insertNth {n : ℕ} {u : (Fin (n + 1) → ℝ) → ℝ}
    (hu : AbsolutelyContinuousOnLines u 0 1) (i : Fin (n + 1)) :
    ∀ᵐ y : Fin n → ℝ, y ∈ Icc 0 1 → ∀ c ∈ Ioo (0 : ℝ) 1, ∀ d ∈ Ioo (0 : ℝ) 1,
      AbsolutelyContinuousOnInterval (fun t ↦ u (i.insertNth t y)) c d := by
  have hp := (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i).symm
  rw [Measure.volume_eq_prod] at hp
  have h0 := (ae_restrict_iff' measurableSet_Icc).1 (hu i)
  have h2 := Measure.ae_ae_of_ae_prod (hp.quasiMeasurePreserving.ae h0)
  have : (ae (volume.restrict (Ioo (0 : ℝ) 1))).NeBot := ae_neBot.2 (by simp)
  obtain ⟨t₀, ht₀, hy⟩ := ((ae_restrict_mem (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))).and
    (ae_restrict_of_ae h2)).exists
  filter_upwards [hy] with y hy hyc c hc d hd
  have hmem : (MeasurableEquiv.piFinSuccAbove (fun _ ↦ ℝ) i).symm (t₀, y) ∈ Icc 0 1 := by
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_⟩ <;> rcases i.eq_self_or_eq_succAbove j with rfl | ⟨j, rfl⟩
    · simpa using ht₀.1.le
    · simpa using hyc.1 j
    · simpa using ht₀.2.le
    · simpa using hyc.2 j
  have := hy hmem c (by simpa using hc) d (by simpa using hd)
  simpa only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Equiv.coe_fn_mk,
    Fin.update_insertNth] using this


/-- **Absolutely continuous on lines implies a weak derivative** (first order, one coordinate),
in dimension `n + 1`; see `integral_mul_lineDeriv_eq_neg` for every dimension. -/
theorem integral_mul_lineDeriv_eq_neg_succ {n : ℕ} {u φ : (Fin (n + 1) → ℝ) → ℝ} (i : Fin (n + 1))
    (hu : AbsolutelyContinuousOnLines u 0 1)
    (hui : IntegrableOn u (Icc 0 1))
    (hvi : IntegrableOn (fun x ↦ lineDeriv ℝ u x (Pi.single i 1)) (Icc 0 1))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Set.pi univ fun _ ↦ Ioo 0 1) :
    ∫ x in Icc 0 1, u x * lineDeriv ℝ φ x (Pi.single i 1) =
      -∫ x in Icc 0 1, lineDeriv ℝ u x (Pi.single i 1) * φ x := by
  have hcube : ∀ x ∉ Icc 0 1, x ∉ tsupport φ := fun x hx h ↦
    hx ⟨fun j ↦ (hφs h j (mem_univ _)).1.le, fun j ↦ (hφs h j (mem_univ _)).2.le⟩
  have h₁ : ∀ x ∉ Icc 0 1, lineDeriv ℝ φ x (Pi.single i 1) = 0 := fun x hx ↦
    lineDeriv_eq_zero_of_notMem_tsupport (hφ.differentiable one_ne_zero) (hcube x hx) _
  have h₂ : ∀ x ∉ Icc 0 1, φ x = 0 := fun x hx ↦ image_eq_zero_of_notMem_tsupport (hcube x hx)
  rw [setIntegral_Icc_mul_eq_integral_integral_insertNth i hui (hφ.continuous_lineDeriv _) h₁,
    setIntegral_Icc_mul_eq_integral_integral_insertNth i hvi hφ.continuous h₂, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [ae_absolutelyContinuousOnInterval_insertNth hu i] with y hy
  obtain ⟨c, d, hc0, hcd, hd1, hK⟩ := IsCompact.exists_Ioo_of_subset_pi_Ioo hφc hφs i
  by_cases hyc : y ∈ Icc 0 1
  · exact (hy hyc c ⟨hc0, hcd.trans hd1⟩ d ⟨hc0.trans hcd, hd1⟩
      ).integral_insertNth_mul_lineDeriv_eq_neg hcd.le hφ hK
  · simp [h₁ _ (Fin.insertNth_notMem_Icc hyc _), h₂ _ (Fin.insertNth_notMem_Icc hyc _)]

/-- **Absolutely continuous on lines implies a weak derivative.** If `u` is absolutely continuous on
lines in the cube `[0, 1]ⁿ` and both `u` and its pointwise partial derivative `∂ᵢu` are integrable
on the cube, then `∫ u ∂ᵢφ = -∫ ∂ᵢu φ` for every `C¹` function `φ` with compact support in the open
cube. -/
theorem integral_mul_lineDeriv_eq_neg {n : ℕ} {u φ : (Fin n → ℝ) → ℝ} (i : Fin n)
    (hu : AbsolutelyContinuousOnLines u 0 1)
    (hui : IntegrableOn u (Icc 0 1))
    (hvi : IntegrableOn (fun x ↦ lineDeriv ℝ u x (Pi.single i 1)) (Icc 0 1))
    (hφ : ContDiff ℝ 1 φ) (hφc : HasCompactSupport φ)
    (hφs : tsupport φ ⊆ Set.pi univ fun _ ↦ Ioo 0 1) :
    ∫ x in Icc 0 1, u x * lineDeriv ℝ φ x (Pi.single i 1) =
      -∫ x in Icc 0 1, lineDeriv ℝ u x (Pi.single i 1) * φ x := by
  cases n with
  | zero => exact i.elim0
  | succ n => exact integral_mul_lineDeriv_eq_neg_succ i hu hui hvi hφ hφc hφs

end MeasureTheory.AbsolutelyContinuousOnLines
