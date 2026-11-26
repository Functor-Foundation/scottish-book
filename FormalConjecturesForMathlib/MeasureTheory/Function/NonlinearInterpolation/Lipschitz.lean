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

public import FormalConjecturesForMathlib.MeasureTheory.Function.NonlinearInterpolation.Basic
public import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp

/-!
# Lipschitz nonlinear interpolation between `L^β` and `L^α`

Let `ν` be a finite measure, `0 < β < γ < α ≤ ∞` and `1 ≤ γ`. If an operator `U` on real
functions maps `L^β` to `L^β` and `L^α` to `L^α` and is Lipschitz in both norms, with constants
`M₀` and `M₁`, then it maps `L^γ` to `L^γ` and is Lipschitz there with constant `C max(M₀, M₁)`,
where `C` depends only on `β`, `γ` and `α`.

The proof is Orlicz's shift argument: for `y ∈ L^α` the operator `x ↦ U (x + y) - U y`, divided
by `max(M₀, M₁)`, satisfies the hypotheses of `MeasureTheory.exists_eLpNorm_le_of_lipschitz_uniform`
with `L = M_α = 1`. A general `y ∈ L^γ` is approximated in `L^γ` by a simple function `w`, and
the triangle inequality through `U w` finishes the proof; this last step is the general
`MeasureTheory.eLpNorm_sub_le_of_forall_approx`, which does not mention `U`. Together with the
shift bound it gives `lipschitz_bound`, the Lipschitz bound with constant `s C` for any `s > 0`
above `M₀` and `M₁`; the general `ENNReal.le_coe_mul_of_forall_lt` lets `s` decrease to
`max(M₀, M₁)`.

The shift bound `shift_bound` is assembled from `memLp_smul_shift` (the shifted operator maps
`L^p` to `L^p`), `eLpNorm_inv_smul_shift_sub_le` (after division by `s` it is `1`-Lipschitz) and
`memLp_and_eLpNorm_le_of_inv_smul` (undoing the division by `s`).

The approximation step rests on the three-point triangle inequality
`MeasureTheory.eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub` and on the one-step estimate
`MeasureTheory.eLpNorm_sub_le_add_two_mul_of_approx`. In `lipschitz_bound` it is used through
`MeasureTheory.eLpNorm_sub_le_of_forall_simpleFunc` (a Lipschitz bound at simple base points
extends to all of `L^γ`), and membership `U x ∈ L^γ` comes from
`MeasureTheory.MemLp.of_sub_of_mono_exponent`.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal NNReal

namespace MeasureTheory.NonlinearInterpolation

variable {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {β α γ : ℝ≥0∞}

omit [IsFiniteMeasure ν] in
/-- Normalizing a Lipschitz bound: if `‖f‖_p ≤ M a` with `M ≤ s` and `s > 0`, then
`‖s⁻¹ • f‖_p ≤ 1 · a`. -/
lemma eLpNorm_inv_smul_le {f : Ω → ℝ} {p : ℝ≥0∞} {s M : ℝ≥0} (hs : 0 < s) (hM : M ≤ s)
    {a : ℝ≥0∞} (h : eLpNorm f p ν ≤ M * a) : eLpNorm (((s : ℝ))⁻¹ • f) p ν ≤ (1 : ℝ≥0) * a := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [eLpNorm_const_smul, show ‖((s : ℝ))⁻¹‖ₑ = (s : ℝ≥0∞)⁻¹ by rw [enorm_inv hs']; simp]
  calc _ ≤ (s : ℝ≥0∞)⁻¹ * (M * a) := by gcongr
    _ = ((s : ℝ≥0∞)⁻¹ * M) * a := (mul_assoc _ _ _).symm
    _ ≤ (1 : ℝ≥0) * a := by
        rw [ENNReal.coe_one]
        gcongr
        calc (s : ℝ≥0∞)⁻¹ * M ≤ (s : ℝ≥0∞)⁻¹ * s := by gcongr
          _ = 1 := ENNReal.inv_mul_cancel (by exact_mod_cast hs.ne') ENNReal.coe_ne_top

omit [IsFiniteMeasure ν] in
/-- Undoing a normalization: if `s⁻¹ • f ∈ L^p` with `‖s⁻¹ • f‖_p ≤ C a` and `s > 0`, then
`f ∈ L^p` and `‖f‖_p ≤ s C a`. -/
lemma memLp_and_eLpNorm_le_of_inv_smul {f : Ω → ℝ} {p : ℝ≥0∞} {s C : ℝ≥0} (hs : 0 < s)
    {a : ℝ≥0∞} (hm : MemLp (((s : ℝ))⁻¹ • f) p ν) (hb : eLpNorm (((s : ℝ))⁻¹ • f) p ν ≤ C * a) :
    MemLp f p ν ∧ eLpNorm f p ν ≤ s * C * a := by
  have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [show f = (s : ℝ) • ((s : ℝ))⁻¹ • f by rw [smul_smul, mul_inv_cancel₀ hs', one_smul]]
  refine ⟨hm.const_smul _, ?_⟩
  rw [eLpNorm_const_smul, show ‖(s : ℝ)‖ₑ = s by simp, mul_assoc]
  gcongr

omit [IsFiniteMeasure ν] in
/-- Shifting and scaling preserves `L^p`: if `U` maps `L^p` to `L^p` and `y ∈ L^p`, then so does
`x ↦ c • (U (x + y) - U y)`. -/
lemma memLp_smul_shift {p : ℝ≥0∞} {U : (Ω → ℝ) → (Ω → ℝ)}
    (hU : ∀ x, MemLp x p ν → MemLp (U x) p ν) {y : Ω → ℝ} (hy : MemLp y p ν) (c : ℝ)
    {x : Ω → ℝ} (hx : MemLp x p ν) : MemLp (c • (U (x + y) - U y)) p ν :=
  ((hU _ (hx.add hy)).sub (hU _ hy)).const_smul _

omit [IsFiniteMeasure ν] in
/-- The normalized shift is `1`-Lipschitz: if `U` is Lipschitz in `L^p` with constant `M ≤ s`,
`s > 0` and `y ∈ L^p`, then `x ↦ s⁻¹ • (U (x + y) - U y)` is Lipschitz in `L^p` with
constant `1`. -/
lemma eLpNorm_inv_smul_shift_sub_le {p : ℝ≥0∞} {U : (Ω → ℝ) → (Ω → ℝ)} {M s : ℝ≥0}
    (hs : 0 < s) (hM : M ≤ s)
    (hL : ∀ x y, MemLp x p ν → MemLp y p ν →
      eLpNorm (U x - U y) p ν ≤ M * eLpNorm (x - y) p ν)
    {y : Ω → ℝ} (hy : MemLp y p ν) {x x' : Ω → ℝ} (hx : MemLp x p ν) (hx' : MemLp x' p ν) :
    eLpNorm (((s : ℝ))⁻¹ • (U (x + y) - U y) - ((s : ℝ))⁻¹ • (U (x' + y) - U y)) p ν ≤
      (1 : ℝ≥0) * eLpNorm (x - x') p ν := by
  rw [← smul_sub, sub_sub_sub_cancel_right]
  exact eLpNorm_inv_smul_le hs hM (by
    simpa only [add_sub_add_right_eq_sub] using hL _ _ (hx.add hy) (hx'.add hy))

/-- Orlicz's shift: if `C` is a uniform interpolation constant for operators with `L = M_α = 1`,
`U` is Lipschitz in `L^β` and in `L^α` with constants at most `s > 0`, and `y ∈ L^α`, then
`‖U (x + y) - U y‖_γ ≤ s C ‖x‖_γ` for `x ∈ L^γ`. -/
lemma shift_bound (hβα : β ≤ α) {C : ℝ≥0}
    (hC : ∀ T : (Ω → ℝ) → (Ω → ℝ), (∀ x, MemLp x β ν → MemLp (T x) β ν) →
      (∀ x y, MemLp x β ν → MemLp y β ν →
        eLpNorm (T x - T y) β ν ≤ (1 : ℝ≥0) * eLpNorm (x - y) β ν) →
      (∀ x, MemLp x α ν → MemLp (T x) α ν ∧ eLpNorm (T x) α ν ≤ (1 : ℝ≥0) * eLpNorm x α ν) →
      ∀ x, MemLp x γ ν → MemLp (T x) γ ν ∧ eLpNorm (T x) γ ν ≤ C * eLpNorm x γ ν)
    (U : (Ω → ℝ) → (Ω → ℝ)) {M₀ M₁ s : ℝ≥0} (hs : 0 < s) (h₀ : M₀ ≤ s) (h₁ : M₁ ≤ s)
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν)
    (hLβ : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ M₀ * eLpNorm (x - y) β ν)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν)
    (hLα : ∀ x y, MemLp x α ν → MemLp y α ν →
      eLpNorm (U x - U y) α ν ≤ M₁ * eLpNorm (x - y) α ν)
    {y : Ω → ℝ} (hy : MemLp y α ν) {x : Ω → ℝ} (hx : MemLp x γ ν) :
    MemLp (U (x + y) - U y) γ ν ∧ eLpNorm (U (x + y) - U y) γ ν ≤ s * C * eLpNorm x γ ν := by
  have hyβ : MemLp y β ν := hy.mono_exponent hβα
  obtain ⟨hm, hb⟩ := hC (fun x ↦ ((s : ℝ))⁻¹ • (U (x + y) - U y))
    (fun _ hx ↦ memLp_smul_shift hUβ hyβ _ hx)
    (fun _ _ hx hx' ↦ eLpNorm_inv_smul_shift_sub_le hs h₀ hLβ hyβ hx hx')
    (fun _ hx ↦ ⟨memLp_smul_shift hUα hy _ hx, by
      simpa using eLpNorm_inv_smul_shift_sub_le hs h₁ hLα hy hx MemLp.zero⟩) x hx
  exact memLp_and_eLpNorm_le_of_inv_smul hs hm hb

omit [IsFiniteMeasure ν] in
/-- If `‖f‖_β = 0` for some exponent `β ≠ 0`, then `f = 0` almost everywhere, so `‖f‖_γ = 0` for
every exponent `γ`. -/
theorem _root_.MeasureTheory.eLpNorm_eq_zero_of_eLpNorm_eq_zero {E : Type*} [NormedAddCommGroup E]
    {f : Ω → E} (hf : AEStronglyMeasurable f ν) (hβ0 : β ≠ 0) (h : eLpNorm f β ν = 0) :
    eLpNorm f γ ν = 0 :=
  eLpNorm_eq_zero_of_ae_zero ((eLpNorm_eq_zero_iff hf hβ0).1 h)

omit [IsFiniteMeasure ν] in
/-- **Triangle inequality for `L^p` distances.** For `1 ≤ p` and a.e. strongly measurable `f`,
`g`, `h`, `‖f - h‖_p ≤ ‖f - g‖_p + ‖g - h‖_p`. -/
theorem _root_.MeasureTheory.eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub {E : Type*}
    [NormedAddCommGroup E] {p : ℝ≥0∞} {f g h : Ω → E} (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν) (hp : 1 ≤ p) :
    eLpNorm (f - h) p ν ≤ eLpNorm (f - g) p ν + eLpNorm (g - h) p ν := by
  simpa only [sub_add_sub_cancel] using eLpNorm_add_le (hf.sub hg) (hg.sub hh) hp

omit [IsFiniteMeasure ν] in
/-- **One approximation step.** Let `1 ≤ γ`. If `‖f - u‖_γ ≤ K ‖x - w‖_γ` and
`‖g - u‖_γ ≤ K ‖y - w‖_γ`, then `‖f - g‖_γ ≤ K ‖x - y‖_γ + 2 K ‖y - w‖_γ`. -/
theorem _root_.MeasureTheory.eLpNorm_sub_le_add_two_mul_of_approx {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (hγ : 1 ≤ γ) {K : ℝ≥0∞} {x y w : Ω → E}
    {f g u : Ω → F} (hx : AEStronglyMeasurable x ν) (hy : AEStronglyMeasurable y ν)
    (hw : AEStronglyMeasurable w ν) (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (hu : AEStronglyMeasurable u ν)
    (h₁ : eLpNorm (f - u) γ ν ≤ K * eLpNorm (x - w) γ ν)
    (h₂ : eLpNorm (g - u) γ ν ≤ K * eLpNorm (y - w) γ ν) :
    eLpNorm (f - g) γ ν ≤ K * eLpNorm (x - y) γ ν + 2 * K * eLpNorm (y - w) γ ν := by
  calc eLpNorm (f - g) γ ν ≤ eLpNorm (f - u) γ ν + eLpNorm (u - g) γ ν :=
        eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hf hu hg hγ
    _ ≤ K * eLpNorm (x - w) γ ν + K * eLpNorm (y - w) γ ν := by
        rw [eLpNorm_sub_comm u g]; exact add_le_add h₁ h₂
    _ ≤ K * (eLpNorm (x - y) γ ν + eLpNorm (y - w) γ ν) + K * eLpNorm (y - w) γ ν := by
        gcongr; exact eLpNorm_sub_le_eLpNorm_sub_add_eLpNorm_sub hx hy hw hγ
    _ = K * eLpNorm (x - y) γ ν + 2 * K * eLpNorm (y - w) γ ν := by ring

omit [IsFiniteMeasure ν] in
/-- **Triangle inequality through approximants.** Let `1 ≤ γ` and `K < ∞`. Suppose that for
every `δ > 0` there are `w` with `‖y - w‖_γ ≤ δ` and `u` with `‖f - u‖_γ ≤ K ‖x - w‖_γ` and
`‖g - u‖_γ ≤ K ‖y - w‖_γ`. Then `‖f - g‖_γ ≤ K ‖x - y‖_γ`. In applications `u = U w` for an
operator `U` that is known to be Lipschitz at the base points `w` of a dense set. -/
theorem _root_.MeasureTheory.eLpNorm_sub_le_of_forall_approx {E F : Type*} [NormedAddCommGroup E]
    [NormedAddCommGroup F] (hγ : 1 ≤ γ) {K : ℝ≥0∞} (hK : K ≠ ∞) {x y : Ω → E} {f g : Ω → F}
    (hx : AEStronglyMeasurable x ν) (hy : AEStronglyMeasurable y ν)
    (hf : AEStronglyMeasurable f ν) (hg : AEStronglyMeasurable g ν)
    (h : ∀ δ : ℝ≥0∞, δ ≠ 0 → ∃ (w : Ω → E) (u : Ω → F), AEStronglyMeasurable w ν ∧
      AEStronglyMeasurable u ν ∧ eLpNorm (y - w) γ ν ≤ δ ∧
      eLpNorm (f - u) γ ν ≤ K * eLpNorm (x - w) γ ν ∧
      eLpNorm (g - u) γ ν ≤ K * eLpNorm (y - w) γ ν) :
    eLpNorm (f - g) γ ν ≤ K * eLpNorm (x - y) γ ν := by
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδK⟩ := ENNReal.exists_pos_mul_lt (a := 2 * K)
    (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hK) (ENNReal.coe_ne_zero.2 hε.ne')
  obtain ⟨w, u, hw, hu, hyw, h₁, h₂⟩ := h δ hδ.ne'
  calc _ ≤ K * eLpNorm (x - y) γ ν + 2 * K * eLpNorm (y - w) γ ν :=
        eLpNorm_sub_le_add_two_mul_of_approx hγ hx hy hw hf hg hu h₁ h₂
    _ ≤ K * eLpNorm (x - y) γ ν + δ * (2 * K) := by rw [mul_comm δ]; gcongr
    _ ≤ K * eLpNorm (x - y) γ ν + ε := by gcongr

/-- If `a ≤ s b` for every `s > m` and `b ≠ ∞`, then `a ≤ m b`. -/
theorem _root_.ENNReal.le_coe_mul_of_forall_lt {m : ℝ≥0} {a b : ℝ≥0∞} (hb : b ≠ ∞)
    (h : ∀ s : ℝ≥0, m < s → a ≤ s * b) : a ≤ m * b := by
  have : Filter.Tendsto (fun s : ℝ≥0 ↦ (s : ℝ≥0∞) * b) (nhdsWithin m (Set.Ioi m))
      (nhds (m * b)) :=
    (ENNReal.Tendsto.mul_const (ENNReal.continuous_coe.tendsto m) (Or.inr hb)).mono_left
      nhdsWithin_le_nhds
  exact ge_of_tendsto this (eventually_nhdsWithin_of_forall h)

/-- On a finite measure space, if `f - g ∈ L^p` and `g ∈ L^q` with `p ≤ q`, then `f ∈ L^p`. -/
theorem _root_.MeasureTheory.MemLp.of_sub_of_mono_exponent {E : Type*} [NormedAddCommGroup E]
    {p q : ℝ≥0∞} {f g : Ω → E} (hfg : MemLp (f - g) p ν) (hg : MemLp g q ν) (hpq : p ≤ q) :
    MemLp f p ν := by
  simpa using hfg.add (hg.mono_exponent hpq)

/-- **Lipschitz bound from simple base points.** On a finite measure space, let `1 ≤ γ < ∞` and
`K < ∞`. If `U` sends `L^γ` to a.e. strongly measurable functions and
`‖U (z + w) - U w‖_γ ≤ K ‖z‖_γ` for every simple function `w` and every `z ∈ L^γ`, then
`‖U x - U y‖_γ ≤ K ‖x - y‖_γ` for all `x, y ∈ L^γ`. -/
theorem _root_.MeasureTheory.eLpNorm_sub_le_of_forall_simpleFunc {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] (hγ : 1 ≤ γ) (hγ' : γ ≠ ∞) {K : ℝ≥0∞}
    (hK : K ≠ ∞) {U : (Ω → E) → (Ω → F)}
    (hmeas : ∀ x, MemLp x γ ν → AEStronglyMeasurable (U x) ν)
    (h : ∀ (w : SimpleFunc Ω E) (z : Ω → E), MemLp z γ ν →
      eLpNorm (U (z + w) - U w) γ ν ≤ K * eLpNorm z γ ν)
    {x y : Ω → E} (hx : MemLp x γ ν) (hy : MemLp y γ ν) :
    eLpNorm (U x - U y) γ ν ≤ K * eLpNorm (x - y) γ ν := by
  refine eLpNorm_sub_le_of_forall_approx hγ hK hx.1 hy.1 (hmeas x hx) (hmeas y hy) fun δ hδ ↦ ?_
  obtain ⟨w, hw, -⟩ := hy.exists_simpleFunc_eLpNorm_sub_lt hγ' hδ
  have hwγ : MemLp (⇑w) γ ν := w.memLp_of_isFiniteMeasure γ ν
  refine ⟨w, U w, hwγ.1, hmeas _ hwγ, hw.le, ?_, ?_⟩
  · simpa using h w _ (hx.sub hwγ)
  · simpa using h w _ (hy.sub hwγ)

/-- The Lipschitz bound with an explicit constant: if `C` is a uniform interpolation constant for
operators with `L = M_α = 1` and `U` is Lipschitz in `L^β` and in `L^α` with constants at most
`s > 0`, then `U` maps `L^γ` to `L^γ` and `‖U x - U y‖_γ ≤ s C ‖x - y‖_γ`. -/
lemma lipschitz_bound (hγ : 1 ≤ γ) (hβγ : β < γ) (hγα : γ < α) {C : ℝ≥0}
    (hC : ∀ T : (Ω → ℝ) → (Ω → ℝ), (∀ x, MemLp x β ν → MemLp (T x) β ν) →
      (∀ x y, MemLp x β ν → MemLp y β ν →
        eLpNorm (T x - T y) β ν ≤ (1 : ℝ≥0) * eLpNorm (x - y) β ν) →
      (∀ x, MemLp x α ν → MemLp (T x) α ν ∧ eLpNorm (T x) α ν ≤ (1 : ℝ≥0) * eLpNorm x α ν) →
      ∀ x, MemLp x γ ν → MemLp (T x) γ ν ∧ eLpNorm (T x) γ ν ≤ C * eLpNorm x γ ν)
    (U : (Ω → ℝ) → (Ω → ℝ)) {M₀ M₁ s : ℝ≥0} (hs : 0 < s) (h₀ : M₀ ≤ s) (h₁ : M₁ ≤ s)
    (hUβ : ∀ x, MemLp x β ν → MemLp (U x) β ν)
    (hLβ : ∀ x y, MemLp x β ν → MemLp y β ν →
      eLpNorm (U x - U y) β ν ≤ M₀ * eLpNorm (x - y) β ν)
    (hUα : ∀ x, MemLp x α ν → MemLp (U x) α ν)
    (hLα : ∀ x y, MemLp x α ν → MemLp y α ν →
      eLpNorm (U x - U y) α ν ≤ M₁ * eLpNorm (x - y) α ν)
    {x y : Ω → ℝ} (hx : MemLp x γ ν) (hy : MemLp y γ ν) :
    MemLp (U x) γ ν ∧ eLpNorm (U x - U y) γ ν ≤ s * C * eLpNorm (x - y) γ ν := by
  have SB : ∀ {w : Ω → ℝ}, MemLp w α ν → ∀ {z : Ω → ℝ}, MemLp z γ ν →
      MemLp (U (z + w) - U w) γ ν ∧ eLpNorm (U (z + w) - U w) γ ν ≤ s * C * eLpNorm z γ ν :=
    fun hw _ hz ↦ shift_bound (hβγ.trans hγα).le hC U hs h₀ h₁ hUβ hLβ hUα hLα hw hz
  refine ⟨by simpa using (SB MemLp.zero hx).1.of_sub_of_mono_exponent (hUα 0 MemLp.zero) hγα.le,
    eLpNorm_sub_le_of_forall_simpleFunc hγ hγα.ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top)
      (fun x hx ↦ (hUβ x (hx.mono_exponent hβγ.le)).1)
      (fun w _ hz ↦ (SB (w.memLp_of_isFiniteMeasure α ν) hz).2) hx hy⟩

/-- **Lipschitz nonlinear interpolation.** On a finite measure space, for `0 < β < γ < α ≤ ∞`
with `1 ≤ γ` there is a constant `C` such that every operator that maps `L^β` to `L^β` and `L^α`
to `L^α` and is Lipschitz in both norms, with constants `M₀` and `M₁`, maps `L^γ` to `L^γ` and is
Lipschitz in `L^γ` with constant `C max(M₀, M₁)`. -/
theorem _root_.MeasureTheory.exists_lipschitz_eLpNorm_le (hβ0 : β ≠ 0) (hγ : 1 ≤ γ)
    (hβγ : β < γ) (hγα : γ < α) :
    ∃ C : ℝ≥0, ∀ (U : (Ω → ℝ) → (Ω → ℝ)) (M₀ M₁ : ℝ≥0),
      (∀ x, MemLp x β ν → MemLp (U x) β ν) →
      (∀ x y, MemLp x β ν → MemLp y β ν →
        eLpNorm (U x - U y) β ν ≤ M₀ * eLpNorm (x - y) β ν) →
      (∀ x, MemLp x α ν → MemLp (U x) α ν) →
      (∀ x y, MemLp x α ν → MemLp y α ν →
        eLpNorm (U x - U y) α ν ≤ M₁ * eLpNorm (x - y) α ν) →
      ∀ x y, MemLp x γ ν → MemLp y γ ν →
        MemLp (U x) γ ν ∧ eLpNorm (U x - U y) γ ν ≤ C * max M₀ M₁ * eLpNorm (x - y) γ ν := by
  obtain ⟨C, hC⟩ := exists_eLpNorm_le_of_lipschitz_uniform (ν := ν) hβ0 hβγ hγα 1 1
  refine ⟨C, fun U M₀ M₁ hUβ hLβ hUα hLα x y hx hy ↦ ?_⟩
  have key : ∀ s : ℝ≥0, max M₀ M₁ < s →
      MemLp (U x) γ ν ∧ eLpNorm (U x - U y) γ ν ≤ s * C * eLpNorm (x - y) γ ν :=
    fun s hs ↦ lipschitz_bound hγ hβγ hγα hC U (pos_of_gt hs) (max_lt_iff.1 hs).1.le
      (max_lt_iff.1 hs).2.le hUβ hLβ hUα hLα hx hy
  refine ⟨(key _ (lt_add_one _)).1, ?_⟩
  rw [mul_comm (C : ℝ≥0∞), mul_assoc]
  refine ENNReal.le_coe_mul_of_forall_lt
    (ENNReal.mul_ne_top ENNReal.coe_ne_top (hx.sub hy).eLpNorm_ne_top) fun s hs ↦ ?_
  rw [← mul_assoc]
  exact (key s hs).2

end MeasureTheory.NonlinearInterpolation
