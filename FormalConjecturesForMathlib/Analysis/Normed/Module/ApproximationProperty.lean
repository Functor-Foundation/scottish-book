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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Logic.Denumerable
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# The approximation property and the trace obstruction

* `ApproximationProperty 𝕜 E`: the identity of `E` is a limit, uniformly on compact sets, of
  continuous linear operators of finite rank (Grothendieck).
* `ApproximationProperty.not_of_trace`: the trace obstruction. A null sequence `vₚ` and functionals
  `xₚ` with `∑ ‖xₚ‖ < ∞`, `∑ₚ xₚ(v_b) vₚ = 0` for all `b` and `∑ₚ xₚ(vₚ) ≠ 0` give a closed subspace
  (the closed span of the `vₚ`) without the approximation property: the functional
  `T ↦ ∑ₚ xₚ(T vₚ)` vanishes on finite-rank operators and equals the nonzero trace at the identity.
  Its steps hold in any Banach space: `tsum_apply_smul_eq_zero_of_mem_closure` (the identity
  `∑ₚ xₚ(z) vₚ = 0` extends to the closed span), `summable_norm_comp_subtypeL` and
  `tsum_comp_subtypeL_apply_smul_eq_zero` (the data restricted to that span),
  `tsum_apply_eq_zero_of_finiteDimensional` (`∑ₚ yₚ(T wₚ) = 0` for `T` of finite rank, by
  `ContinuousLinearMap.exists_eq_sum_smul_of_finiteDimensional_range` and
  `hasSum_apply_mul_apply`), `norm_tsum_apply_le_of_finiteDimensional` (an operator of finite
  rank moving each `wₚ` by at most `ε` bounds `‖∑ₚ yₚ(wₚ)‖` by `ε ∑ ‖yₚ‖`) and
  `not_of_tsum_apply_ne_zero` (the obstruction inside a Banach space `X`: `∑ₚ yₚ(z) wₚ = 0`
  for all `z` and `∑ₚ yₚ(wₚ) ≠ 0`).
* `ApproximationProperty.exists_c0_subspace_not_of_trace`: the same with matrix data `M γ p`
  (columns in `c₀`, tending to `0`) and absolutely summable weights `W γ p`; the subspace lives in
  `C₀(ℕ, ℂ) = c₀` and is separable. Its steps: `exists_isClosed_isSeparable_not_of_trace` (the
  trace obstruction for countably many `vₚ`, with a separable closed span), `exists_c0_columns`
  (the columns of the matrix as a null sequence in `c₀`), `exists_summable_norm_weightC0` (the
  weights as norm-summable functionals on `c₀`), `tsum_apply_c0` (coordinates of a series in
  `c₀`), `tsum_tsum_mul_eq_tsum_prod` (iterated weighted sums as sums over `Γ × P`),
  `tsum_tsum_mul_mul_eq_tsum_prod` (its form for the condition `∑ₚ xₚ(v_b) vₚ = 0`) and
  `exists_c0_columns_weightC0` (both kinds of data at once, indexed by `ℕ ≃ Γ`).

With Davie's data (Funktor/Goose) this gives Enflo's theorem: `c₀` has a closed subspace without the
approximation property. Used for the bonus X1 of Problem 153 of the Scottish Book.
-/

@[expose] public section

open Filter Topology

/-- A normed space `E` has the **approximation property** (Grothendieck) if the identity can be
approximated uniformly on every compact set by continuous linear operators of finite rank. -/
def ApproximationProperty (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  ∀ K : Set E, IsCompact K → ∀ ε > 0, ∃ T : E →L[𝕜] E,
    FiniteDimensional 𝕜 (LinearMap.range (T : E →ₗ[𝕜] E)) ∧ ∀ x ∈ K, ‖T x - x‖ ≤ ε

namespace ApproximationProperty

/-- Finite-dimensional spaces have the approximation property (take `T = id`). -/
theorem of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] : ApproximationProperty 𝕜 E :=
  fun _ _ ε hε ↦ ⟨ContinuousLinearMap.id 𝕜 E, inferInstance, fun x _ ↦ by simpa using hε.le⟩

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X] {P : Type*}

/-- `∑ₚ yₚ(x) wₚ` converges absolutely when `‖wₚ‖ ≤ B` and `∑ ‖yₚ‖ < ∞`. -/
lemma summable_apply_smul (w : P → X) (y : P → X →L[𝕜] 𝕜) {B : ℝ} (hw : ∀ p, ‖w p‖ ≤ B)
    (hy : Summable fun p ↦ ‖y p‖) (x : X) : Summable fun p ↦ y p x • w p := by
  refine Summable.of_norm_bounded (hy.mul_right (‖x‖ * B)) fun p ↦ ?_
  rw [norm_smul]
  calc ‖y p x‖ * ‖w p‖ ≤ (‖y p‖ * ‖x‖) * B :=
        mul_le_mul ((y p).le_opNorm x) (hw p) (norm_nonneg _) (by positivity)
    _ = ‖y p‖ * (‖x‖ * B) := by ring

omit [CompleteSpace X] in
/-- A continuous linear map `T` of finite rank is a finite sum `T x = ∑ₖ φₖ(x) uₖ` of rank-one
maps, with continuous functionals `φₖ` (coordinates in a basis `uₖ` of the range). -/
theorem _root_.ContinuousLinearMap.exists_eq_sum_smul_of_finiteDimensional_range {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] (T : X →L[𝕜] Y)
    (hT : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] Y))) :
    ∃ (n : ℕ) (φ : Fin n → X →L[𝕜] 𝕜) (u : Fin n → Y), ∀ x, T x = ∑ k, φ k x • u k := by
  set R := LinearMap.range (T : X →ₗ[𝕜] Y)
  let b := Module.finBasis 𝕜 R
  let Tr : X →L[𝕜] R := T.codRestrict R fun x ↦ LinearMap.mem_range_self _ x
  refine ⟨_, fun k ↦ (LinearMap.toContinuousLinearMap (b.coord k)).comp Tr, fun k ↦ b k,
    fun x ↦ ?_⟩
  have h := congrArg Subtype.val (b.sum_repr (Tr x))
  simp only [Submodule.coe_sum, Submodule.coe_smul] at h
  rw [show T x = (Tr x : Y) from rfl, ← h]
  rfl

/-- A functional `φ` applied to the series `∑ₚ yₚ(u) wₚ`: the series `∑ₚ φ(wₚ) yₚ(u)` converges to
`φ (∑ₚ yₚ(u) wₚ)` when `‖wₚ‖ ≤ B` and `∑ ‖yₚ‖ < ∞`. -/
lemma hasSum_apply_mul_apply (w : P → X) (y : P → X →L[𝕜] 𝕜) {B : ℝ} (hw : ∀ p, ‖w p‖ ≤ B)
    (hy : Summable fun p ↦ ‖y p‖) (φ : X →L[𝕜] 𝕜) (u : X) :
    HasSum (fun p ↦ φ (w p) * y p u) (φ (∑' p, y p u • w p)) := by
  simpa [smul_eq_mul, mul_comm] using φ.hasSum (summable_apply_smul w y hw hy u).hasSum

/-- If `∑ₚ yₚ(x) wₚ = 0` for every `x`, then `∑ₚ yₚ(T wₚ) = 0` for every operator `T` of finite
rank (`tr (T A) = tr (A T)` for the nuclear operator `A = ∑ₚ yₚ ⊗ wₚ = 0`). -/
theorem tsum_apply_eq_zero_of_finiteDimensional (w : P → X) (y : P → X →L[𝕜] 𝕜) {B : ℝ}
    (hw : ∀ p, ‖w p‖ ≤ B) (hy : Summable fun p ↦ ‖y p‖) (hZ : ∀ x : X, ∑' p, y p x • w p = 0)
    (T : X →L[𝕜] X) (hT : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] X))) :
    ∑' p, y p (T (w p)) = 0 := by
  obtain ⟨n, φ, u, hdec⟩ := T.exists_eq_sum_smul_of_finiteDimensional_range hT
  have h : ∀ k, HasSum (fun p ↦ φ k (w p) * y p (u k)) 0 := fun k ↦ by
    simpa [hZ] using hasSum_apply_mul_apply w y hw hy (φ k) (u k)
  simpa [hdec, smul_eq_mul] using (hasSum_sum fun k (_ : k ∈ Finset.univ) ↦ h k).tsum_eq

omit [CompleteSpace X] in
/-- `∑ₚ yₚ(uₚ)` converges absolutely when `‖uₚ‖ ≤ C` and `∑ ‖yₚ‖ < ∞`. -/
lemma summable_apply_of_norm_le (y : P → X →L[𝕜] 𝕜) (hy : Summable fun p ↦ ‖y p‖) {u : P → X}
    {C : ℝ} (hu : ∀ p, ‖u p‖ ≤ C) : Summable fun p ↦ y p (u p) :=
  Summable.of_norm_bounded (hy.mul_right C) fun p ↦
    ((y p).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hu p) (norm_nonneg _))

/-- If `∑ₚ yₚ(x) wₚ = 0` for every `x` and an operator `T` of finite rank moves every `wₚ` by at
most `ε`, then `‖∑ₚ yₚ(wₚ)‖ ≤ (∑ₚ aₚ) ε` for any summable bounds `‖yₚ‖ ≤ aₚ`. -/
theorem norm_tsum_apply_le_of_finiteDimensional (w : P → X) (y : P → X →L[𝕜] 𝕜) {B : ℝ}
    (hw : ∀ p, ‖w p‖ ≤ B) {a : P → ℝ} (ha : Summable a) (hya : ∀ p, ‖y p‖ ≤ a p)
    (hZ : ∀ x : X, ∑' p, y p x • w p = 0) (T : X →L[𝕜] X)
    (hT : FiniteDimensional 𝕜 (LinearMap.range (T : X →ₗ[𝕜] X))) {ε : ℝ}
    (hTw : ∀ p, ‖T (w p) - w p‖ ≤ ε) : ‖∑' p, y p (w p)‖ ≤ (∑' p, a p) * ε := by
  have hy : Summable fun p ↦ ‖y p‖ := ha.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hya
  have hsub : ∑' p, y p (w p) = ∑' p, y p (w p - T (w p)) := by
    simp_rw [map_sub]
    rw [(summable_apply_of_norm_le y hy hw).tsum_sub (summable_apply_of_norm_le y hy fun p ↦
      (T.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hw p) (norm_nonneg _))),
      tsum_apply_eq_zero_of_finiteDimensional w y hw hy hZ T hT, sub_zero]
  rw [hsub]
  refine tsum_of_norm_bounded (ha.hasSum.mul_right ε) fun p ↦ ((y p).le_opNorm _).trans ?_
  rw [norm_sub_rev]
  exact mul_le_mul (hya p) (hTw p) (norm_nonneg _) ((norm_nonneg _).trans (hya p))

/-- If `∑ₚ xₚ(v_b) vₚ = 0` for every `b`, the same holds for every `z` in the closed linear span
of the `vₚ` (by continuity of the nuclear operator `∑ₚ xₚ ⊗ vₚ`). -/
theorem tsum_apply_smul_eq_zero_of_mem_closure (v : P → X) (x : P → X →L[𝕜] 𝕜) {B : ℝ}
    (hB : ∀ p, ‖v p‖ ≤ B) (hx : Summable fun p ↦ ‖x p‖) (hZ : ∀ b, ∑' p, x p (v b) • v p = 0)
    {z : X} (hz : z ∈ (Submodule.span 𝕜 (Set.range v)).topologicalClosure) :
    ∑' p, x p z • v p = 0 := by
  have hsumA : Summable fun p ↦ (x p).smulRight (v p) := by
    refine Summable.of_norm_bounded (hx.mul_right B) fun p ↦ ?_
    rw [ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_mul_of_nonneg_left (hB p) (norm_nonneg _)
  set A : X →L[𝕜] X := ∑' p, (x p).smulRight (v p)
  have hA : ∀ z, A z = ∑' p, x p z • v p := fun z ↦ by
    simpa using (ContinuousLinearMap.apply 𝕜 X z).map_tsum hsumA
  rw [← hA]
  refine Submodule.topologicalClosure_minimal _ ?_ A.isClosed_ker hz
  rw [Submodule.span_le]
  rintro _ ⟨b, rfl⟩
  simp [hA, hZ b]

/-- **Trace obstruction, intrinsic form.** Let `wₚ → 0` in a Banach space `X` and let `yₚ` be
functionals with `∑ ‖yₚ‖ < ∞`. If `∑ₚ yₚ(z) wₚ = 0` for every `z` and `∑ₚ yₚ(wₚ) ≠ 0`, then `X`
does not have the approximation property. -/
theorem not_of_tsum_apply_ne_zero (w : P → X) (y : P → X →L[𝕜] 𝕜)
    (hw : Tendsto w cofinite (𝓝 0)) (hy : Summable fun p ↦ ‖y p‖)
    (hZ : ∀ z : X, ∑' p, y p z • w p = 0) (hT : ∑' p, y p (w p) ≠ 0) :
    ¬ ApproximationProperty 𝕜 X := by
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖w p‖ ≤ B := by
    obtain ⟨B, hB⟩ := hw.norm.bddAbove_range_of_cofinite
    exact ⟨B, fun p ↦ hB ⟨p, rfl⟩⟩
  -- an operator of finite rank close to the identity on `{0} ∪ {wₚ}` bounds the trace
  intro hAP
  set τ := ∑' p, y p (w p)
  set S := ∑' p, ‖y p‖
  have hS : 0 ≤ S := tsum_nonneg fun _ ↦ norm_nonneg _
  have hτ : 0 < ‖τ‖ := norm_pos_iff.2 hT
  set ε := ‖τ‖ / (2 * (S + 1))
  obtain ⟨T, hTf, hTK⟩ := hAP _ hw.isCompact_insert_range_of_cofinite ε (by positivity)
  have key : ‖τ‖ ≤ S * ε := norm_tsum_apply_le_of_finiteDimensional w y hB hy (fun _ ↦ le_rfl)
    hZ T hTf fun p ↦ hTK _ (Set.mem_insert_of_mem _ ⟨p, rfl⟩)
  have : S * ε < ‖τ‖ := by
    rw [show S * ε = ‖τ‖ * (S / (2 * (S + 1))) by simp only [ε]; field_simp]
    refine mul_lt_of_lt_one_right hτ ?_
    rw [div_lt_one (by positivity)]
    linarith
  linarith

omit [CompleteSpace X] in
/-- Restricting norm-summable functionals to a subspace keeps them norm-summable. -/
lemma summable_norm_comp_subtypeL (V : Submodule 𝕜 X) (x : P → X →L[𝕜] 𝕜)
    (hx : Summable fun p ↦ ‖x p‖) : Summable fun p ↦ ‖(x p).comp V.subtypeL‖ :=
  hx.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun p ↦ ((x p).opNorm_comp_le _).trans
    (mul_le_of_le_one_right (norm_nonneg _) (Submodule.norm_subtypeL_le V))

omit [CompleteSpace X] in
/-- If `∑ₚ xₚ(z) wₚ = 0` in `X` for vectors `wₚ` of a complete subspace `V`, the same identity
holds in `V` for the functionals `xₚ` restricted to `V`. -/
theorem tsum_comp_subtypeL_apply_smul_eq_zero (V : Submodule 𝕜 X) [CompleteSpace V] (w : P → V)
    (x : P → X →L[𝕜] 𝕜) {B : ℝ} (hw : ∀ p, ‖w p‖ ≤ B) (hx : Summable fun p ↦ ‖x p‖) {z : V}
    (hz : ∑' p, x p z • (w p : X) = 0) : ∑' p, (x p).comp V.subtypeL z • w p = 0 := by
  apply Subtype.ext
  rw [show ((∑' p, (x p).comp V.subtypeL z • w p : V) : X) =
      V.subtypeL (∑' p, (x p).comp V.subtypeL z • w p) from rfl,
    V.subtypeL.map_tsum (summable_apply_smul w _ hw (summable_norm_comp_subtypeL V x hx) z)]
  simpa using hz

/-- **Trace obstruction to the approximation property.** Let `vₚ → 0` in a Banach space `E` and
let `xₚ` be functionals with `∑ ‖xₚ‖ < ∞`. If `∑ₚ xₚ(v_b) vₚ = 0` for every `b` and
`∑ₚ xₚ(vₚ) ≠ 0`, then the closed linear span of the `vₚ` does not have the approximation
property. -/
theorem not_of_trace {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [CompleteSpace E] (v : P → E) (x : P → E →L[𝕜] 𝕜) (hv : Tendsto v cofinite (𝓝 0))
    (hx : Summable fun p ↦ ‖x p‖) (hZ : ∀ b, ∑' p, x p (v b) • v p = 0)
    (hT : ∑' p, x p (v p) ≠ 0) :
    ¬ ApproximationProperty 𝕜 (Submodule.span 𝕜 (Set.range v)).topologicalClosure := by
  set X := (Submodule.span 𝕜 (Set.range v)).topologicalClosure
  have : CompleteSpace X := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  obtain ⟨B, hB⟩ : ∃ B, ∀ p, ‖v p‖ ≤ B := by
    obtain ⟨B, hB⟩ := hv.norm.bddAbove_range_of_cofinite
    exact ⟨B, fun p ↦ hB ⟨p, rfl⟩⟩
  -- the data restricted to `X`
  let w : P → X := fun p ↦
    ⟨v p, Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨p, rfl⟩)⟩
  refine not_of_tsum_apply_ne_zero w _ ?_ (summable_norm_comp_subtypeL X x hx)
    (fun z ↦ tsum_comp_subtypeL_apply_smul_eq_zero X w x hB hx
      (tsum_apply_smul_eq_zero_of_mem_closure v x hB hx hZ z.2)) hT
  rw [tendsto_subtype_rng]
  simpa using hv

/-- **Trace obstruction, existential form.** For countably many `vₚ → 0` and functionals `xₚ` with
`∑ ‖xₚ‖ < ∞`, `∑ₚ xₚ(v_b) vₚ = 0` for every `b` and `∑ₚ xₚ(vₚ) ≠ 0`, the Banach space `E` has a
closed separable subspace without the approximation property (the closed span of the `vₚ`). -/
theorem exists_isClosed_isSeparable_not_of_trace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [CompleteSpace E] [TopologicalSpace.SeparableSpace 𝕜] [Countable P]
    (v : P → E) (x : P → E →L[𝕜] 𝕜) (hv : Tendsto v cofinite (𝓝 0))
    (hx : Summable fun p ↦ ‖x p‖) (hZ : ∀ b, ∑' p, x p (v b) • v p = 0)
    (hT : ∑' p, x p (v p) ≠ 0) :
    ∃ X : Submodule 𝕜 E, IsClosed (X : Set E) ∧
      TopologicalSpace.IsSeparable (X : Set E) ∧ ¬ ApproximationProperty 𝕜 X := by
  refine ⟨_, Submodule.isClosed_topologicalClosure _, ?_, not_of_trace v x hv hx hZ hT⟩
  rw [Submodule.topologicalClosure_coe, TopologicalSpace.isSeparable_closure]
  exact (Set.countable_range v).isSeparable.span

/-! ### Subspaces of `c₀` -/

section C0

open ZeroAtInfty

/-- Coordinates of an element of `c₀` are bounded by its norm. -/
lemma norm_apply_le_c0 (f : C₀(ℕ, ℂ)) (n : ℕ) : ‖f n‖ ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact f.toBCF.norm_coe_le_norm n

/-- The norm of an element of `c₀` is the supremum of its coordinates. -/
lemma norm_c0_le {f : C₀(ℕ, ℂ)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ n, ‖f n‖ ≤ C) : ‖f‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
  exact (BoundedContinuousFunction.norm_le hC).2 h

/-- Evaluation at `n` as a continuous linear functional on `c₀`. -/
noncomputable def evalC0 (n : ℕ) : C₀(ℕ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f n, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun f ↦ by simpa using norm_apply_le_c0 f n

/-- A sequence tending to zero along the cofinite filter, as an element of `c₀`. -/
def mkC0 (f : ℕ → ℂ) (hf : Tendsto f cofinite (𝓝 0)) : C₀(ℕ, ℂ) :=
  ⟨⟨f, continuous_of_discreteTopology⟩, by rwa [cocompact_eq_cofinite]⟩

@[simp] lemma mkC0_apply (f : ℕ → ℂ) (hf : Tendsto f cofinite (𝓝 0)) (n : ℕ) :
    mkC0 f hf n = f n := rfl

/-- The functional `f ↦ ∑ₙ wₙ f(n)` on `c₀` for a summable weight `w`. -/
noncomputable def weightC0 (w : ℕ → ℂ) (hw : Summable fun n ↦ ‖w n‖) : C₀(ℕ, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∑' n, w n * f n
      map_add' := fun f g ↦ by
        have hs : ∀ h : C₀(ℕ, ℂ), Summable fun n ↦ w n * h n := fun h ↦
          Summable.of_norm_bounded (hw.mul_right ‖h‖) fun n ↦ by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_apply_le_c0 h n) (norm_nonneg _)
        simp only [ZeroAtInftyContinuousMap.add_apply, mul_add]
        exact (hs f).tsum_add (hs g)
      map_smul' := fun c f ↦ by
        simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [← tsum_mul_left]
        exact tsum_congr fun n ↦ by ring }
    (∑' n, ‖w n‖) fun f ↦ by
      refine tsum_of_norm_bounded ((hw.hasSum).mul_right ‖f‖) fun n ↦ ?_
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_apply_le_c0 f n) (norm_nonneg _)

lemma weightC0_apply (w : ℕ → ℂ) (hw : Summable fun n ↦ ‖w n‖) (f : C₀(ℕ, ℂ)) :
    weightC0 w hw f = ∑' n, w n * f n := rfl

lemma norm_weightC0_le (w : ℕ → ℂ) (hw : Summable fun n ↦ ‖w n‖) :
    ‖weightC0 w hw‖ ≤ ∑' n, ‖w n‖ :=
  LinearMap.mkContinuous_norm_le _ (tsum_nonneg fun _ ↦ norm_nonneg _) _

/-- Iterated sums in the order `p`, then `γ`, of an absolutely summable family on `Γ × P`. -/
lemma tsum_tsum_swap_eq {Γ P : Type*} (F : Γ × P → ℂ) (hF : Summable F) :
    ∑' p, ∑' γ, F (γ, p) = ∑' q, F q := by
  rw [hF.tsum_prod]
  exact Summable.tsum_comm (f := fun γ p ↦ F (γ, p)) hF

/-- A function whose norm is eventually at most every `ε > 0` tends to `0`. -/
theorem _root_.tendsto_zero_of_forall_eventually_norm_le {ι F : Type*} [SeminormedAddGroup F]
    {l : Filter ι} {f : ι → F} (h : ∀ ε > 0, ∀ᶠ i in l, ‖f i‖ ≤ ε) : Tendsto f l (𝓝 0) :=
  NormedAddGroup.tendsto_nhds_zero.2 fun ε hε ↦
    (h (ε / 2) (by positivity)).mono fun _ hi ↦ hi.trans_lt (by linarith)

/-- An absolutely summable family times a bounded family is summable. -/
theorem _root_.summable_mul_of_norm_le {ι R : Type*} [NormedRing R] [CompleteSpace R] {w g : ι → R}
    (hw : Summable fun i ↦ ‖w i‖) {C : ℝ} (hg : ∀ i, ‖g i‖ ≤ C) : Summable fun i ↦ w i * g i :=
  Summable.of_norm_bounded (hw.mul_right C) fun i ↦
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hg i) (norm_nonneg _))

/-- Coordinates of a convergent series in `c₀` are the series of the coordinates. -/
lemma tsum_apply_c0 {P : Type*} {f : P → C₀(ℕ, ℂ)} (hf : Summable f) (n : ℕ) :
    (∑' p, f p) n = ∑' p, f p n :=
  (evalC0 n).map_tsum hf

/-- **Fubini for weighted sums.** For an absolutely summable `W` on `Γ × P` and a bounded `F`, the
iterated sum `∑ₚ ∑_γ W γ p * F γ p` is the sum over `Γ × P`. -/
lemma tsum_tsum_mul_eq_tsum_prod {Γ P : Type*} {W F : Γ → P → ℂ}
    (hW : Summable fun q : Γ × P ↦ ‖W q.1 q.2‖) {C : ℝ} (hF : ∀ γ p, ‖F γ p‖ ≤ C) :
    ∑' p, ∑' γ, W γ p * F γ p = ∑' q : Γ × P, W q.1 q.2 * F q.1 q.2 :=
  tsum_tsum_swap_eq (fun q ↦ W q.1 q.2 * F q.1 q.2) (summable_mul_of_norm_le hW fun _ ↦ hF _ _)

/-- The columns `n ↦ M n p` of a bounded matrix whose rows and columns tend to `0` uniformly are
elements `vₚ` of `c₀`, bounded by the same constant and tending to `0`. -/
lemma exists_c0_columns {P : Type*} (M : ℕ → P → ℂ) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ n p, ‖M n p‖ ≤ B) (hrow : ∀ ε > 0, ∀ᶠ n in cofinite, ∀ p, ‖M n p‖ ≤ ε)
    (hcol : ∀ ε > 0, ∀ᶠ p in cofinite, ∀ n, ‖M n p‖ ≤ ε) :
    ∃ v : P → C₀(ℕ, ℂ), (∀ p, ‖v p‖ ≤ B) ∧ Tendsto v cofinite (𝓝 0) ∧ ∀ p n, v p n = M n p := by
  refine ⟨fun p ↦ mkC0 (M · p) (tendsto_zero_of_forall_eventually_norm_le fun ε hε ↦
    (hrow ε hε).mono fun _ hn ↦ hn p), fun p ↦ norm_c0_le hB0 fun n ↦ hB n p,
    tendsto_zero_of_forall_eventually_norm_le fun ε hε ↦ ?_, fun _ _ ↦ rfl⟩
  exact (hcol ε hε).mono fun _ hp ↦ norm_c0_le hε.le hp

/-- Absolutely summable weights `W n p` on `ℕ × P` give functionals `xₚ(f) = ∑ₙ W n p * f n` on
`c₀` with `∑ ‖xₚ‖ < ∞`. -/
lemma exists_summable_norm_weightC0 {P : Type*} (W : ℕ → P → ℂ)
    (hW : Summable fun q : ℕ × P ↦ ‖W q.1 q.2‖) :
    ∃ x : P → C₀(ℕ, ℂ) →L[ℂ] ℂ, (Summable fun p ↦ ‖x p‖) ∧
      ∀ p f, x p f = ∑' n, W n p * f n := by
  have hWp : ∀ p, Summable fun n ↦ ‖W n p‖ := fun p ↦
    hW.comp_injective (i := fun n ↦ (n, p)) fun _ _ h ↦ (Prod.ext_iff.1 h).1
  refine ⟨fun p ↦ weightC0 (W · p) (hWp p), ?_, fun _ _ ↦ rfl⟩
  exact hW.prod_symm.prod.of_nonneg_of_le (fun p ↦ norm_nonneg (weightC0 (W · p) (hWp p)))
    fun p ↦ norm_weightC0_le _ _

/-- **Fubini for the trace condition.** For an absolutely summable `W` on `Γ × P` and a bounded
`M`, `∑ₚ (∑_γ W γ p * M γ b) * M a p = ∑_{(γ, p)} W γ p * M a p * M γ b`. -/
lemma tsum_tsum_mul_mul_eq_tsum_prod {Γ P : Type*} {W M : Γ → P → ℂ}
    (hW : Summable fun q : Γ × P ↦ ‖W q.1 q.2‖) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ γ p, ‖M γ p‖ ≤ B) (a : Γ) (b : P) :
    ∑' p, (∑' γ, W γ p * M γ b) * M a p = ∑' q : Γ × P, W q.1 q.2 * M a q.2 * M q.1 b := by
  simp only [← tsum_mul_right]
  refine (tsum_congr fun p ↦ tsum_congr fun γ ↦ ?_).trans
    ((tsum_tsum_mul_eq_tsum_prod (F := fun γ p ↦ M a p * M γ b) hW fun γ p ↦
      (norm_mul_le _ _).trans (mul_le_mul (hB a p) (hB γ b) (norm_nonneg _) hB0)).trans
        (tsum_congr fun q ↦ (mul_assoc _ _ _).symm))
  ring

/-- Matrix data indexed by `Γ ≃ ℕ` in `c₀`: the columns of a matrix `M` bounded by `B` whose rows
and columns tend to `0` uniformly, and absolutely summable weights `W`, give a null sequence `vₚ`
in `c₀` bounded by `B` and functionals `xₚ` with `∑ ‖xₚ‖ < ∞`, `vₚ(n) = M (e n) p` and
`xₚ(v_b) = ∑_γ W γ p * M γ b`. -/
lemma exists_c0_columns_weightC0 {Γ P : Type*} (e : ℕ ≃ Γ) (M W : Γ → P → ℂ) {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ γ p, ‖M γ p‖ ≤ B) (hrow : ∀ ε > 0, ∀ᶠ γ in cofinite, ∀ p, ‖M γ p‖ ≤ ε)
    (hcol : ∀ ε > 0, ∀ᶠ p in cofinite, ∀ γ, ‖M γ p‖ ≤ ε)
    (hW : Summable fun q : Γ × P ↦ ‖W q.1 q.2‖) :
    ∃ (v : P → C₀(ℕ, ℂ)) (x : P → C₀(ℕ, ℂ) →L[ℂ] ℂ), (∀ p, ‖v p‖ ≤ B) ∧
      Tendsto v cofinite (𝓝 0) ∧ (Summable fun p ↦ ‖x p‖) ∧ (∀ p n, v p n = M (e n) p) ∧
      ∀ p b, x p (v b) = ∑' γ, W γ p * M γ b := by
  obtain ⟨v, hvB, hv, hve⟩ := exists_c0_columns (fun n p ↦ M (e n) p) hB0 (fun n p ↦ hB _ p)
    (fun ε hε ↦ e.injective.tendsto_cofinite.eventually (hrow ε hε))
    (fun ε hε ↦ (hcol ε hε).mono fun _ hp _ ↦ hp _)
  obtain ⟨x, hxs, hx⟩ := exists_summable_norm_weightC0 (fun n p ↦ W (e n) p)
    (hW.comp_injective (e.prodCongr (Equiv.refl P)).injective)
  refine ⟨v, x, hvB, hv, hxs, hve, fun p b ↦ ?_⟩
  simpa only [hx, hve] using e.tsum_eq fun γ ↦ W γ p * M γ b

/-- **No AP in `c₀` from trace data.** Matrix data `M` (columns in `c₀`, tending to `0`) and
absolutely summable weights `W` with (Z) and (T) give a closed subspace of `c₀` without the
approximation property. -/
theorem exists_c0_subspace_not_of_trace {Γ P : Type*} [Countable Γ] [Infinite Γ] [Countable P]
    (M W : Γ → P → ℂ) (hM : ∃ B, ∀ γ p, ‖M γ p‖ ≤ B)
    (hrow : ∀ ε > 0, ∀ᶠ γ in cofinite, ∀ p, ‖M γ p‖ ≤ ε)
    (hcol : ∀ ε > 0, ∀ᶠ p in cofinite, ∀ γ, ‖M γ p‖ ≤ ε)
    (hW : Summable fun q : Γ × P ↦ ‖W q.1 q.2‖)
    (hZ : ∀ a b, ∑' q : Γ × P, W q.1 q.2 * M a q.2 * M q.1 b = 0)
    (hT : ∑' q : Γ × P, W q.1 q.2 * M q.1 q.2 ≠ 0) :
    ∃ X : Submodule ℂ C₀(ℕ, ℂ), IsClosed (X : Set C₀(ℕ, ℂ)) ∧
      TopologicalSpace.IsSeparable (X : Set C₀(ℕ, ℂ)) ∧ ¬ ApproximationProperty ℂ X := by
  obtain ⟨e⟩ : Nonempty (ℕ ≃ Γ) := nonempty_equiv_of_countable
  obtain ⟨B, hB0, hB⟩ : ∃ B, 0 ≤ B ∧ ∀ γ p, ‖M γ p‖ ≤ B := hM.elim fun B hB ↦
    ⟨max B 0, le_max_right _ _, fun γ p ↦ (hB γ p).trans (le_max_left _ _)⟩
  obtain ⟨v, x, hvB, hv, hxs, hve, hxv⟩ := exists_c0_columns_weightC0 e M W hB0 hB hrow hcol hW
  refine exists_isClosed_isSeparable_not_of_trace v x hv hxs (fun b ↦ ?_) ?_
  · ext n
    rw [ZeroAtInftyContinuousMap.zero_apply, tsum_apply_c0 (summable_apply_smul v x hvB hxs _),
      ← hZ (e n) b, ← tsum_tsum_mul_mul_eq_tsum_prod hW hB0 hB]
    simp only [ZeroAtInftyContinuousMap.smul_apply, smul_eq_mul, hve, hxv]
  · rwa [(tsum_congr fun p ↦ hxv p p).trans (tsum_tsum_mul_eq_tsum_prod hW hB)]

end C0

end ApproximationProperty
