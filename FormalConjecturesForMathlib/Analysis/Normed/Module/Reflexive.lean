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

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import FormalConjecturesForMathlib.Analysis.Normed.Module.SeparableDual

/-!
# Reflexive normed spaces

A normed space is reflexive (`NormedSpace.IsReflexive`) if the canonical map into its bidual
(`NormedSpace.inclusionInDoubleDual`) is surjective. We prove:

* reflexivity is invariant under continuous linear equivalences (`IsReflexive.of_equiv`);
* a product of two reflexive spaces is reflexive (`IsReflexive.prod`);
* finite-dimensional spaces over `ℝ` or `ℂ` are reflexive (`isReflexive_of_finiteDimensional`);
* an `ℓ²`-sum of reflexive spaces over `ℝ` or `ℂ` is reflexive (`isReflexive_lp`): every
  functional on `ℓ²` is the norm-convergent sum of its coordinate functionals
  (`hasSum_comp_single_comp_lpEval`), whose norms are square summable
  (`sum_sq_norm_comp_single_le`, tested on `∑ i ∈ s, lp.single 2 i (a i • x i)`, see
  `norm_sum_single_smul_le`, `sum_mul_re_apply_single_le` and
  `Real.le_of_forall_pos_sub_mul_le`); a bidual element is represented on each coordinate
  (`IsReflexive.exists_forall_apply_eq_comp`) by a square summable family
  (`sum_sq_norm_le_of_forall_apply_eq`); both bounds end with `Real.le_sq_of_le_mul_sqrt`;
* a separable reflexive space over `ℝ` or `ℂ` has a separable dual
  (`IsReflexive.separableSpace_strongDual`);
* an `ℓᵖ`-sum (`p ≠ ∞`) of countably many separable normed groups is separable
  (`lp.separableSpace_of_ne_top`, instance `lp.separableSpace` under `[Fact (p ≠ ∞)]`).
-/

@[expose] public section

open Filter Topology

noncomputable section

namespace NormedSpace

/-- A normed space is reflexive if the canonical map into its bidual is surjective. -/
def IsReflexive (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E]
    [NormedSpace 𝕜 E] : Prop :=
  Function.Surjective (inclusionInDoubleDual 𝕜 E)

section General

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Reflexivity is invariant under continuous linear equivalences. -/
theorem IsReflexive.of_equiv (e : E ≃L[𝕜] F) (hE : IsReflexive 𝕜 E) : IsReflexive 𝕜 F := by
  intro Φ
  obtain ⟨x, hx⟩ := hE (Φ.comp (ContinuousLinearMap.precomp 𝕜 (e.symm : F →L[𝕜] E)))
  refine ⟨e x, ContinuousLinearMap.ext fun g => ?_⟩
  have := congrArg (fun ψ => ψ (g.comp (e : E →L[𝕜] F))) hx
  simp only [dual_def, ContinuousLinearMap.comp_apply] at this
  rw [dual_def, show e x = (e : E →L[𝕜] F) x from rfl, this]
  congr 1
  ext z
  simp

open ContinuousLinearMap in
/-- A product of two reflexive spaces is reflexive. -/
theorem IsReflexive.prod (hE : IsReflexive 𝕜 E) (hF : IsReflexive 𝕜 F) :
    IsReflexive 𝕜 (E × F) := by
  intro Φ
  obtain ⟨x, hx⟩ := hE (Φ.comp (precomp 𝕜 (fst 𝕜 E F)))
  obtain ⟨y, hy⟩ := hF (Φ.comp (precomp 𝕜 (snd 𝕜 E F)))
  refine ⟨(x, y), ContinuousLinearMap.ext fun G => ?_⟩
  have hG : G = precomp 𝕜 (fst 𝕜 E F) (G.comp (inl 𝕜 E F)) +
      precomp 𝕜 (snd 𝕜 E F) (G.comp (inr 𝕜 E F)) := by
    refine ContinuousLinearMap.ext fun ⟨a, b⟩ => ?_
    simp [← map_add]
  have h1 := congrArg (fun ψ => ψ (G.comp (ContinuousLinearMap.inl 𝕜 E F))) hx
  have h2 := congrArg (fun ψ => ψ (G.comp (ContinuousLinearMap.inr 𝕜 E F))) hy
  simp only [dual_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply] at h1 h2
  conv_rhs => rw [hG, map_add, ← h1, ← h2]
  rw [dual_def, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

/-- In a reflexive space, the functional `g ↦ Φ (g ∘L T)` on `StrongDual 𝕜 E` is evaluation at
some point of `E`, for every `Φ` in the bidual of `F` and every `T : F →L[𝕜] E`. -/
theorem IsReflexive.exists_forall_apply_eq_comp (hE : IsReflexive 𝕜 E)
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 F)) (T : F →L[𝕜] E) :
    ∃ x : E, ∀ g : StrongDual 𝕜 E, g x = Φ (g.comp T) := by
  obtain ⟨x, hx⟩ := hE (Φ.comp (ContinuousLinearMap.precomp 𝕜 T))
  exact ⟨x, fun g => by simpa [dual_def] using congrArg (fun ψ => ψ g) hx⟩

end General

section FiniteDimensional

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

/-- A finite-dimensional normed space over `ℝ` or `ℂ` is reflexive. -/
theorem isReflexive_of_finiteDimensional : IsReflexive 𝕜 E := by
  have hinj : Function.Injective (inclusionInDoubleDual 𝕜 E) :=
    (inclusionInDoubleDualLi 𝕜 (E := E)).injective
  have e1 : StrongDual 𝕜 E ≃ₗ[𝕜] Module.Dual 𝕜 E := LinearMap.toContinuousLinearMap.symm
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 E) := LinearEquiv.finiteDimensional e1.symm
  have e2 : StrongDual 𝕜 (StrongDual 𝕜 E) ≃ₗ[𝕜] Module.Dual 𝕜 (StrongDual 𝕜 E) :=
    LinearMap.toContinuousLinearMap.symm
  have h1 : Module.finrank 𝕜 (StrongDual 𝕜 E) = Module.finrank 𝕜 E := by
    rw [e1.finrank_eq, Subspace.dual_finrank_eq]
  have h2 : Module.finrank 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) = Module.finrank 𝕜 E := by
    rw [e2.finrank_eq, Subspace.dual_finrank_eq, h1]
  have : FiniteDimensional 𝕜 (StrongDual 𝕜 (StrongDual 𝕜 E)) :=
    LinearEquiv.finiteDimensional e2.symm
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := 𝕜) (V := E)
    (V₂ := StrongDual 𝕜 (StrongDual 𝕜 E)) h2.symm
    (f := (inclusionInDoubleDual 𝕜 E : E →ₗ[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)))).1 hinj

end FiniteDimensional

/-- If `0 ≤ a` and `a ≤ c * √a`, then `a ≤ c ^ 2`. -/
theorem _root_.Real.le_sq_of_le_mul_sqrt {a c : ℝ} (ha : 0 ≤ a) (h : a ≤ c * √a) : a ≤ c ^ 2 := by
  rcases ha.eq_or_lt with rfl | ha'
  · positivity
  have hs : 0 < √a := Real.sqrt_pos.2 ha'
  have hc : √a ≤ c := le_of_mul_le_mul_right (by rwa [Real.mul_self_sqrt ha]) hs
  calc a = √a ^ 2 := (Real.sq_sqrt ha).symm
    _ ≤ c ^ 2 := pow_le_pow_left₀ hs.le hc 2

section lp

open scoped ENNReal ComplexConjugate
open RCLike

variable {𝕜 ι : Type*} [RCLike 𝕜] [DecidableEq ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace 𝕜 (E i)]

omit [DecidableEq ι] in
/-- Evaluation at a coordinate, as a continuous linear map on `ℓ²` (Mathlib's `lp.evalCLM`). -/
abbrev lpEval (i : ι) : lp E 2 →L[𝕜] E i := lp.evalCLM 𝕜 E 2 i

omit [DecidableEq ι] in
/-- `lpEval i f` is the `i`-th coordinate of `f`. -/
@[simp] theorem lpEval_apply (i : ι) (f : lp E 2) : lpEval (𝕜 := 𝕜) i f = f i := rfl

omit [DecidableEq ι] [∀ i, NormedSpace 𝕜 (E i)] in
/-- Finite partial sums of `‖f i‖ ^ 2` are bounded by `‖f‖ ^ 2` (`lp.sum_rpow_le_norm_rpow`
at `p = 2`). -/
theorem sum_sq_norm_apply_le (f : lp E 2) (s : Finset ι) :
    ∑ i ∈ s, ‖f i‖ ^ 2 ≤ ‖f‖ ^ 2 := by
  have := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) f s
  simpa [ENNReal.toReal_ofNat, Real.rpow_two] using this

omit [DecidableEq ι] in
/-- The functional `f ↦ ∑ i ∈ s, h i (f i)` on `ℓ²` has norm at most `√(∑ ‖h i‖²)`. -/
theorem norm_sum_comp_lpEval_le (h : ∀ i, StrongDual 𝕜 (E i)) (s : Finset ι) :
    ‖∑ i ∈ s, (h i).comp (lpEval i)‖ ≤ √(∑ i ∈ s, ‖h i‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
  rw [show (∑ i ∈ s, (h i).comp (lpEval i)) f = ∑ i ∈ s, (h i).comp (lpEval i) f by simp]
  calc ‖∑ i ∈ s, ((h i).comp (lpEval i)) f‖ ≤ ∑ i ∈ s, ‖h i‖ * ‖f i‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        simpa using (h i).le_opNorm (f i)
    _ ≤ √(∑ i ∈ s, ‖h i‖ ^ 2) * √(∑ i ∈ s, ‖f i‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ √(∑ i ∈ s, ‖h i‖ ^ 2) * ‖f‖ := by
        gcongr
        calc √(∑ i ∈ s, ‖f i‖ ^ 2) ≤ √(‖f‖ ^ 2) := Real.sqrt_le_sqrt (sum_sq_norm_apply_le f s)
          _ = ‖f‖ := Real.sqrt_sq (norm_nonneg f)

omit [DecidableEq ι] in
/-- For a functional `φ` and `r < ‖φ‖` there is `x` in the closed unit ball with `r < re (φ x)`. -/
theorem _root_.ContinuousLinearMap.exists_lt_re_apply_of_lt_opNorm {F : Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] (φ : StrongDual 𝕜 F) {r : ℝ} (hr : r < ‖φ‖) :
    ∃ x : F, ‖x‖ ≤ 1 ∧ r < re (φ x) := by
  rcases lt_or_ge r 0 with h0 | h0
  · exact ⟨0, by simp, by simpa using h0⟩
  obtain ⟨x, hx1, hx2⟩ := φ.exists_lt_apply_of_lt_opNorm hr
  have hz : φ x ≠ 0 := fun h => by rw [h, norm_zero] at hx2; linarith
  have hzn : ‖φ x‖ ≠ 0 := norm_ne_zero_iff.2 hz
  refine ⟨((‖φ x‖⁻¹ : ℝ) : 𝕜) • (conj (φ x) • x), ?_, ?_⟩
  · rw [norm_smul, norm_smul, norm_ofReal, abs_inv, abs_norm, RCLike.norm_conj,
      inv_mul_cancel_left₀ hzn]
    exact hx1.le
  · have e : φ (((‖φ x‖⁻¹ : ℝ) : 𝕜) • (conj (φ x) • x)) = ((‖φ x‖ : ℝ) : 𝕜) := by
      rw [φ.map_smul, φ.map_smul, smul_eq_mul, smul_eq_mul, RCLike.conj_mul, ← ofReal_pow,
        ← ofReal_mul, sq, inv_mul_cancel_left₀ hzn]
    rw [e, ofReal_re]
    exact hx2

/-- If `0 ≤ S` and `A - η * S ≤ B` for every `η > 0`, then `A ≤ B`. -/
theorem _root_.Real.le_of_forall_pos_sub_mul_le {A B S : ℝ} (hS : 0 ≤ S)
    (h : ∀ η > 0, A - η * S ≤ B) : A ≤ B := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have := h (ε / (S + 1)) (by positivity)
  have h' : ε / (S + 1) * S ≤ ε := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- If `‖x i‖ ≤ 1` for all `i`, then `‖∑ i ∈ s, lp.single 2 i (a i • x i)‖ ≤ √(∑ i ∈ s, a i ^ 2)`
for real coefficients `a i`. -/
theorem norm_sum_single_smul_le (a : ι → ℝ) {x : ∀ i, E i} (hx : ∀ i, ‖x i‖ ≤ 1)
    (s : Finset ι) : ‖∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i)‖ ≤ √(∑ i ∈ s, a i ^ 2) := by
  have e : ‖∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i)‖ ^ (2 : ℝ) =
      ∑ i ∈ s, ‖(a i : 𝕜) • x i‖ ^ (2 : ℝ) := by
    simpa [ENNReal.toReal_ofNat] using
      lp.norm_sum_single (p := 2) (by norm_num) (fun i => (a i : 𝕜) • x i) s
  have h2 : ‖∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i)‖ ^ 2 ≤ ∑ i ∈ s, a i ^ 2 := by
    rw [← Real.rpow_two, e]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Real.rpow_two, norm_smul, norm_ofReal, mul_pow, sq_abs]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hx i))
  exact Real.le_sqrt_of_sq_le h2

/-- For a functional `G` on `ℓ²`, points `x i` in the unit balls and real coefficients `a i`,
`∑ i ∈ s, a i * re (G (lp.single 2 i (x i))) ≤ ‖G‖ * √(∑ i ∈ s, a i ^ 2)`. -/
theorem sum_mul_re_apply_single_le (G : StrongDual 𝕜 (lp E 2)) (a : ι → ℝ) {x : ∀ i, E i}
    (hx : ∀ i, ‖x i‖ ≤ 1) (s : Finset ι) :
    ∑ i ∈ s, a i * re (G (lp.single 2 i (x i))) ≤ ‖G‖ * √(∑ i ∈ s, a i ^ 2) := by
  calc ∑ i ∈ s, a i * re (G (lp.single 2 i (x i)))
      = re (G (∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i))) := by
        simp only [map_sum, lp.single_smul, map_smul, smul_eq_mul, re_ofReal_mul]
    _ ≤ ‖G (∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i))‖ := re_le_norm _
    _ ≤ ‖G‖ * ‖∑ i ∈ s, lp.single 2 i ((a i : 𝕜) • x i)‖ := G.le_opNorm _
    _ ≤ ‖G‖ * √(∑ i ∈ s, a i ^ 2) :=
        mul_le_mul_of_nonneg_left (norm_sum_single_smul_le a hx s) (norm_nonneg G)

/-- The coordinate functionals of a functional on `ℓ²` are square summable in norm. -/
theorem sum_sq_norm_comp_single_le (G : StrongDual 𝕜 (lp E 2)) (s : Finset ι) :
    ∑ i ∈ s, ‖G.comp (lp.singleContinuousLinearMap 𝕜 E 2 i)‖ ^ 2 ≤ ‖G‖ ^ 2 := by
  set a : ι → ℝ := fun i => ‖G.comp (lp.singleContinuousLinearMap 𝕜 E 2 i)‖
  refine Real.le_sq_of_le_mul_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
    (Real.le_of_forall_pos_sub_mul_le (S := ∑ i ∈ s, a i)
      (Finset.sum_nonneg fun i _ => norm_nonneg _) fun η hη => ?_)
  choose x hx1 hx2 using fun i =>
    (G.comp (lp.singleContinuousLinearMap 𝕜 E 2 i)).exists_lt_re_apply_of_lt_opNorm
      (show a i - η < a i by linarith)
  calc ∑ i ∈ s, a i ^ 2 - η * ∑ i ∈ s, a i = ∑ i ∈ s, a i * (a i - η) := by
        simp only [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, sq]
        ring_nf
    _ ≤ ∑ i ∈ s, a i * re (G (lp.single 2 i (x i))) :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx2 i).le (norm_nonneg _)
    _ ≤ ‖G‖ * √(∑ i ∈ s, a i ^ 2) := sum_mul_re_apply_single_le G a hx1 s

/-- Every functional on `ℓ²` is the norm-convergent sum of its coordinate functionals. -/
theorem hasSum_comp_single_comp_lpEval (G : StrongDual 𝕜 (lp E 2)) :
    HasSum (fun i => (G.comp (lp.singleContinuousLinearMap 𝕜 E 2 i)).comp (lpEval i)) G := by
  set h : ∀ i, StrongDual 𝕜 (E i) := fun i => G.comp (lp.singleContinuousLinearMap 𝕜 E 2 i)
  have hsq : Summable fun i => ‖h i‖ ^ 2 :=
    summable_of_sum_le (fun i => sq_nonneg _) (sum_sq_norm_comp_single_le G)
  have hsum : Summable fun i => (h i).comp (lpEval i) := by
    refine summable_iff_vanishing_norm.2 fun ε hε => ?_
    obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.1 hsq (ε ^ 2) (by positivity)
    refine ⟨s, fun t ht => ?_⟩
    have h1 := hs t ht
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _)] at h1
    calc ‖∑ i ∈ t, (h i).comp (lpEval i)‖ ≤ √(∑ i ∈ t, ‖h i‖ ^ 2) := norm_sum_comp_lpEval_le h t
      _ < √(ε ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) h1
      _ = ε := Real.sqrt_sq hε.le
  convert hsum.hasSum
  refine ContinuousLinearMap.ext fun f => ?_
  have h1 : HasSum (fun i => G (lp.single 2 i (f i))) (G f) :=
    (lp.hasSum_single (p := 2) (by norm_num) f).mapL G
  have h2 : HasSum (fun i => ((h i).comp (lpEval i)) f) ((∑' i, (h i).comp (lpEval i)) f) :=
    hsum.hasSum.mapL (ContinuousLinearMap.apply 𝕜 𝕜 f)
  exact h1.unique h2

omit [DecidableEq ι] in
/-- If the points `x i` represent a bidual element `Φ` of `ℓ²` on the coordinates, that is
`g (x i) = Φ (g ∘L lpEval i)`, then `∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖Φ‖ ^ 2` for every finite `s`. -/
theorem sum_sq_norm_le_of_forall_apply_eq (Φ : StrongDual 𝕜 (StrongDual 𝕜 (lp E 2)))
    {x : ∀ i, E i} (hx : ∀ i (g : StrongDual 𝕜 (E i)), g (x i) = Φ (g.comp (lpEval i)))
    (s : Finset ι) : ∑ i ∈ s, ‖x i‖ ^ 2 ≤ ‖Φ‖ ^ 2 := by
  set B := ∑ i ∈ s, ‖x i‖ ^ 2
  choose g hg1 hg2 using fun i => exists_dual_vector'' 𝕜 (x i)
  set H : StrongDual 𝕜 (lp E 2) := ∑ i ∈ s, ((‖x i‖ : 𝕜) • g i).comp (lpEval i)
  have hH : ‖H‖ ≤ √B := by
    refine (norm_sum_comp_lpEval_le (fun i => (‖x i‖ : 𝕜) • g i) s).trans (Real.sqrt_le_sqrt ?_)
    refine Finset.sum_le_sum fun i _ => ?_
    rw [norm_smul, norm_ofReal, abs_norm, mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hg1 i))
  have hΦH : Φ H = (B : 𝕜) := by
    simp only [H, map_sum, B]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hx, smul_apply, hg2, smul_eq_mul, ← ofReal_mul, sq]
  refine Real.le_sq_of_le_mul_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _) ?_
  calc B = re (Φ H) := by rw [hΦH, ofReal_re]
    _ ≤ ‖Φ H‖ := re_le_norm _
    _ ≤ ‖Φ‖ * ‖H‖ := Φ.le_opNorm H
    _ ≤ ‖Φ‖ * √B := mul_le_mul_of_nonneg_left hH (norm_nonneg Φ)

omit [DecidableEq ι] in
/-- An `ℓ²`-sum of reflexive spaces over `ℝ` or `ℂ` is reflexive. -/
theorem isReflexive_lp (hE : ∀ i, IsReflexive 𝕜 (E i)) : IsReflexive 𝕜 (lp E 2) := by
  classical
  intro Φ
  choose x hx using fun i => (hE i).exists_forall_apply_eq_comp Φ (lpEval i)
  have hmem : Memℓp x 2 := memℓp_gen' (C := ‖Φ‖ ^ 2) fun s => by
    simpa [Real.rpow_two] using sum_sq_norm_le_of_forall_apply_eq Φ hx s
  refine ⟨⟨x, hmem⟩, ContinuousLinearMap.ext fun G => ?_⟩
  rw [dual_def]
  refine ((lp.hasSum_single (p := 2) (by norm_num) ⟨x, hmem⟩).mapL G).unique ?_
  convert (hasSum_comp_single_comp_lpEval G).mapL Φ using 2 with i
  rw [← hx]
  rfl

end lp

/-- A separable reflexive space over `ℝ` or `ℂ` has a separable dual. -/
theorem IsReflexive.separableSpace_strongDual {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [NormedSpace 𝕜 E] [TopologicalSpace.SeparableSpace E] (h : IsReflexive 𝕜 E) :
    TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
  have : TopologicalSpace.SeparableSpace (StrongDual 𝕜 (StrongDual 𝕜 E)) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← h.range_eq]
    exact TopologicalSpace.isSeparable_range (inclusionInDoubleDual 𝕜 E).continuous
  exact separableSpace_of_separableSpace_strongDual 𝕜

end NormedSpace

namespace lp

open scoped ENNReal

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]

/-- An `ℓᵖ`-sum (`p ≠ ∞`) of countably many separable normed groups is separable: the finite sums
of `lp.single` are dense (`lp.hasSum_single`). -/
theorem separableSpace_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) [Countable ι]
    [∀ i, TopologicalSpace.SeparableSpace (E i)] : TopologicalSpace.SeparableSpace (lp E p) := by
  classical
  set S : Set (lp E p) := ⋃ i, Set.range (lp.single p i : E i → lp E p)
  have hS : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun i =>
      TopologicalSpace.isSeparable_range (lp.isometry_single (p := p) i).continuous
  set V := (Submodule.span ℤ S).topologicalClosure
  have hV : TopologicalSpace.IsSeparable (V : Set (lp E p)) := hS.span.closure
  have hsub : ∀ i (x : E i), lp.single p i x ∈ V := fun i x =>
    Submodule.le_topologicalClosure _ (Submodule.subset_span (Set.mem_iUnion.2 ⟨i, x, rfl⟩))
  have huniv : ∀ f : lp E p, f ∈ V := fun f =>
    (Submodule.span ℤ S).isClosed_topologicalClosure.mem_of_tendsto
      (lp.hasSum_single hp f)
      (Eventually.of_forall fun s => V.sum_mem fun i _ => hsub i _)
  rw [← TopologicalSpace.isSeparable_univ_iff]
  exact hV.mono fun f _ => huniv f

/-- An `ℓᵖ`-sum (`1 ≤ p < ∞`) of countably many separable normed groups is separable. As for
`MeasureTheory.Lp.SecondCountableTopology`, the condition `p ≠ ∞` is a `Fact` instance. -/
instance separableSpace {p : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (p ≠ ∞)] [Countable ι]
    [∀ i, TopologicalSpace.SeparableSpace (E i)] : TopologicalSpace.SeparableSpace (lp E p) :=
  separableSpace_of_ne_top Fact.out

end lp
