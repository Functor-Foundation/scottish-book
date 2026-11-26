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

public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Nat

/-!
# Uniform bounds for local linear maps on `c₀`

`c₀` is realized as `ZeroAtInftyContinuousMap ℕ ℝ` (`LocalUniformBound.C0`).

* `LocalUniformBound.ofFin`: a finitely supported sequence as an element of `c₀`, with
  `norm_ofFin_le`;
* `LocalUniformBound.uniform_bound`: if each coordinate of `Φ y` (for a linear map `Φ` on all real
  sequences) depends on finitely many coordinates of `y`, and `Φ f` is bounded for every `f ∈ c₀`,
  then `|Φ f n| ≤ C ‖f‖` uniformly in `f` and `n` (Banach–Steinhaus). It uses
  `LocalUniformBound.apply_eq_sum_of_forall_lt` (a local coordinate is a finite sum),
  `LocalUniformBound.abs_sum_mul_le` (the bound of such a sum on `c₀`) and
  `LocalUniformBound.exists_forall_abs_apply_le_mul_norm` (Banach–Steinhaus for the coordinates
  of a linear map).

Used for Problem 6 of the Scottish Book.
-/

@[expose] public section

open Finset Filter Topology

namespace LocalUniformBound

/-- `c₀` as the space of continuous functions on `ℕ` vanishing at infinity. -/
abbrev C0 := ZeroAtInftyContinuousMap ℕ ℝ

lemma abs_apply_le_norm (f : C0) (i : ℕ) : |f i| ≤ ‖f‖ := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, ← Real.norm_eq_abs]
  exact f.toBCF.norm_coe_le_norm i

/-- A finitely supported sequence as an element of `c₀`. -/
noncomputable def ofFin (x : ℕ → ℝ) (K : ℕ) (hx : ∀ i, K ≤ i → x i = 0) : C0 where
  toFun := x
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_atTop]
    exact tendsto_const_nhds.congr' (eventually_atTop.2 ⟨K, fun i hi ↦ (hx i hi).symm⟩)

@[simp] lemma ofFin_apply (x : ℕ → ℝ) (K : ℕ) (hx : ∀ i, K ≤ i → x i = 0) (i : ℕ) :
    ofFin x K hx i = x i := rfl

lemma norm_ofFin_le {x : ℕ → ℝ} {K : ℕ} {hx : ∀ i, K ≤ i → x i = 0} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ i, |x i| ≤ C) : ‖ofFin x K hx‖ ≤ C := by
  rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm, BoundedContinuousFunction.norm_le hC]
  intro i; rw [Real.norm_eq_abs]; exact h i

/-- If the coordinate `n` of a linear map `Φ` on sequences depends only on the first `K`
coordinates, then it is the finite sum `Σ_{i < K} y i * Φ (Pi.single i 1) n`. -/
lemma apply_eq_sum_of_forall_lt {R ι : Type*} [Semiring R] (Φ : (ℕ → R) →ₗ[R] (ι → R)) {n : ι}
    {K : ℕ} (hloc : ∀ y y' : ℕ → R, (∀ i < K, y i = y' i) → Φ y n = Φ y' n) (y : ℕ → R) :
    Φ y n = ∑ i ∈ range K, y i * Φ (Pi.single i 1) n := by
  rw [hloc y (∑ i ∈ range K, y i • Pi.single i (1 : R)) fun i hi ↦ ?_, map_sum,
    Finset.sum_apply]
  · exact sum_congr rfl fun i _ ↦ by rw [map_smul, Pi.smul_apply, smul_eq_mul]
  · rw [Finset.sum_apply, sum_eq_single_of_mem i (mem_range.2 hi)]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]

/-- A finite weighted sum of the coordinates of `f ∈ c₀` is bounded by the sum of the absolute
values of the weights times `‖f‖`. -/
lemma abs_sum_mul_le (f : C0) (s : Finset ℕ) (a : ℕ → ℝ) :
    |∑ i ∈ s, f i * a i| ≤ (∑ i ∈ s, |a i|) * ‖f‖ :=
  calc |∑ i ∈ s, f i * a i| ≤ ∑ i ∈ s, |f i * a i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, ‖f‖ * |a i| := sum_le_sum fun i _ ↦ by
        rw [abs_mul]
        gcongr
        exact abs_apply_le_norm f i
    _ = (∑ i ∈ s, |a i|) * ‖f‖ := by rw [← mul_sum, mul_comm]

/-- **Banach–Steinhaus for coordinates.** If every coordinate of a linear map `L` from a Banach
space to real families is a bounded functional, and `L f` is bounded for every `f`, then
`|L f n| ≤ C ‖f‖` uniformly in `f` and `n`. -/
theorem exists_forall_abs_apply_le_mul_norm {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (L : E →ₗ[ℝ] ι → ℝ)
    (hcont : ∀ n, ∃ C, ∀ f, |L f n| ≤ C * ‖f‖) (hbdd : ∀ f, ∃ C, ∀ n, |L f n| ≤ C) :
    ∃ C, ∀ f n, |L f n| ≤ C * ‖f‖ := by
  choose c hc using hcont
  let g n : E →L[ℝ] ℝ := (LinearMap.proj n ∘ₗ L).mkContinuous (c n) (hc n)
  obtain ⟨C, hC⟩ := banach_steinhaus (g := g) fun f ↦ (hbdd f).imp fun _ h n ↦ h n
  exact ⟨C, fun f n ↦
    ((g n).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hC n) (norm_nonneg f))⟩

/-- **Uniform boundedness for local linear maps on `c₀`.** If each coordinate of `Φ y` depends on
finitely many coordinates of `y`, and `Φ f` is bounded for every `f ∈ c₀`, then
`|Φ f n| ≤ C ‖f‖` uniformly. -/
theorem uniform_bound (Φ : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ)) (W : ℕ → ℕ)
    (hloc : ∀ n (y y' : ℕ → ℝ), (∀ i < W n, y i = y' i) → Φ y n = Φ y' n)
    (hbdd : ∀ f : C0, ∃ C, ∀ n, |Φ f n| ≤ C) :
    ∃ C, ∀ (f : C0) n, |Φ f n| ≤ C * ‖f‖ := by
  let L : C0 →ₗ[ℝ] ℕ → ℝ :=
    { toFun := fun f ↦ Φ f
      map_add' := fun f f' ↦ by simp only [ZeroAtInftyContinuousMap.coe_add, map_add]
      map_smul' := fun c f ↦ by
        simp only [ZeroAtInftyContinuousMap.coe_smul, map_smul, RingHom.id_apply] }
  refine exists_forall_abs_apply_le_mul_norm L
    (fun n ↦ ⟨∑ i ∈ range (W n), |Φ (Pi.single i 1) n|, fun f ↦ ?_⟩) hbdd
  exact (congrArg abs (apply_eq_sum_of_forall_lt Φ (hloc n) f)).trans_le (abs_sum_mul_le f _ _)

lemma tendsto_C0 (f : C0) : Tendsto (⇑f) atTop (𝓝 0) := by
  have := f.zero_at_infty'
  rwa [cocompact_eq_atTop] at this

end LocalUniformBound
