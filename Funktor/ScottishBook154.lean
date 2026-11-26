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
import FormalConjectures.ScottishBook.«154»
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.AdaptedOrthogonal
import FormalConjecturesForMathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Scottish Book entry 154: both parts answered negatively

Proofs of `ScottishBook154.scottish_book_154.parts.a` and `.parts.b` (types identical with the
statements). Olevskii's commentary (Mauldin 2015, p. 253) only states that counterexamples exist;
the construction here is our own: an orthogonal system adapted to the evaluation at `0`.

Every `φₙ` is a polynomial with `φₙ(0) = 0` or `∫ f φₙ = 0`, where `f = max (1 - 2t) 0`, and the
span of the `φₙ` contains all polynomials. The indices with a nonzero coefficient of `f` therefore
carry functions vanishing at `0`, and so does every uniform limit of their combinations, while
`f 0 = 1`. Part (b) follows because the partial sums of a summation method only use these indices.
The system comes from the library result `AdaptedOrthogonal.exists_orthogonal_seq`.
-/

open MeasureTheory unitInterval Polynomial ScottishBook154
open scoped RealInnerProductSpace

namespace Funktor.ScottishBook154

/-- `L²[0, 1]`. -/
noncomputable abbrev L2 := Lp ℝ 2 (volume : Measure I)

/-- Continuous functions as elements of `L²[0, 1]`. -/
noncomputable def T : C(I, ℝ) →L[ℝ] L2 := ContinuousMap.toLp 2 volume ℝ

/-- `T` is injective (the Lebesgue measure charges open sets of `[0, 1]`). -/
theorem T_injective : Function.Injective T := ContinuousMap.toLp_injective volume

/-- The `L²` inner product of continuous functions. -/
theorem inner_T (g h : C(I, ℝ)) : ⟪T g, T h⟫ = ∫ x, g x * h x := by
  rw [T, ContinuousMap.inner_toLp]
  simp [mul_comm]

/-- `∫₀¹ (1 - t)ᴺ dt = 1 / (N + 1)`. -/
theorem integral_pow_sub (N : ℕ) : ∫ x : I, (1 - (x : ℝ)) ^ N = 1 / (N + 1) := by
  rw [unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe
    (fun y : ℝ => (1 - y) ^ N)]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun y : ℝ => y ^ N)]
  simp [integral_pow]

/-- The polynomial `q` as a continuous function on `I`. -/
noncomputable abbrev poly (q : ℝ[X]) : C(I, ℝ) := toContinuousMapOnAlgHom I q

/-- Weierstrass: polynomials are dense in `C[0, 1]`. -/
theorem dense_poly : Dense (polynomialFunctions I : Set C(I, ℝ)) := by
  rw [dense_iff_closure_eq, ← Subalgebra.topologicalClosure_coe,
    polynomialFunctions_closure_eq_top']
  rfl

/-- The tent `max (1 - 2t) 0`. -/
noncomputable def tent : C(I, ℝ) := ⟨fun t => max (1 - 2 * (t : ℝ)) 0, by fun_prop⟩

/-- The tent is not a polynomial on `[0, 1]`: a polynomial equal to `1 - 2t` on `[0, 1/2]` is
`1 - 2t`, which is `-1 ≠ 0` at `1`. -/
theorem tent_ne_poly (q : ℝ[X]) : poly q ≠ tent := by
  intro h
  have hq : ∀ t : I, q.eval (t : ℝ) = max (1 - 2 * (t : ℝ)) 0 := fun t => by
    have := congrArg (fun g : C(I, ℝ) => g t) h
    simpa [poly, tent] using this
  have hinf : Set.Infinite {x : ℝ | q.eval x = (C 1 - C 2 * X : ℝ[X]).eval x} := by
    apply Set.Infinite.mono _ (Set.Icc_infinite (show (0 : ℝ) < 1 / 2 by norm_num))
    intro x hx
    have hxI : x ∈ I := ⟨hx.1, by linarith [hx.2]⟩
    have := hq ⟨x, hxI⟩
    simp only at this
    simp only [Set.mem_ofPred_eq, eval_sub, eval_C, eval_mul, eval_X, this]
    exact max_eq_left (by linarith [hx.2])
  have heq := eq_of_infinite_eval_eq _ _ hinf
  have := hq 1
  rw [heq] at this
  norm_num at this

/-- The polynomial functions, as a subspace of `L²`. -/
noncomputable def V : Submodule ℝ L2 :=
  (Subalgebra.toSubmodule (polynomialFunctions I)).map (T : C(I, ℝ) →ₗ[ℝ] L2)

/-- Membership in `V`. -/
theorem mem_V {v : L2} : v ∈ V ↔ ∃ q : ℝ[X], T (poly q) = v := by
  simp only [V, Submodule.mem_map, Subalgebra.mem_toSubmodule, ContinuousLinearMap.coe_coe]
  constructor
  · rintro ⟨g, hg, rfl⟩
    rw [← SetLike.mem_coe, polynomialFunctions_coe] at hg
    obtain ⟨q, rfl⟩ := hg
    exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩
    refine ⟨poly q, ?_, rfl⟩
    rw [← SetLike.mem_coe, polynomialFunctions_coe]
    exact ⟨q, rfl⟩

/-- `V` is dense in `L²[0, 1]`. -/
theorem dense_V : Dense (V : Set L2) := by
  have h := (ContinuousMap.toLp_denseRange ℝ (volume : Measure I) ℝ
    (p := 2) ENNReal.ofNat_ne_top).dense_image T.continuous dense_poly
  rw [V, Submodule.map_coe]
  exact h

/-- **The counterexample.** A closed orthogonal system `φ` in `C[0, 1]` (in the construction, of
polynomials) and the tent
`f = max (1 - 2t) 0` such that every `φₙ` with a nonzero coefficient `aₙ(f)` vanishes at `0`.
Obtained from `AdaptedOrthogonal.exists_orthogonal_seq` in `L²[0, 1]` with `V` the polynomial
functions, `ℓ` the evaluation at `0` (extended linearly to `L²`), the monomials as the sequence to
be spanned, and the spikes `(1 - t)ᴺ` (norm `(2N + 1)^(-1/2)`, value `1` at `0`). -/
theorem exists_bad_system : ∃ φ : ℕ → C(I, ℝ), IsClosedOrthogonalSystem φ ∧
    ∃ f : C(I, ℝ), f 0 ≠ 0 ∧ ∀ n, coeff φ f n ≠ 0 → φ n 0 = 0 := by
  -- the evaluation at `0`, extended to `L²`
  let ev : C(I, ℝ) →ₗ[ℝ] ℝ := (ContinuousMap.evalCLM ℝ (0 : I) : C(I, ℝ) →L[ℝ] ℝ)
  let e := LinearEquiv.ofInjective (T : C(I, ℝ) →ₗ[ℝ] L2) T_injective
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_extend (ev.comp e.symm.toLinearMap)
  have hℓT : ∀ g, ℓ (T g) = g 0 := by
    intro g
    have := congrArg (fun m => m ⟨T g, LinearMap.mem_range_self _ g⟩) hℓ
    simp only [LinearMap.comp_apply, Submodule.subtype_apply] at this
    rw [this]
    have he : e.symm ⟨T g, LinearMap.mem_range_self _ g⟩ = g := by
      rw [LinearEquiv.symm_apply_eq]; rfl
    simp [ev, he]
  have hf : T tent ∉ V := by
    rw [mem_V]; rintro ⟨q, hq⟩; exact tent_ne_poly q (T_injective hq)
  have hS : ∀ ε > 0, ∃ q ∈ V, ‖q‖ < ε ∧ ℓ q = 1 := by
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε ^ 2)
    refine ⟨T (poly ((1 - X) ^ N)), mem_V.2 ⟨_, rfl⟩, ?_, ?_⟩
    · have h2 : ‖T (poly ((1 - X) ^ N))‖ ^ 2 = 1 / (2 * N + 1) := by
        rw [← real_inner_self_eq_norm_sq, inner_T]
        have : ∀ x : I, poly ((1 - X) ^ N) x * poly ((1 - X) ^ N) x = (1 - (x : ℝ)) ^ (2 * N) := by
          intro x; simp [poly]; ring
        simp_rw [this, integral_pow_sub]
        push_cast; ring
      have hpos : (0 : ℝ) < 2 * N + 1 := by positivity
      have hlt : 1 / (2 * (N : ℝ) + 1) < ε ^ 2 := by
        rw [div_lt_iff₀ hpos]
        rw [div_lt_iff₀ (by positivity)] at hN
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 hε.le (h2 ▸ hlt)
    · rw [hℓT]; simp [poly]
  let p : ℕ → L2 := fun n => T (poly (X ^ n))
  have hp : ∀ n, p n ∈ V := fun n => mem_V.2 ⟨_, rfl⟩
  obtain ⟨ψ, hψV, hψ0, hψo, hψspan, hψd⟩ :=
    AdaptedOrthogonal.exists_orthogonal_seq dense_V hf hS p hp
  choose q hq using fun n => mem_V.1 (hψV n)
  let φ : ℕ → C(I, ℝ) := fun n => poly (q n)
  have hTφ : ∀ n, T (φ n) = ψ n := hq
  refine ⟨φ, ⟨?_, ?_, ?_⟩, tent, ?_, ?_⟩
  · intro n h; apply hψ0 n; rw [← hTφ, h, map_zero]
  · intro m n hmn; rw [← inner_T, hTφ, hTφ]; exact hψo m n hmn
  · -- density
    set S := Submodule.span ℝ (Set.range φ)
    have hmono : ∀ i : ℕ, poly (X ^ i) ∈ S := by
      intro i
      have h1 := hψspan i
      have hr : Set.range ψ = T '' Set.range φ := by
        ext v; simp [← hTφ]
      rw [hr, show (⇑T '' Set.range φ) = ((T : C(I, ℝ) →ₗ[ℝ] L2) '' Set.range φ) from rfl,
        Submodule.span_image] at h1
      obtain ⟨y, hy, hyT⟩ := Submodule.mem_map.1 h1
      rwa [T_injective hyT] at hy
    have hP : ∀ r : ℝ[X], poly r ∈ S := by
      intro r
      induction r using Polynomial.induction_on' with
      | add a b ha hb => rw [poly, map_add]; exact S.add_mem ha hb
      | monomial n a =>
        rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
        rw [poly, map_smul]; exact S.smul_mem a (hmono n)
    have hsub : (polynomialFunctions I : Set C(I, ℝ)) ⊆ S := by
      rw [polynomialFunctions_coe]; rintro _ ⟨r, rfl⟩; exact hP r
    exact dense_poly.mono hsub
  · simp [tent]
  · intro n hn
    have h1 : ∫ x, tent x * φ n x ≠ 0 := by
      intro h; apply hn; simp [ScottishBook154.coeff, h]
    have h2 : ⟪T tent, ψ n⟫ ≠ 0 := by rwa [← hTφ, inner_T]
    have := (hψd n).resolve_right h2
    rwa [← hTφ, hℓT] at this

/-- If every `φₙ` with `aₙ(f) ≠ 0` vanishes at `0` and `f 0 ≠ 0`, then `f` is not a uniform limit
of combinations of these `φₙ`: the functions vanishing at `0` form a closed subspace. -/
theorem notMem_closure_span {φ : ℕ → C(I, ℝ)} {f : C(I, ℝ)} (hf0 : f 0 ≠ 0)
    (hc : ∀ n, coeff φ f n ≠ 0 → φ n 0 = 0) :
    f ∉ closure (Submodule.span ℝ (φ '' {n | coeff φ f n ≠ 0}) : Set C(I, ℝ)) := by
  intro hf
  have hZ : IsClosed {g : C(I, ℝ) | g 0 = 0} :=
    isClosed_eq (continuous_eval_const (0 : I)) continuous_const
  have hle : Submodule.span ℝ (φ '' {n | coeff φ f n ≠ 0}) ≤
      LinearMap.ker ((ContinuousMap.evalCLM ℝ (0 : I) : C(I, ℝ) →L[ℝ] ℝ) : C(I, ℝ) →ₗ[ℝ] ℝ) :=
    Submodule.span_le.2 (by rintro _ ⟨n, hn, rfl⟩; simpa using hc n hn)
  have hsub : (Submodule.span ℝ (φ '' {n | coeff φ f n ≠ 0}) : Set C(I, ℝ)) ⊆
      {g | g 0 = 0} := fun g hg => by simpa using hle hg
  exact hf0 (hZ.closure_subset_iff.2 hsub hf)

/-- Scottish Book entry 154 (a), negative answer: a closed orthogonal system in `C[0, 1]` and a
continuous `f` that is not a uniform limit of combinations of the `φₙ` with `aₙ(f) ≠ 0`. -/
theorem scottish_book_154_a : ¬ ∀ φ : ℕ → C(I, ℝ), IsClosedOrthogonalSystem φ → ∀ f : C(I, ℝ),
      f ∈ closure (Submodule.span ℝ (φ '' {n | coeff φ f n ≠ 0}) : Set C(I, ℝ)) := by
  intro h
  obtain ⟨φ, hφ, f, hf0, hc⟩ := exists_bad_system
  exact notMem_closure_span hf0 hc (h φ hφ f)

/-- Scottish Book entry 154 (b), negative answer: for the same system no linear summation method
sums the expansion of every continuous function uniformly; its partial sums use only the `φₙ`
with `aₙ(f) ≠ 0`. -/
theorem scottish_book_154_b : ¬ ∀ φ : ℕ → C(I, ℝ), IsClosedOrthogonalSystem φ →
      ∃ c : ℕ → ℕ →₀ ℝ, ∀ f : C(I, ℝ),
        Filter.Tendsto (fun k ↦ (c k).sum fun n ckn ↦ (ckn * coeff φ f n) • φ n)
          Filter.atTop (nhds f) := by
  intro h
  obtain ⟨φ, hφ, f, hf0, hc⟩ := exists_bad_system
  obtain ⟨c, hcf⟩ := h φ hφ
  apply notMem_closure_span hf0 hc
  refine mem_closure_of_tendsto (hcf f) (Filter.Eventually.of_forall fun k => ?_)
  refine Submodule.sum_mem _ fun n _ => ?_
  by_cases hn : coeff φ f n = 0
  · simp [hn]
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, hn, rfl⟩)

end Funktor.ScottishBook154
