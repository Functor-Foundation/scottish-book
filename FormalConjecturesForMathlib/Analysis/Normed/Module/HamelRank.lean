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

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Analysis.Real.Cardinality

/-!
# The Hamel dimension of an infinite-dimensional Banach space is at least the continuum

`continuum_le_rank_of_not_finiteDimensional`: if `E` is a real Banach space which is not
finite-dimensional, then `𝔠 ≤ Module.rank ℝ E`.

We build unit vectors `e n` and continuous functionals `f n` with `f n (e n) = 1` and
`f n (e k) = 0` for `n < k` (`exists_triangular`: a decreasing chain of infinite-dimensional
subspaces `V (n + 1) = V n ⊓ ker (f n)`). One step of the chain is `step_chain`, built from
`exists_mem_norm_eq_one` (a unit vector in a nonzero submodule), `exists_strongDual_apply_eq_one`
(Hahn-Banach) and `fg_of_fg_inf_ker` (if `f e = 1` with `e ∈ V`, then `V ⊓ ker f` finitely
generated forces `V` finitely generated, via `le_inf_ker_sup_span`).

The vectors `∑ rⁿ e n`, `0 < r < 1`, are linearly independent: applying the functionals gives
a unitriangular image of the geometric sequences, which are independent by Dedekind's theorem
(`linearIndependent_tsum_pow_smul`, from `summable_pow_smul_of_norm_eq_one`: the series converge,
and `evalSeq_tsum_smul`: the functionals act on them as a lower triangular transform).
-/

@[expose] public section

namespace HamelRank

open Cardinal Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/- ### Auxiliary lemmas for `step_chain` -/

/-- A nonzero submodule of a real normed space contains a unit vector. -/
theorem exists_mem_norm_eq_one {V : Submodule ℝ E} (hV : V ≠ ⊥) : ∃ e ∈ V, ‖e‖ = 1 := by
  obtain ⟨v, hvV, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  exact ⟨‖v‖⁻¹ • v, V.smul_mem _ hvV, norm_smul_inv_norm hv0⟩

/-- By Hahn-Banach, a unit vector `e` admits a continuous functional `g` with `g e = 1`. -/
theorem exists_strongDual_apply_eq_one {e : E} (he : ‖e‖ = 1) : ∃ g : E →L[ℝ] ℝ, g e = 1 := by
  obtain ⟨g, -, hg⟩ := exists_dual_vector'' ℝ e
  exact ⟨g, by simpa [he] using hg⟩

/-- If a linear functional `f` takes the value `1` at `e ∈ V`, then
`V ≤ (V ⊓ ker f) ⊔ span {e}`. -/
theorem le_inf_ker_sup_span {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V : Submodule K M) (f : M →ₗ[K] K) {e : M} (he : e ∈ V) (hfe : f e = 1) :
    V ≤ V ⊓ LinearMap.ker f ⊔ Submodule.span K {e} := by
  intro w hw
  rw [← sub_add_cancel w (f w • e)]
  refine Submodule.add_mem_sup ⟨V.sub_mem hw (V.smul_mem _ he), ?_⟩
    (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
  simp [hfe]

/-- If a linear functional `f` takes the value `1` at `e ∈ V` and `V ⊓ ker f` is finitely
generated, then so is `V`. -/
theorem fg_of_fg_inf_ker {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    (V : Submodule K M) (f : M →ₗ[K] K) {e : M} (he : e ∈ V) (hfe : f e = 1)
    (h : (V ⊓ LinearMap.ker f).FG) : V.FG := by
  have : FiniteDimensional K ↥(V ⊓ LinearMap.ker f ⊔ Submodule.span K {e}) :=
    Module.Finite.iff_fg.mpr (h.sup (Submodule.fg_span_singleton e))
  have := Submodule.finiteDimensional_of_le (le_inf_ker_sup_span V f he hfe)
  exact Module.Finite.iff_fg.mp this

/- ### A decreasing chain of infinite-dimensional subspaces -/

theorem step_chain (V : Submodule ℝ E) (hV : ¬ V.FG) :
    ∃ (e : E) (f : E →L[ℝ] ℝ), e ∈ V ∧ ‖e‖ = 1 ∧ f e = 1 ∧
      ¬ (V ⊓ LinearMap.ker (f : E →ₗ[ℝ] ℝ)).FG := by
  obtain ⟨e, heV, he1⟩ := exists_mem_norm_eq_one fun h : V = ⊥ ↦ hV (h ▸ Submodule.fg_bot)
  obtain ⟨g, hg⟩ := exists_strongDual_apply_eq_one he1
  exact ⟨e, g, heV, he1, hg, fun hfg ↦ hV (fg_of_fg_inf_ker V _ heV hg hfg)⟩

theorem exists_triangular (hE : ¬ FiniteDimensional ℝ E) :
    ∃ (e : ℕ → E) (f : ℕ → E →L[ℝ] ℝ), (∀ n, ‖e n‖ = 1) ∧ (∀ n, f n (e n) = 1) ∧
      ∀ n k, n < k → f n (e k) = 0 := by
  have htop : ¬ (⊤ : Submodule ℝ E).FG := fun h ↦ hE (Module.finite_def.mpr h)
  choose! ne nf hne using fun (V : Submodule ℝ E) (hV : ¬ V.FG) ↦ step_chain V hV
  obtain ⟨V, hV0, hVs⟩ : ∃ V : ℕ → Submodule ℝ E, V 0 = ⊤ ∧
      ∀ n, V (n + 1) = V n ⊓ LinearMap.ker (nf (V n) : E →ₗ[ℝ] ℝ) :=
    ⟨fun n ↦ Nat.rec ⊤ (fun _ W ↦ W ⊓ LinearMap.ker (nf W : E →ₗ[ℝ] ℝ)) n, rfl, fun _ ↦ rfl⟩
  have hfg : ∀ n, ¬ (V n).FG := by
    intro n
    induction n with
    | zero => rw [hV0]; exact htop
    | succ n ih => rw [hVs]; exact (hne (V n) ih).2.2.2
  have hanti : ∀ n d, V (n + 1 + d) ≤ LinearMap.ker (nf (V n) : E →ₗ[ℝ] ℝ) := by
    intro n d
    induction d with
    | zero => rw [add_zero, hVs]; exact inf_le_right
    | succ d ih => rw [← add_assoc, hVs]; exact inf_le_left.trans ih
  refine ⟨fun n ↦ ne (V n), fun n ↦ nf (V n), fun n ↦ (hne _ (hfg n)).2.1,
    fun n ↦ (hne _ (hfg n)).2.2.1, fun n k hnk ↦ ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, k = n + 1 + d := ⟨k - (n + 1), by omega⟩
  have := hanti n d (hne _ (hfg (n + 1 + d))).1
  rwa [LinearMap.mem_ker, ContinuousLinearMap.coe_coe] at this

/-- The sequence of values of a sequence of functionals. -/
noncomputable def evalSeq (f : ℕ → E →L[ℝ] ℝ) : E →ₗ[ℝ] (ℕ → ℝ) where
  toFun x m := f m x
  map_add' x y := by funext m; simp
  map_smul' c x := by funext m; simp

/-- A lower triangular transformation of sequences. -/
noncomputable def triL (c : ℕ → ℕ → ℝ) : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) where
  toFun a m := ∑ n ∈ range (m + 1), a n * c m n
  map_add' a a' := by
    funext m
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' r a := by
    funext m
    simp [Finset.mul_sum, mul_assoc]

theorem triL_injective (c : ℕ → ℕ → ℝ) (hc : ∀ m, c m m = 1) :
    Function.Injective (triL c) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := congrFun ha m
    simp only [triL, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hm
    rw [Finset.sum_range_succ, hc m, mul_one, Finset.sum_eq_zero fun n hn ↦ by
      rw [ih n (Finset.mem_range.mp hn), Pi.zero_apply, zero_mul], zero_add] at hm
    exact hm

theorem linearIndependent_geom :
    LinearIndependent ℝ fun (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) ↦ (r : ℝ) ^ n := by
  have h := (linearIndependent_monoidHom (Multiplicative ℕ) ℝ).comp
    (fun r : Set.Ioo (0 : ℝ) 1 ↦ powersHom ℝ (r : ℝ))
    (fun r s h ↦ Subtype.ext ((powersHom ℝ).injective h))
  have e : (LinearMap.funLeft ℝ ℝ (Multiplicative.toAdd : Multiplicative ℕ → ℕ)) ∘
      (fun (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) ↦ (r : ℝ) ^ n) =
      (fun f : Multiplicative ℕ →* ℝ ↦ (f : Multiplicative ℕ → ℝ)) ∘
        fun r : Set.Ioo (0 : ℝ) 1 ↦ powersHom ℝ (r : ℝ) := by
    funext r m
    simp [LinearMap.funLeft_apply, powersHom_apply]
  refine LinearIndependent.of_comp
    (LinearMap.funLeft ℝ ℝ (Multiplicative.toAdd : Multiplicative ℕ → ℕ)) ?_
  rw [e]
  exact h

/- ### Independent sums of geometric series -/

/-- In a Banach space, if `|r| < 1` and every `e n` is a unit vector, the series `∑ rⁿ e n`
converges. -/
theorem summable_pow_smul_of_norm_eq_one [CompleteSpace E] {r : ℝ} (hr : |r| < 1)
    {e : ℕ → E} (he : ∀ n, ‖e n‖ = 1) : Summable fun n ↦ r ^ n • e n := by
  refine Summable.of_norm ?_
  have : (fun n ↦ ‖r ^ n • e n‖) = fun n ↦ |r| ^ n := by
    funext n
    rw [norm_smul, he n, mul_one, norm_pow, Real.norm_eq_abs]
  rw [this]
  exact summable_geometric_of_lt_one (abs_nonneg r) hr

/-- If `f n (e k) = 0` for `n < k`, the functionals `f m` applied to a convergent series
`∑ aₙ e n` give the lower triangular transform of `a` with coefficients `f m (e n)`. -/
theorem evalSeq_tsum_smul {e : ℕ → E} {f : ℕ → E →L[ℝ] ℝ}
    (hf0 : ∀ n k, n < k → f n (e k) = 0) {a : ℕ → ℝ} (ha : Summable fun n ↦ a n • e n) :
    evalSeq f (∑' n, a n • e n) = triL (fun m n ↦ f m (e n)) a := by
  funext m
  simp only [evalSeq, triL, LinearMap.coe_mk, AddHom.coe_mk]
  rw [(f m).map_tsum ha]
  rw [tsum_eq_sum (s := range (m + 1)) fun n hn ↦ by
    rw [map_smul, hf0 m n (by simpa using hn), smul_zero]]
  exact Finset.sum_congr rfl fun n _ ↦ by rw [map_smul, smul_eq_mul]

/-- In a Banach space, for unit vectors `e n` and functionals with `f n (e n) = 1` and
`f n (e k) = 0` for `n < k`, the vectors `∑ rⁿ e n`, `0 < r < 1`, are linearly independent. -/
theorem linearIndependent_tsum_pow_smul [CompleteSpace E] {e : ℕ → E} {f : ℕ → E →L[ℝ] ℝ}
    (he : ∀ n, ‖e n‖ = 1) (hfe : ∀ n, f n (e n) = 1) (hf0 : ∀ n k, n < k → f n (e k) = 0) :
    LinearIndependent ℝ fun r : Set.Ioo (0 : ℝ) 1 ↦ ∑' n, (r : ℝ) ^ n • e n := by
  refine LinearIndependent.of_comp (evalSeq f) ?_
  have hcomp : evalSeq f ∘ (fun r : Set.Ioo (0 : ℝ) 1 ↦ ∑' n, (r : ℝ) ^ n • e n) =
      triL (fun m n ↦ f m (e n)) ∘ fun (r : Set.Ioo (0 : ℝ) 1) (n : ℕ) ↦ (r : ℝ) ^ n :=
    funext fun r ↦ evalSeq_tsum_smul hf0
      (summable_pow_smul_of_norm_eq_one ((abs_of_pos r.2.1).trans_lt r.2.2) he)
  rw [hcomp]
  exact linearIndependent_geom.map' _ (LinearMap.ker_eq_bot.mpr (triL_injective _ hfe))

theorem _root_.continuum_le_rank_of_not_finiteDimensional [CompleteSpace E]
    (hE : ¬ FiniteDimensional ℝ E) :
    𝔠 ≤ Module.rank ℝ E := by
  obtain ⟨e, f, he, hfe, hf0⟩ := exists_triangular hE
  have h := (linearIndependent_tsum_pow_smul he hfe hf0).cardinal_le_rank
  rwa [mk_Ioo_real zero_lt_one] at h

end HamelRank
