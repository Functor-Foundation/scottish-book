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
import FormalConjectures.ScottishBook.«52»
import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.NonBorel
import Funktor.P52.Branch

/-!
# Scottish Book Problem 52: the differentiable functions are not Borel

Proofs of `ScottishBook52.scottish_book_52` (derivatives at every point of `[0, 1]`, one-sided at
the endpoints) and of the variant `interior` (derivatives at interior points), by a continuous
reduction from a non-Borel analytic set. The theorem and the idea (bumps on descending intervals
controlled by a Souslin scheme) are Mazurkiewicz's (Fund. Math. 27 (1936) 244–249). Our variant
differs: a tree indexed by `List ℕ` and a parameter in `ℕ → ℕ` instead of a Souslin scheme, a fixed
smooth bump, and differentiability by induction on the well-founded tree instead of his estimates.

Let `N ⊆ ℕ → ℕ` be analytic and not Borel, `N = range g` with `g` continuous. For `x : ℕ → ℕ` the
nodes `s : List ℕ` *active for `x`* are those for which some `z` starting with `s` has `g z` agreeing
with `x` on the first `length s` coordinates; they form the tree `MeasureTheory.rangeTree g x`,
with an infinite branch iff `x ∈ N`. The map `Φ x = ∑ₛ (bump of s if active)` is continuous from
`ℕ → ℕ` to `C(I, ℝ)`, and `Φ x` is differentiable on `(0, 1)` iff `x ∉ N` (`Funktor.P52.Branch`). Every `Φ x` vanishes
on `[0, 1/4]` and `[3/4, 1]`, so the endpoints change nothing. Hence the preimage under `Φ` of either
set of differentiable functions is `Nᶜ`, which is not Borel.
-/

open Set Filter Topology unitInterval MeasureTheory

namespace Funktor.ScottishBook52

/- ### The reduction -/

/-- The bump of `s` (if active) as an element of `C(I, ℝ)`. -/
noncomputable def termC (T : Set (List ℕ)) (s : List ℕ) : C(I, ℝ) :=
  ⟨fun t ↦ term T s t, (differentiable_term T s).continuous.comp continuous_subtype_val⟩

theorem norm_termC_le (T : Set (List ℕ)) (s : List ℕ) : ‖termC T s‖ ≤ width [] * ρ s := by
  rw [← width_append [] s, List.nil_append]
  refine (ContinuousMap.norm_le _ (width_pos s).le).2 fun t ↦ ?_
  simp only [termC, ContinuousMap.coe_mk, Real.norm_eq_abs]
  rw [abs_of_nonneg (term_nonneg T s t)]
  exact term_le T s t

theorem summable_termC (T : Set (List ℕ)) : Summable (termC T) :=
  Summable.of_norm_bounded (summable_rho.mul_left _) (norm_termC_le T)

theorem tsum_termC_apply (T : Set (List ℕ)) (t : I) : (∑' s, termC T s) t = F T [] t := by
  rw [← ContinuousMap.tsum_apply (summable_termC T)]
  simp [termC, F]

/-- The reduction `Φ : (ℕ → ℕ) → C(I, ℝ)`. -/
noncomputable def Φ (g : (ℕ → ℕ) → (ℕ → ℕ)) (x : ℕ → ℕ) : C(I, ℝ) :=
  ∑' s, termC (rangeTree g x) s

theorem continuous_Φ (g : (ℕ → ℕ) → (ℕ → ℕ)) : Continuous (Φ g) := by
  refine continuous_tsum (fun s ↦ ?_) (summable_rho.mul_left (width []))
    (fun s x ↦ norm_termC_le _ s)
  rw [continuous_iff_continuousAt]
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_mem_rangeTree_iff g s x] with x' hx'
  ext t
  by_cases h : s ∈ rangeTree g x <;> simp [termC, term, h, hx']

theorem IccExtend_Φ_eventuallyEq (g : (ℕ → ℕ) → (ℕ → ℕ)) (x : ℕ → ℕ) {t : ℝ}
    (ht : t ∈ Ioo (0 : ℝ) 1) : IccExtend zero_le_one (Φ g x) =ᶠ[𝓝 t] F (rangeTree g x) [] := by
  filter_upwards [isOpen_Ioo.mem_nhds ht] with u hu
  rw [IccExtend_of_mem zero_le_one _ (Ioo_subset_Icc_self hu), Φ, tsum_termC_apply]

theorem Φ_mem_interior_iff (g : (ℕ → ℕ) → (ℕ → ℕ)) (hg : Continuous g) (x : ℕ → ℕ) :
    Φ g x ∈ ScottishBook52.interiorDifferentiableFunctions ↔ x ∉ range g := by
  simp only [ScottishBook52.interiorDifferentiableFunctions, mem_ofPred_eq]
  constructor
  · intro h hx
    obtain ⟨y, hy⟩ := (mem_range_iff_exists_seqRes_mem_rangeTree hg x).1 hx
    have hp := branchPoint_mem_Ioo y
    exact not_differentiableAt_branchPoint y hy
      ((IccExtend_Φ_eventuallyEq g x hp).differentiableAt_iff.1 (h _ hp))
  · intro hx t ht
    rw [mem_range_iff_exists_seqRes_mem_rangeTree hg x] at hx
    exact (IccExtend_Φ_eventuallyEq g x ht).differentiableAt_iff.2
      (differentiable_F_nil (rangeTree_parent g x) hx t)

/-- `Φ x` vanishes near both endpoints (after constant extension to `ℝ`). -/
theorem IccExtend_Φ_eventuallyEq_zero (g : (ℕ → ℕ) → (ℕ → ℕ)) (x : ℕ → ℕ) {e : ℝ}
    (he : e = 0 ∨ e = 1) : IccExtend zero_le_one (Φ g x) =ᶠ[𝓝 e] fun _ ↦ 0 := by
  have key : ∀ t : I, (t : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t : ℝ) → Φ g x t = 0 := by
    intro t ht
    rw [Φ, tsum_termC_apply]
    apply F_eq_zero
    rw [left_nil, width_nil]
    rcases ht with h | h
    · left; linarith
    · right; linarith
  rcases he with rfl | rfl
  · filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with u hu
    simp only [IccExtend, Function.comp_apply]
    apply key
    left; simp only [projIcc]; simp only [mem_Iio] at hu
    exact max_le (by norm_num) ((min_le_right _ _).trans hu.le)
  · filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with u hu
    simp only [IccExtend, Function.comp_apply]
    apply key
    right; simp only [projIcc]; simp only [mem_Ioi] at hu
    exact le_max_of_le_right (le_min (by norm_num) hu.le)

theorem Φ_mem_iff (g : (ℕ → ℕ) → (ℕ → ℕ)) (x : ℕ → ℕ) :
    Φ g x ∈ ScottishBook52.differentiableFunctions ↔
      Φ g x ∈ ScottishBook52.interiorDifferentiableFunctions := by
  simp only [ScottishBook52.differentiableFunctions,
    ScottishBook52.interiorDifferentiableFunctions, mem_ofPred_eq]
  constructor
  · intro h t ht
    exact (h t (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
  · intro h t ht
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      exact ((IccExtend_Φ_eventuallyEq_zero g x (Or.inl rfl)).differentiableAt_iff.2
        (differentiableAt_const _)).differentiableWithinAt
    rcases eq_or_lt_of_le ht.2 with h1 | h1
    · subst h1
      exact ((IccExtend_Φ_eventuallyEq_zero g x (Or.inr rfl)).differentiableAt_iff.2
        (differentiableAt_const _)).differentiableWithinAt
    exact (h t ⟨h0, h1⟩).differentiableWithinAt

/-- A set `D ⊆ C(I, ℝ)` whose preimage under every reduction `Φ g` with `g` continuous is the
complement of `range g` is not Borel. -/
theorem not_measurableSet_of_preimage_Φ (D : Set C(I, ℝ))
    (hD : ∀ g : (ℕ → ℕ) → (ℕ → ℕ), Continuous g → Φ g ⁻¹' D = (range g)ᶜ) :
    ¬ MeasurableSet[borel C(I, ℝ)] D := by
  intro hDm
  obtain ⟨N, hNa, hNm⟩ := MeasureTheory.exists_analyticSet_not_measurableSet
  rw [AnalyticSet_def] at hNa
  rcases hNa with rfl | ⟨g, hg, rfl⟩
  · exact hNm MeasurableSet.empty
  have hmeas : MeasurableSet[borel (ℕ → ℕ)] (range g)ᶜ := by
    rw [← hD g hg]
    exact (continuous_Φ g).borel_measurable hDm
  rw [← BorelSpace.measurable_eq] at hmeas
  exact hNm hmeas.of_compl

/-- **Scottish Book Problem 52** (Mazurkiewicz): the functions on `[0, 1]` that are
differentiable at every point of `[0, 1]` (one-sided at the endpoints) do not form a Borel subset
of `C(I, ℝ)`. -/
theorem scottish_book_52 :
    ¬ MeasurableSet[borel C(I, ℝ)] ScottishBook52.differentiableFunctions :=
  not_measurableSet_of_preimage_Φ _ fun g hg ↦ by
    ext x; simp [Φ_mem_iff, Φ_mem_interior_iff g hg x]

/-- The variant `interior`: the functions differentiable at every point of `(0, 1)` do not form a
Borel subset of `C(I, ℝ)`. -/
theorem scottish_book_52.variants.interior :
    ¬ MeasurableSet[borel C(I, ℝ)] ScottishBook52.interiorDifferentiableFunctions :=
  not_measurableSet_of_preimage_Φ _ fun g hg ↦ by
    ext x; simp [Φ_mem_interior_iff g hg x]

example : type_of% scottish_book_52 = type_of% _root_.ScottishBook52.scottish_book_52 := rfl

example : type_of% scottish_book_52.variants.interior =
    type_of% ScottishBook52.scottish_book_52.variants.interior := rfl

end Funktor.ScottishBook52
