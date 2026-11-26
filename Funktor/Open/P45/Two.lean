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
import FormalConjectures.ScottishBook.«45»

/-!
# Scottish Book Problem 45, the case `n = 2`, without separability

Let `V x = U₁ x * U₂ x` be continuous on a comeagre set `C` of a complete metric group. For fixed
`y`, `U₁ x * U₁ y * (U₁ x)⁻¹ = V (x * y) * (U₂ y)⁻¹ * (V x)⁻¹` is continuous on a comeagre set and
equivariant under left translations, hence continuous. Then
`V x = (U₁ x * U₁ g * (U₁ x)⁻¹)⁻¹ * V (x * g) * (U₂ g)⁻¹` for a suitable `g` gives continuity of
`V`.
-/

namespace Funktor.Open.P45

open ScottishBook45 Filter Topology Set

variable {K : Type} [Group K] [MetricSpace K] [IsTopologicalGroup K] [CompleteSpace K]

/-- A sequence and its limit can be translated on the left into a comeagre set. -/
theorem exists_left {C : Set K} (hC : C ∈ residual K) (u : ℕ → K) (p : K) :
    ∃ g, g * p ∈ C ∧ ∀ k, g * u k ∈ C := by
  have h : ∀ a : K, {g | g * a ∈ C} ∈ residual K := fun a => by
    have := (Homeomorph.mulRight a).residual_map_eq
    have h2 : C ∈ (residual K).map (Homeomorph.mulRight a) := by rw [this]; exact hC
    exact h2
  have hall : {g | g * p ∈ C} ∩ ⋂ k, {g | g * u k ∈ C} ∈ residual K :=
    inter_mem (h p) (countable_iInter_mem.mpr fun k => h (u k))
  obtain ⟨g, hg1, hg2⟩ := (dense_of_mem_residual hall).nonempty
  exact ⟨g, hg1, fun k => Set.mem_iInter.mp hg2 k⟩

/-- A sequence and its limit can be translated on the right into a comeagre set. -/
theorem exists_right {C : Set K} (hC : C ∈ residual K) (u : ℕ → K) (p : K) :
    ∃ g, p * g ∈ C ∧ ∀ k, u k * g ∈ C := by
  have h : ∀ a : K, {g | a * g ∈ C} ∈ residual K := fun a => by
    have := (Homeomorph.mulLeft a).residual_map_eq
    have h2 : C ∈ (residual K).map (Homeomorph.mulLeft a) := by rw [this]; exact hC
    exact h2
  have hall : {g | p * g ∈ C} ∩ ⋂ k, {g | u k * g ∈ C} ∈ residual K :=
    inter_mem (h p) (countable_iInter_mem.mpr fun k => h (u k))
  obtain ⟨g, hg1, hg2⟩ := (dense_of_mem_residual hall).nonempty
  exact ⟨g, hg1, fun k => Set.mem_iInter.mp hg2 k⟩

omit [Group K] [IsTopologicalGroup K] [CompleteSpace K] in
/-- Convergence along a sequence inside a set of continuity. -/
theorem tendsto_on {f : K → K} {C : Set K} (hf : ContinuousOn f C) {v : ℕ → K} {q : K}
    (hv : Tendsto v atTop (𝓝 q)) (hq : q ∈ C) (hvC : ∀ k, v k ∈ C) :
    Tendsto (fun k => f (v k)) atTop (𝓝 (f q)) :=
  (hf q hq).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hv, Eventually.of_forall hvC⟩)

/-- Conjugation of a fixed value `U₁ y` by `U₁ x` depends continuously on `x`. -/
theorem conj_continuous (U₁ U₂ : K →* K) (C : Set K) (hC : C ∈ residual K)
    (hU : ContinuousOn (fun x => U₁ x * U₂ x) C) (y : K) :
    Continuous fun x => U₁ x * U₁ y * (U₁ x)⁻¹ := by
  set F : K → K := fun x => U₁ x * U₁ y * (U₁ x)⁻¹ with hF
  have hFV : ∀ x, F x = (U₁ (x * y) * U₂ (x * y)) * (U₂ y)⁻¹ * (U₁ x * U₂ x)⁻¹ := by
    intro x
    simp only [hF, map_mul]
    group
  -- `F` is continuous on the comeagre set `C' = C ∩ {x | x * y ∈ C}`
  have hC' : C ∩ {x | x * y ∈ C} ∈ residual K := by
    have := (Homeomorph.mulRight y).residual_map_eq
    have h2 : C ∈ (residual K).map (Homeomorph.mulRight y) := by rw [this]; exact hC
    exact inter_mem hC h2
  have hFc : ContinuousOn F (C ∩ {x | x * y ∈ C}) := by
    have h1 : ContinuousOn (fun x => U₁ (x * y) * U₂ (x * y)) (C ∩ {x | x * y ∈ C}) :=
      hU.comp (f := fun x : K => x * y) (by fun_prop) (fun x hx => hx.2)
    have h2 : ContinuousOn (fun x => (U₁ x * U₂ x)⁻¹) (C ∩ {x | x * y ∈ C}) :=
      (hU.mono inter_subset_left).inv
    have h3 := (h1.mul (continuousOn_const (c := (U₂ y)⁻¹))).mul h2
    exact h3.congr fun x _ => hFV x
  -- equivariance under left translations
  have hequi : ∀ g x, F x = (U₁ g)⁻¹ * F (g * x) * U₁ g := by
    intro g x
    simp only [hF, map_mul]
    group
  rw [continuous_iff_seqContinuous]
  intro u p hu
  obtain ⟨g, hgp, hgu⟩ := exists_left hC' u p
  have hlim : Tendsto (fun k => F (g * u k)) atTop (𝓝 (F (g * p))) :=
    tendsto_on hFc ((continuous_const.mul continuous_id).tendsto p |>.comp hu) hgp hgu
  have h4 : Tendsto (fun k => (U₁ g)⁻¹ * F (g * u k) * U₁ g) atTop
      (𝓝 ((U₁ g)⁻¹ * F (g * p) * U₁ g)) :=
    (tendsto_const_nhds.mul hlim).mul tendsto_const_nhds
  rw [← hequi g p] at h4
  refine h4.congr fun k => ?_
  exact (hequi g (u k)).symm

/-- Problem 45 for `n = 2` in a complete metric group. -/
theorem two_continuous (U₁ U₂ : K →* K) (C : Set K) (hC : C ∈ residual K)
    (hU : ContinuousOn (fun x => U₁ x * U₂ x) C) : Continuous fun x => U₁ x * U₂ x := by
  have hV : ∀ g x, U₁ x * U₂ x =
      (U₁ x * U₁ g * (U₁ x)⁻¹)⁻¹ * (U₁ (x * g) * U₂ (x * g)) * (U₂ g)⁻¹ := by
    intro g x
    simp only [map_mul]
    group
  rw [continuous_iff_seqContinuous]
  intro u p hu
  obtain ⟨g, hgp, hgu⟩ := exists_right hC u p
  have h1 : Tendsto (fun k => U₁ (u k * g) * U₂ (u k * g)) atTop (𝓝 (U₁ (p * g) * U₂ (p * g))) :=
    tendsto_on hU ((continuous_id.mul continuous_const).tendsto p |>.comp hu) hgp hgu
  have h2 : Tendsto (fun k => (U₁ (u k) * U₁ g * (U₁ (u k))⁻¹)⁻¹) atTop
      (𝓝 (U₁ p * U₁ g * (U₁ p)⁻¹)⁻¹) :=
    (((conj_continuous U₁ U₂ C hC hU g).tendsto p).comp hu).inv
  have h3 := (h2.mul h1).mul (tendsto_const_nhds (x := (U₂ g)⁻¹))
  rw [← hV g p] at h3
  refine h3.congr fun k => ?_
  exact (hV g (u k)).symm

/-- The case `n = 2`, with the type of the statement file. -/
theorem n_eq_two : type_of% @scottish_book_45.variants.n_eq_two := @two_continuous

end Funktor.Open.P45
