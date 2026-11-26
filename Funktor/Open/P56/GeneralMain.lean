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
import Funktor.Open.P56.GeneralFamily
import FormalConjecturesForMathlib.Analysis.Normed.Module.HamelRank
import Funktor.Open.P56.RealPoly
import Funktor.Open.P56.CounterSpace

/-!
# Scottish Book Problem 56: counterexamples in every infinite-dimensional Banach space of
cardinality at most the continuum

* `general_counterexample`: such a space carries a discontinuous functional of degree `2` without
  a blow-up sequence.
* `mk_le_continuum_of_separable`: a separable metric space has at most continuum many points.
* `separable_iff`: for separable Banach spaces the strong question has a positive answer exactly
  in finite dimension.
-/

namespace Funktor.Open.P56

open ScottishBook56 Cardinal Filter Topology

theorem general_counterexample :
    type_of% scottish_book_56.variants.infinite_dimensional_continuum := by
  intro E _ _ _ hE hcard
  have hι : 𝔠 ≤ #(Module.Basis.ofVectorSpaceIndex ℝ E) := by
    rw [(Module.Basis.ofVectorSpace ℝ E).mk_eq_rank'']
    exact continuum_le_rank_of_not_finiteDimensional hE
  obtain ⟨col, Λ, hU, hS⟩ := exists_family3 (Module.Basis.ofVectorSpace ℝ E) hcard hι
  have : Infinite (Module.Basis.ofVectorSpaceIndex ℝ E) :=
    Cardinal.infinite_iff.mpr (aleph0_le_continuum.trans hι)
  exact ⟨cycG _ col Λ, isOfDegree_cycG _ col Λ, cycG_not_continuous hU, cycG_not_blowUp hU hS⟩

theorem mk_le_continuum_of_separable (X : Type) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [Nonempty X] : #X ≤ 𝔠 := by
  have hd := TopologicalSpace.denseRange_denseSeq X
  have hinj : Function.Injective fun (x : X) (n : ℕ) ↦ dist x (TopologicalSpace.denseSeq X n) := by
    intro x y hxy
    by_contra hne
    have hpos : 0 < dist x y / 2 := by
      have := dist_pos.mpr hne
      linarith
    obtain ⟨n, hn⟩ := hd.exists_dist_lt x hpos
    have h1 := congrFun hxy n
    simp only at h1
    have h2 := dist_triangle x (TopologicalSpace.denseSeq X n) y
    rw [dist_comm (TopologicalSpace.denseSeq X n) y, ← h1] at h2
    linarith
  have h := mk_le_of_injective hinj
  rwa [← power_def, mk_real, mk_nat, continuum_power_aleph0] at h

theorem separable_iff : type_of% scottish_book_56.variants.separable_iff := by
  intro E _ _ _ _
  constructor
  · intro h
    by_contra hE
    obtain ⟨F, hd, hc, hb⟩ := general_counterexample E hE (mk_le_continuum_of_separable E)
    exact hb (h 2 F hd hc)
  · intro hfd m F hF hc
    exact finite_dimensional_all E m F hF hc

/-- The hypotheses of `general_counterexample` are satisfiable: the space of bounded sequences is
an infinite-dimensional Banach space with at most continuum many points. -/
theorem hypotheses_nonvacuous :
    ¬ FiniteDimensional ℝ (BoundedContinuousFunction ℕ ℝ) ∧
      #(BoundedContinuousFunction ℕ ℝ) ≤ 𝔠 := by
  refine ⟨fun hfd ↦ ?_, mk_bcf_le⟩
  have hfin := linearIndependent_geomSeq.finite
  have hinf : Infinite ↥(Set.Ioo (0 : ℝ) 1) := (Set.Ioo_infinite zero_lt_one).to_subtype
  exact not_finite ↥(Set.Ioo (0 : ℝ) 1)

end Funktor.Open.P56
