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
import FormalConjectures.ScottishBook.«53»
import FormalConjecturesForMathlib.Topology.EMetricSpace.BoundedVariation.JoinedInLength

/-!
# Scottish Book Problem 53: curves of bounded length on a graph

Over a segment on which `f` is `L`-Lipschitz, the graph of `f` contains a curve of length at most
`(1 + L)` times the segment (`JoinedInLength` from the library: `a` and `b` are joined in `C` by a
curve `[0, 1] → C` of length at most `L`).
-/

open Set MeasureTheory ENNReal NNReal ScottishBook53

namespace Funktor.ScottishBook53

theorem sqrt_add_sq_le (A c : ℝ) (hA : 0 ≤ A) : √(A + c ^ 2) ≤ √A + |c| := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  nlinarith [Real.sq_sqrt hA, Real.sqrt_nonneg A, abs_nonneg c, sq_abs c]

theorem dist_graphPt_le (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (graphPt f p) (graphPt f q) ≤ dist p q + |f p - f q| := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [graphPt, Real.dist_eq, sq_abs]
  simpa using sqrt_add_sq_le ((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2) (f p - f q) (by positivity)

theorem dist_le_dist_graphPt (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ≤ dist (graphPt f p) (graphPt f q) := by
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_three, Fin.sum_univ_two]
  simp only [graphPt, Real.dist_eq, sq_abs]
  apply Real.sqrt_le_sqrt
  simp
  nlinarith [sq_nonneg (f p - f q)]

theorem eVariationOn_id_Icc : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = ENNReal.ofReal 1 := by
  have := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
    (a := 0) (b := 1) (by simp) (by simp)
  rwa [inter_self, id, id, sub_zero] at this

/-- Over a segment in the square on which `f` is `L`-Lipschitz, the graph contains a curve of
length at most `(1 + L)` times the length of the segment. -/
theorem joinIn_segment {f : EuclideanSpace ℝ (Fin 2) → ℝ} {p q : EuclideanSpace ℝ (Fin 2)}
    {L : ℝ≥0} (hseg : segment ℝ p q ⊆ unitSquare) (hf : LipschitzOnWith L f (segment ℝ p q)) :
    JoinedInLength (graphPt f '' unitSquare) (graphPt f p) (graphPt f q)
      (ENNReal.ofReal ((1 + L) * dist p q)) := by
  let ℓ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ p + t • (q - p)
  have hℓ : MapsTo ℓ (Icc 0 1) (segment ℝ p q) := by
    intro t ⟨h0, h1⟩
    refine ⟨1 - t, t, by linarith, h0, by ring, ?_⟩
    simp only [ℓ, smul_sub, sub_smul, one_smul]; abel
  have hlipℓ : LipschitzWith ‖q - p‖₊ ℓ := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    simp only [ℓ, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, coe_nnnorm]
    rw [mul_comm]
  have hγ : LipschitzOnWith ((1 + L) * ‖q - p‖₊) (graphPt f ∘ ℓ) (Icc 0 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have h1 := dist_graphPt_le f (ℓ s) (ℓ t)
    have h2 := hf.dist_le_mul _ (hℓ hs) _ (hℓ ht)
    have h3 := hlipℓ.dist_le_mul s t
    rw [Real.dist_eq] at h2
    simp only [Function.comp_apply, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm]
      at h3 ⊢
    have hL : (0 : ℝ) ≤ L := L.2
    calc dist (graphPt f (ℓ s)) (graphPt f (ℓ t))
        ≤ dist (ℓ s) (ℓ t) + |f (ℓ s) - f (ℓ t)| := h1
      _ ≤ (1 + L) * dist (ℓ s) (ℓ t) := by nlinarith
      _ ≤ (1 + L) * (‖q - p‖ * dist s t) := by gcongr
      _ = (1 + L) * ‖q - p‖ * dist s t := by ring
  refine ⟨graphPt f ∘ ℓ, hγ.continuousOn, by simp [ℓ], by simp [ℓ], ?_, ?_⟩
  · intro t ht
    exact mem_image_of_mem _ (hseg (hℓ ht))
  · have := hγ.comp_eVariationOn_le (g := id) (s := Icc 0 1) (mapsTo_id _)
    rw [Function.comp_id, eVariationOn_id_Icc, ENNReal.ofReal_one, mul_one] at this
    refine this.trans_eq ?_
    rw [← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnnorm,
      dist_comm, dist_eq_norm]

end Funktor.ScottishBook53
