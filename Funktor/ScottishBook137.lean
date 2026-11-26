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
import FormalConjectures.ScottishBook.«137»
import Funktor.P137.Grid
import FormalConjecturesForMathlib.Topology.Baire.TotallyDisconnectedSection
import Mathlib.Topology.SmallInductiveDimension

/-!
# Scottish Book Problem 137 (Eilenberg), square case: proof

For every continuous `f : I × I → ℝ` there is a closed totally disconnected set `K ⊆ I × I` with
`f '' K = range f` (J. L. Kelley, *Hyperspaces of a continuum*, Trans. Amer. Math. Soc. 52
(1942), 22–36, Theorem 7.2, which Kelley attributes to S. Eilenberg and L. Zippin;
R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), commentary to Problem 137,
pp. 238–239).

Kelley's category argument (`exists_isTotallyDisconnected_image_eq_range`, library) reduces the
statement to a density step in the hyperspace, proved for the unit square of `ℝ × ℝ` in
`Funktor.P137.exists_dense_step` and transported to `I × I` by the isometry
`p ↦ ((p.1 : ℝ), (p.2 : ℝ))`, with `f` extended to `ℝ × ℝ` by `Set.projIcc`. The hypothesis that
`f` is not constant is not needed. Since `K` is compact, it also has small inductive dimension
`0` (`exists_isClosed_hasSmallInductiveDimensionLE_zero_image_eq_range`), which is the wording of
the problem.
-/

open Set

namespace Funktor.P137

/-- **Scottish Book 137, square case (Kelley 1942, Theorem 7.2).** For a continuous
`f : I × I → ℝ` some closed totally disconnected `K` satisfies `f '' K = range f`. -/
theorem exists_isClosed_isTotallyDisconnected_image_eq_range {f : unitInterval × unitInterval → ℝ}
    (hf : Continuous f) :
    ∃ K : Set (unitInterval × unitInterval), IsClosed K ∧ IsTotallyDisconnected K ∧
      f '' K = range f := by
  set ι : unitInterval × unitInterval → ℝ × ℝ := Prod.map (↑) (↑) with hι_def
  have hι : Isometry ι := isometry_subtype_coe.prodMap isometry_subtype_coe
  have hιc : Topology.IsClosedEmbedding ι := hι.isClosedEmbedding
  have hrange : range ι = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [hι_def, range_prodMap, Subtype.range_coe]
  set r : ℝ × ℝ → unitInterval × unitInterval := fun p ↦
    (projIcc 0 1 zero_le_one p.1, projIcc 0 1 zero_le_one p.2) with hr_def
  have hr : Continuous r := (continuous_projIcc.comp continuous_fst).prodMk
    (continuous_projIcc.comp continuous_snd)
  have hrι : ∀ p, r (ι p) = p := fun p ↦ by simp [hr_def, hι_def]
  set F := f ∘ r with hF_def
  have hF : Continuous F := hf.comp hr
  have hFι : ∀ p, F (ι p) = f p := fun p ↦ by simp [hF_def, hrι]
  refine exists_isTotallyDisconnected_image_eq_range hf ?_
  intro A hA hAne hfA ε hε
  have hAQ : ι '' A ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := hrange ▸ image_subset_range _ _
  have hFA : F '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ F '' (ι '' A) := by
    rw [← hrange]
    rintro _ ⟨_, ⟨p, rfl⟩, rfl⟩
    obtain ⟨a, ha, hap⟩ : f p ∈ f '' A := hfA ▸ mem_range_self p
    exact ⟨ι a, mem_image_of_mem _ ha, by rw [hFι, hFι, hap]⟩
  obtain ⟨B', hB'Q, hB'c, hB'ne, hFB', hAB', κ, hκ, U', hU'o, hB'U', hU'd, hU'e⟩ :=
    exists_dense_step hF (hAne.image ι) hAQ hFA hε
  have hB' : ι '' (ι ⁻¹' B') = B' := image_preimage_eq_of_subset (hrange ▸ hB'Q)
  refine ⟨ι ⁻¹' B', hιc.isCompact_preimage hB'c, ?_, ?_, ?_, κ, hκ, fun i ↦ ι ⁻¹' U' i,
    fun i ↦ (hU'o _).preimage hι.continuous, ?_, ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hB'ne
    obtain ⟨p, hp⟩ : b ∈ range ι := hrange ▸ hB'Q hb
    exact ⟨p, by rw [mem_preimage, hp]; exact hb⟩
  · refine (image_subset_range _ _).antisymm ?_
    rintro _ ⟨p, rfl⟩
    obtain ⟨b, hb, hbp⟩ := hFB' ⟨ι p, hrange ▸ mem_range_self p, rfl⟩
    rw [← hB'] at hb
    obtain ⟨q, hq, rfl⟩ := hb
    exact ⟨q, hq, by rw [← hFι, hbp, hFι]⟩
  · rwa [← Metric.hausdorffDist_image hι, hB']
  · intro x hx
    exact mem_iUnion.1 (hB'U' hx) |>.elim fun k hk ↦ mem_iUnion.2 ⟨k, hk⟩
  · intro i x hx y hy
    rw [← hι.dist_eq]
    exact hU'd _ _ hx _ hy
  · intro i j
    rcases hU'e i j with h | h
    · exact Or.inl (by simp only [h])
    · exact Or.inr (h.preimage ι)

/-- The same set `K` has small inductive dimension at most `0` (Mathlib's
`HasSmallInductiveDimensionLE`): a compact totally disconnected space has a basis of clopen sets. -/
theorem exists_isClosed_hasSmallInductiveDimensionLE_zero_image_eq_range
    {f : unitInterval × unitInterval → ℝ} (hf : Continuous f) :
    ∃ K : Set (unitInterval × unitInterval), IsClosed K ∧ HasSmallInductiveDimensionLE K 0 ∧
      f '' K = range f := by
  obtain ⟨K, hK, htd, hfK⟩ := exists_isClosed_isTotallyDisconnected_image_eq_range hf
  refine ⟨K, hK, ?_, hfK⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK.isCompact
  have : TotallyDisconnectedSpace K := totallyDisconnectedSpace_subtype_iff.2 htd
  exact hasSmallInductiveDimensionLT_one_iff.2 isTopologicalBasis_isClopen

/-- Scottish Book 137, square case: the statement
`ScottishBook137.scottish_book_137.parts.square`. -/
@[nolint unusedArguments] -- the type is fixed by the statement of the problem
theorem scottish_book_137_square :
    type_of% ScottishBook137.scottish_book_137.parts.square := fun _ hf _ ↦
  exists_isClosed_isTotallyDisconnected_image_eq_range hf

example : type_of% scottish_book_137_square =
    type_of% ScottishBook137.scottish_book_137.parts.square := rfl

end Funktor.P137
