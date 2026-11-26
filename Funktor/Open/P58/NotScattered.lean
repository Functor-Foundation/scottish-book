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
import Funktor.Open.P58.Rank
import Funktor.Open.P58.RealLine
import FormalConjecturesForMathlib.Topology.MetricSpace.CountableEmbedding

/-!
# Problem 58: in a triple `A p B p C` with `B` countable, the set `C` is scattered

* `emb_of_countable_of_not_scattered`: a countable set of reals embeds in every metric space which
  is not scattered (from `Set.Countable.exists_isEmbedding_of_preperfect`).
* `Cone.not_emb_of_scattered`: the cone over a scattered space `Z` (a point to which a sequence of
  copies of `Z` converges) does not embed in `Z`.
* `not_precedes_of_scattered_of_not_scattered`: a countable scattered set of reals does not precede
  a set which is not scattered (the cone over it lies strictly between).
* `not_precedes_of_countable_of_not_scattered`: no set precedes a countable set which is not
  scattered.
* `scattered_of_countable` and `b_countable_not_scattered`, the statements
  `scottish_book_58.variants.scattered_of_countable` and
  `scottish_book_58.variants.b_countable_not_scattered`.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58

universe u

/-- A countable set of reals embeds in every metric space which is not scattered. -/
theorem emb_of_countable_of_not_scattered {X : Set ℝ} (hX : X.Countable) {K : Type*}
    [MetricSpace K] (hK : ¬ Scattered K) : X ≼ K := by
  rw [Scattered] at hK
  push Not at hK
  obtain ⟨S, hne, hS⟩ := hK
  have hpre : Preperfect S := by
    rw [preperfect_iff_nhds]
    intro x hx U hU
    by_contra hcon
    push Not at hcon
    refine hS x hx U hU ?_
    ext y
    constructor
    · exact fun hy ↦ hcon y hy
    · intro hy
      rw [mem_singleton_iff.mp hy]
      exact ⟨mem_of_mem_nhds hU, hx⟩
  obtain ⟨f, hf, -⟩ := hX.exists_isEmbedding_of_preperfect hpre hne
  exact ⟨f, hf⟩

/-- The points obtained from the image of the top of the cone by the maps
`z ↦ e (k-th copy of z)`. -/
inductive ConeGen {Z : Type u} [TopologicalSpace Z] (e : Cone Z → Z) : Z → Prop
  | top : ConeGen e (e SCone.top)
  | step (k : ℕ) (z : Z) : ConeGen e z → ConeGen e (e (SCone.mk ⟨k, z⟩))

/-- The cone over a scattered space does not embed in the space: the points generated from the
image of the top would form a nonempty set without isolated points. -/
theorem Cone.not_emb_of_scattered {Z : Type u} [TopologicalSpace Z] (hZ : Scattered Z) :
    ¬ (Cone Z ≼ Z) := by
  rintro ⟨e, he⟩
  have hacc : ∀ x, ConeGen e x → ∀ U ∈ 𝓝 x, ∃ y ∈ U, ConeGen e y ∧ y ≠ x := by
    intro x hx
    induction hx with
    | top =>
      intro U hU
      obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp (he.continuous.continuousAt hU)
      exact ⟨e (SCone.mk ⟨N, e SCone.top⟩), hN (SCone.mk_mem_tail.mpr le_rfl),
        ConeGen.step N _ ConeGen.top, fun h ↦ SCone.mk_ne_top _ (he.injective h)⟩
    | step k z hz ih =>
      intro U hU
      have hcont : Continuous fun z' : Z ↦ e (SCone.mk ⟨k, z'⟩) :=
        he.continuous.comp (SCone.continuous_mk.comp continuous_sigmaMk)
      obtain ⟨y, hyU, hy, hyz⟩ := ih _ (hcont.continuousAt hU)
      refine ⟨e (SCone.mk ⟨k, y⟩), hyU, ConeGen.step k y hy, fun h ↦ hyz ?_⟩
      have h' := SCone.mk_injective (he.injective h)
      simpa using h'
  obtain ⟨x, hx, U, hU, hUS⟩ := hZ {z | ConeGen e z} ⟨_, ConeGen.top⟩
  obtain ⟨y, hyU, hy, hyx⟩ := hacc x hx U hU
  have hmem : y ∈ U ∩ {z | ConeGen e z} := ⟨hyU, hy⟩
  rw [hUS] at hmem
  exact hyx hmem

/-- A countable scattered set of reals does not precede a set which is not scattered: the cone
over it lies strictly between. -/
theorem not_precedes_of_scattered_of_not_scattered {B C : Set ℝ} (hB : B.Countable)
    (hsB : Scattered B) (hC : ¬ Scattered C) : ¬ Precedes B C := by
  rintro ⟨-, hno⟩
  have hBc := hB.to_subtype
  have hcnt : Countable (Cone B) := inferInstanceAs (Countable (Option (Σ _ : ℕ, B)))
  obtain ⟨g, hg⟩ := SCone.emb_real (X := fun _ : ℕ ↦ (B : Type)) fun _ ↦ emb_subtype B
  have e1 : Cone B ≼ range g := Emb.of_homeomorph hg.toHomeomorph
  have e2 : range g ≼ Cone B := emb_of_range hg
  have hBcone : B ≼ Cone B := emb_sigma_nat_self.trans emb_sigma_scone
  exact hno ⟨range g, ⟨hBcone.trans e1, fun h ↦ Cone.not_emb_of_scattered hsB (e1.trans h)⟩,
    ⟨emb_of_countable_of_not_scattered (countable_range g) hC,
      fun h ↦ hC (Scattered.of_emb (Emb.trans h e2) (SCone.scattered fun _ ↦ hsB))⟩⟩

/-- No set of reals precedes a countable set which is not scattered. -/
theorem not_precedes_of_countable_of_not_scattered {A B : Set ℝ} (hB : B.Countable)
    (hsB : ¬ Scattered B) : ¬ Precedes A B := by
  intro hAB
  have hBc := hB.to_subtype
  obtain ⟨f, hf⟩ := hAB.1.1
  have hA : A.Countable := Set.countable_coe_iff.mp hf.injective.countable
  by_cases hsA : Scattered A
  · exact not_precedes_of_scattered_of_not_scattered hA hsA hsB hAB
  · exact hAB.1.2 (emb_of_countable_of_not_scattered hB hsA)

/-- If `A p B p C` are sets of reals and `B` is countable, then `C` is scattered. -/
theorem scattered_of_precedes_of_countable {A B C : Set ℝ} (hAB : Precedes A B)
    (hBC : Precedes B C) (hB : B.Countable) : Scattered C := by
  by_contra hC
  by_cases hsB : Scattered B
  · exact not_precedes_of_scattered_of_not_scattered hB hsB hC hBC
  · exact not_precedes_of_countable_of_not_scattered hB hsB hAB

/-- A nonempty subset of a scattered set of reals has an isolated point. -/
theorem exists_notMem_closure_of_scattered {C : Set ℝ} (hC : Scattered C) {S : Set ℝ}
    (hS : S ⊆ C) (hne : S.Nonempty) : ∃ x ∈ S, x ∉ closure (S \ {x}) := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨x, hx, U, hU, hUS⟩ := hC {z : C | (z : ℝ) ∈ S} ⟨⟨y, hS hy⟩, hy⟩
  refine ⟨x, hx, fun hcl ↦ ?_⟩
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype _ _ _).mp hU
  obtain ⟨z, hzV, hzS, hzx⟩ := mem_closure_iff_nhds.mp hcl V hV
  have hmem : (⟨z, hS hzS⟩ : C) ∈ U ∩ {z : C | (z : ℝ) ∈ S} := ⟨hVU hzV, hzS⟩
  rw [hUS] at hmem
  exact hzx (congrArg Subtype.val hmem)

/-- In a triple `A p B p C` with `B` countable, every nonempty subset of `C` has an isolated
point. -/
theorem scattered_of_countable : type_of% @scottish_book_58.variants.scattered_of_countable := by
  intro A B C hAB hBC hB S hS hne
  exact exists_notMem_closure_of_scattered (scattered_of_precedes_of_countable hAB hBC hB) hS hne

/-- Part (b) of Problem 58 has no solution in which `C` is countable and not scattered. -/
theorem b_countable_not_scattered :
    type_of% @scottish_book_58.variants.b_countable_not_scattered := by
  rintro ⟨A, B, C, As, hAB, hBC, -, -, -, hC, S, hS, hne, hdense⟩
  have hCc := hC.to_subtype
  obtain ⟨f, hf⟩ := hBC.1.1
  have hB : B.Countable := Set.countable_coe_iff.mp hf.injective.countable
  obtain ⟨x, hx, hx'⟩ := scattered_of_countable hAB hBC hB S hS hne
  exact hx' (hdense x hx)

end Funktor.Open.P58
