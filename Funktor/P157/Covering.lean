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
import Funktor.P157.Density
import FormalConjecturesForMathlib.MeasureTheory.Covering.VitaliIntervals
import FormalConjecturesForMathlib.Topology.Order.OpenComponent

/-!
# Scottish Book Problem 157: O'Malley's covering lemma

Node B4 of the blueprint for `ScottishBook157.scottish_book_157`: the open set
`G_ε(H, (c, d))`, the union of the open intervals of `[c, d]` in which `H` has relative measure
larger than `ε`, and its components ([BHR16, Lemma 5], after O'Malley).

* `ScottishBook157.ofReal_mul_volume_iUnion_le`: if every interval of a family of bounded length
  carries a proportion larger than `ε` of a null measurable set `H`, then `ε λ(⋃ F) ≤ 4 λ(H ∩ ⋃ F)`
  (library: `Real.ofReal_mul_volume_biUnion_Ioo_le`, Vitali's covering lemma with dilation 4).
* `ScottishBook157.exists_isComp`: every point of an open set `G ⊆ (c, d)` lies in a component
  `(a, b)` of `G` (an interval inside `G` with endpoints outside `G`; library:
  `IsOpen.exists_Ioo_subset_of_mem`).
* `ScottishBook157.le_dens_of_isComp`: `H` has relative measure at least `ε/4` in every component
  of `G_ε(H, (c, d))` ([BHR16, Lemma 5 (1)] has `ε/2`, without spelling out the covering argument;
  any positive constant suffices).
* `ScottishBook157.dens_le_of_isComp`: an interval of `[c, d]` through an endpoint of a component
  has relative measure of `H` at most `ε`.
* `ScottishBook157.ofReal_mul_volume_bigG_le`: `ε λ(G_ε(H, (c, d))) ≤ 4 λ(H ∩ (c, d))`.

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

/-- Covering lemma: if every interval of a family `F` of bounded length of open intervals carries a
proportion larger than `ε` of `H`, then `ε λ(⋃ F) ≤ 4 λ(H ∩ ⋃ F)` (Vitali with dilation 4). -/
lemma ofReal_mul_volume_iUnion_le {H : Set ℝ} (hH : NullMeasurableSet H) {ε R : ℝ}
    {F : Set (ℝ × ℝ)}
    (hF : ∀ p ∈ F, p.1 < p.2 ∧ ENNReal.ofReal ε * volume (Ioo p.1 p.2) < volume (H ∩ Ioo p.1 p.2))
    (hR : ∀ p ∈ F, p.2 - p.1 ≤ R) :
    ENNReal.ofReal ε * volume (⋃ p ∈ F, Ioo p.1 p.2) ≤
      4 * volume (H ∩ ⋃ p ∈ F, Ioo p.1 p.2) :=
  Real.ofReal_mul_volume_biUnion_Ioo_le (a := Prod.fst) (b := Prod.snd) hH (fun p hp ↦ (hF p hp).2)
    hR

lemma ofReal_mul_volume_lt_of_lt_dens {H : Set ℝ} {ε u v : ℝ} (hε : 0 ≤ ε) (huv : u < v)
    (h : ε < dens H u v) : ENNReal.ofReal ε * volume (Ioo u v) < volume (H ∩ Ioo u v) := by
  rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hε,
    ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hε (by linarith)) (volume_inter_Ioo_ne_top _ _ _)]
  unfold dens at h
  rwa [lt_div_iff₀ (by linarith)] at h

lemma le_dens_of_ofReal_mul_le {H : Set ℝ} {ε u v : ℝ} (hε : 0 ≤ ε) (huv : u < v)
    (h : ENNReal.ofReal ε * volume (Ioo u v) ≤ 4 * volume (H ∩ Ioo u v)) :
    ε / 4 ≤ dens H u v := by
  rw [Real.volume_Ioo, ← ENNReal.ofReal_mul hε, ← ENNReal.ofReal_ofNat 4,
    ← ENNReal.ofReal_toReal (volume_inter_Ioo_ne_top H u v), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  unfold dens
  rw [le_div_iff₀ (by linarith)]
  linarith

/-- Open intervals inside `[c, d]` in which `H` has relative measure larger than `ε`. -/
def goodSet (H : Set ℝ) (c d ε : ℝ) : Set (ℝ × ℝ) :=
  {p | c ≤ p.1 ∧ p.1 < p.2 ∧ p.2 ≤ d ∧ ε < dens H p.1 p.2}

/-- O'Malley's open set `G_ε(H, (c, d))`: the union of the intervals of `goodSet H c d ε`. -/
def bigG (H : Set ℝ) (c d ε : ℝ) : Set ℝ := ⋃ p ∈ goodSet H c d ε, Ioo p.1 p.2

lemma isOpen_bigG (H : Set ℝ) (c d ε : ℝ) : IsOpen (bigG H c d ε) :=
  isOpen_biUnion fun _ _ ↦ isOpen_Ioo

lemma bigG_subset (H : Set ℝ) (c d ε : ℝ) : bigG H c d ε ⊆ Ioo c d :=
  iUnion₂_subset fun _ hp ↦ Ioo_subset_Ioo hp.1 hp.2.2.1

/-- `(a, b)` is a connected component of the open set `G`. -/
structure IsComp (G : Set ℝ) (a b : ℝ) : Prop where
  lt : a < b
  subset : Ioo a b ⊆ G
  left_notMem : a ∉ G
  right_notMem : b ∉ G

/-- Every point of an open set `G ⊆ (c, d)` lies in a component of `G`. -/
lemma exists_isComp {G : Set ℝ} (hG : IsOpen G) {c d : ℝ} (hGcd : G ⊆ Ioo c d) {x : ℝ}
    (hx : x ∈ G) : ∃ a b, IsComp G a b ∧ x ∈ Ioo a b ∧ c ≤ a ∧ b ≤ d := by
  have hxcd := hGcd hx
  obtain ⟨a, b, hca, hax, hxb, hbd, hsub, ha, hb⟩ := hG.exists_Ioo_subset_of_mem hx hxcd.1.le
    (fun h ↦ (lt_irrefl c) (hGcd h).1) hxcd.2.le (fun h ↦ (lt_irrefl d) (hGcd h).2)
  exact ⟨a, b, ⟨hax.trans hxb, hsub, ha, hb⟩, ⟨hax, hxb⟩, hca, hbd⟩

/-- Lemma 5 (2) of [BHR16]: an interval of `[c, d]` through an endpoint of a component of
`G_ε(H, (c, d))` has relative measure of `H` at most `ε`. -/
lemma dens_le_of_isComp {H : Set ℝ} {c d ε a b u v : ℝ} (hab : IsComp (bigG H c d ε) a b)
    (hcu : c ≤ u) (huv : u < v) (hvd : v ≤ d) (hend : a ∈ Ioo u v ∨ b ∈ Ioo u v) :
    dens H u v ≤ ε := by
  by_contra h
  have hsub : Ioo u v ⊆ bigG H c d ε :=
    subset_biUnion_of_mem (u := fun p : ℝ × ℝ ↦ Ioo p.1 p.2)
      (show (u, v) ∈ goodSet H c d ε from ⟨hcu, huv, hvd, not_le.1 h⟩)
  rcases hend with h' | h'
  · exact hab.left_notMem (hsub h')
  · exact hab.right_notMem (hsub h')

/-- Lemma 5 (1) of [BHR16] (with `ε/4` in place of `ε/2`): `H` has relative measure at least
`ε/4` in every component of `G_ε(H, (c, d))`. -/
lemma le_dens_of_isComp {H : Set ℝ} (hH : NullMeasurableSet H) {c d ε a b : ℝ} (hε : 0 < ε)
    (hab : IsComp (bigG H c d ε) a b) : ε / 4 ≤ dens H a b := by
  set F := {p | p ∈ goodSet H c d ε ∧ Ioo p.1 p.2 ⊆ Ioo a b}
  have hU : (⋃ p ∈ F, Ioo p.1 p.2) = Ioo a b := by
    refine Subset.antisymm (iUnion₂_subset fun p hp ↦ hp.2) fun y hy ↦ ?_
    obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 (hab.subset hy)
    refine mem_iUnion₂.2 ⟨p, ⟨hp, fun z hz ↦ ?_⟩, hyp⟩
    have hpG : Ioo p.1 p.2 ⊆ bigG H c d ε := subset_biUnion_of_mem
      (u := fun p : ℝ × ℝ ↦ Ioo p.1 p.2) hp
    by_contra hzab
    rcases not_and_or.1 hzab with hza | hzb
    · exact hab.left_notMem (hpG ⟨hz.1.trans_le (not_lt.1 hza), hy.1.trans hyp.2⟩)
    · exact hab.right_notMem (hpG ⟨hyp.1.trans hy.2, (not_lt.1 hzb).trans_lt hz.2⟩)
  have := ofReal_mul_volume_iUnion_le hH (F := F) (R := b - a)
    (fun p hp ↦ ⟨hp.1.2.1, ofReal_mul_volume_lt_of_lt_dens hε.le hp.1.2.1 hp.1.2.2.2⟩)
    (fun p hp ↦ by
      have := (Ioo_subset_Ioo_iff hp.1.2.1).1 hp.2
      linarith [this.1, this.2])
  rw [hU] at this
  exact le_dens_of_ofReal_mul_le hε.le hab.lt this

/-- The bound after Lemma 5 of [BHR16] (there `λ(G) ≤ 2 λ(H ∩ I)/ε`), with constant 4:
`ε λ(G_ε(H, (c, d))) ≤ 4 λ(H ∩ (c, d))`. -/
lemma ofReal_mul_volume_bigG_le {H : Set ℝ} (hH : NullMeasurableSet H) {c d ε : ℝ}
    (hε : 0 < ε) : ENNReal.ofReal ε * volume (bigG H c d ε) ≤ 4 * volume (H ∩ Ioo c d) :=
  (ofReal_mul_volume_iUnion_le hH (R := d - c)
    (fun p hp ↦ ⟨hp.2.1, ofReal_mul_volume_lt_of_lt_dens hε.le hp.2.1 hp.2.2.2⟩)
    (fun p hp ↦ by linarith [hp.1, hp.2.2.1])).trans
    (by gcongr; exact bigG_subset H c d ε)

end ScottishBook157
