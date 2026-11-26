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
import Funktor.Open.P58.CountableB

/-!
# Problem 58: triples `A p B p C` of infinite rank exist

The theorems of `CountableB.lean` exclude long chains below a countable set `C` with
`A p B p C`. This file shows that their hypotheses can be satisfied in infinite rank: for every
set `A` of reals whose rank is exactly a limit ordinal `o` there are sets `B`, `C` of reals with
`A p B p C`, where the `o`-th derivative of `C` is nonempty and the `(o + 1)`-th is empty
(`exists_triple_of_rankExactly`). Since a set of rank `ω` exists (`exists_limit_rank`), such
triples exist (`exists_triple_infinite_rank`).

With the package of `SmallRank.lean` built on `A` (so `L = A`, and `SCone Q` is the second base
space): `B` is a copy of `SCone Q` and `C` a copy of `SCone Q ⊕ A`.

* `A p B`: a subspace of `SCone Q` is small, or equivalent to `L`, or equivalent to `SCone Q`
  (`SmallPkg.sub_scone_Q`), and `A` is not small.
* `B < C`: `SCone Q ⊕ A` does not embed in `SCone Q` (`RankSeq.not_scone_sum_emb`): the copy of
  `SCone Q` must contain the top point, so the copy of `A` lies in finitely many blocks
  (`emb_fin_of_top_mem`), which have an empty derivative of order below `o`.
* `B p C`: a subspace of `SCone Q ⊕ A` is the sum of its traces; the trace on `A` is small or
  contains a copy of `A`, and small spaces are absorbed.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58 CantorBendixson

section away

variable {W D : Type} [TopologicalSpace W] [TopologicalSpace D] {Y : ℕ → Type}
  [∀ n, TopologicalSpace (Y n)]

/-- If a sum `W ⊕ D` is embedded in a cone over blocks and some point of `W` goes to the top
point, then `D` stays away from the top point: it embeds in finitely many blocks. -/
theorem emb_fin_of_top_mem {e : W ⊕ D → SCone Y} (he : IsEmbedding e) {w : W}
    (htop : e (.inl w) = SCone.top) : ∃ K, D ≼ Σ n : Fin K, Y n := by
  obtain ⟨V, hV, hVe⟩ := he.isInducing.isOpen_iff.mp (isOpen_range_inl (X := W) (Y := D))
  have htopV : (SCone.top : SCone Y) ∈ V := by
    have h1 : (Sum.inl w : W ⊕ D) ∈ e ⁻¹' V := hVe ▸ mem_range_self _
    rwa [mem_preimage, htop] at h1
  obtain ⟨K, hK⟩ := SCone.mem_nhds_top.mp (hV.mem_nhds htopV)
  refine ⟨K, (emb_set_of_forall_mem (he.comp IsOpenEmbedding.inr.isEmbedding) _ ?_).trans
    (SCone.compl_tail_emb K)⟩
  intro d hd
  have h1 : (Sum.inr d : W ⊕ D) ∈ range (Sum.inl : W → W ⊕ D) :=
    hVe ▸ (show (Sum.inr d : W ⊕ D) ∈ e ⁻¹' V from hK hd)
  obtain ⟨c, hc⟩ := h1
  exact Sum.inl_ne_inr hc

end away

section triple

variable {o : Ordinal.{0}} {A : Set ℝ}

/-- The second base space does not absorb the first one: `SCone Q ⊕ A` does not embed in
`SCone Q`. -/
theorem RankSeq.not_scone_sum_emb (h : RankExactly o A) (s : RankSeq o A) :
    ¬ (SCone s.Q ⊕ A ≼ SCone s.Q) := by
  rintro ⟨f, hf⟩
  have hR := pkg_regular h s
  have htop : ∃ w : SCone s.Q, f (.inl w) = SCone.top := by
    by_contra hcon
    have hE : (SCone.top : SCone s.Q) ∉ range (f ∘ Sum.inl) := by
      rintro ⟨w, hw⟩
      exact hcon ⟨w, hw⟩
    obtain ⟨e⟩ := SCone.nonempty_homeomorph_sigma_of_top_notMem _ hE
    have hb : ∀ n, (pkg h s).Small (SCone.blockOf (range (f ∘ Sum.inl)) n) := fun n ↦
      (pkg h s).small_mono (emb_subtype _) ((pkg h s).small_Q n)
    have hfi : IsEmbedding (f ∘ Sum.inl) := hf.comp IsOpenEmbedding.inl.isEmbedding
    exact hR.not_emb (((Emb.of_homeomorph hfi.toHomeomorph).trans (Emb.of_homeomorph e)).trans
      ((pkg h s).sigma_emb_L hb))
  obtain ⟨w, hw⟩ := htop
  obtain ⟨K, hK⟩ := emb_fin_of_top_mem hf hw
  have hd : (univ : Set (Σ n : Fin K, s.Q n))ᵈ[s.r K] = ∅ :=
    derived_empty_sigma fun n ↦ derived_empty_mono
      (Order.add_one_le_of_lt (s.r_strictMono n.2)) (s.Q_derived_empty n)
  exact (h.nonempty _ (s.r_lt K)).ne_empty (derived_empty_of_emb hK hd)

/-- **Triples over a set of limit rank.** Let `A` be a set of reals of rank exactly `o`, a limit
ordinal. Then there are sets `B`, `C` of reals with `A p B p C` such that the `o`-th derivative of
`C` is nonempty and the `(o + 1)`-th derivative is empty. -/
theorem exists_triple_of_rankExactly (h : RankExactly o A) :
    ∃ B C : Set ℝ, Precedes A B ∧ Precedes B C ∧ (Cᵈ[o]).Nonempty ∧ Cᵈ[o + 1] = ∅ := by
  obtain ⟨s⟩ := exists_rankSeq h
  have hR := pkg_regular h s
  obtain ⟨g, hg⟩ := SCone.emb_real (X := s.Q) fun k ↦ (emb_subtype _).trans (emb_subtype A)
  obtain ⟨g', hg'⟩ := sum_emb_real (Y := SCone s.Q) (Z := A) ⟨g, hg⟩ (emb_subtype A)
  have e1 : SCone s.Q ≼ range g := Emb.of_homeomorph hg.toHomeomorph
  have e2 : range g ≼ SCone s.Q := emb_of_range hg
  have c1 : SCone s.Q ⊕ A ≼ range g' := Emb.of_homeomorph hg'.toHomeomorph
  have c2 : range g' ≼ SCone s.Q ⊕ A := emb_of_range hg'
  have hAS : A ≼ SCone s.Q := hR.L_emb
  have hSA : ¬ (SCone s.Q ≼ A) := hR.not_emb
  have hAns : ¬ SmallO o A A := by
    rintro ⟨-, a, ha, hE⟩
    exact (h.nonempty a ha).ne_empty hE
  have hSC : SCone s.Q ≼ range g' := (emb_inl (Y := A)).trans c1
  refine ⟨range g, range g', ⟨⟨hAS.trans e1, fun hc ↦ hSA (e1.trans hc)⟩, ?_⟩,
    ⟨⟨e2.trans hSC, fun hc ↦ s.not_scone_sum_emb h ((c1.trans hc).trans e2)⟩, ?_⟩, ?_, ?_⟩
  · -- no set lies strictly between `A` and the copy of `SCone Q`
    rintro ⟨E, hAE, hEB⟩
    obtain ⟨f, hf⟩ := Emb.trans hEB.1 e2
    have r1 : E ≼ range f := Emb.of_homeomorph hf.toHomeomorph
    have r2 : range f ≼ E := emb_of_range hf
    rcases (pkg h s).sub_scone_Q (range f) with hs | ⟨hl, -⟩ | ⟨-, hq⟩
    · have hs' : SmallO o A (range f) := hs
      exact hAns (hs'.mono (Emb.trans hAE.1 r1))
    · exact hAE.2 (r1.trans hl)
    · exact hEB.2 ((e2.trans hq).trans r2)
  · -- no set lies strictly between the copies of `SCone Q` and `SCone Q ⊕ A`
    rintro ⟨E, hBE, hEC⟩
    obtain ⟨U, hU, ⟨f, hf⟩, ⟨f2, hf2⟩⟩ := exists_isClopen_of_emb_sum (Emb.trans hEC.1 c2)
    have hEsum : E ≼ U ⊕ (Uᶜ : Set E) := emb_sum_of_isClopen hU
    have hsumE : U ⊕ (Uᶜ : Set E) ≼ E := sum_emb_of_isClopen hU
    have r1 : U ≼ range f := Emb.of_homeomorph hf.toHomeomorph
    have r2 : range f ≼ U := emb_of_range hf
    have t1 : (Uᶜ : Set E) ≼ range f2 := Emb.of_homeomorph hf2.toHomeomorph
    have t2 : range f2 ≼ (Uᶜ : Set E) := emb_of_range hf2
    have hUcA : (Uᶜ : Set E) ≼ A := ⟨f2, hf2⟩
    have hSE : SCone s.Q ≼ E := Emb.trans e1 hBE.1
    have hflat : (U ≼ A) → False := fun hUA ↦
      hSA ((hSE.trans hEsum).trans ((Emb.sum hUA hUcA).trans (pkg h s).L_sum_L))
    rcases (pkg h s).sub_scone_Q (range f) with hs | ⟨hl, -⟩ | ⟨hq1, hq2⟩
    · have hs' : SmallO o A (range f) := hs
      exact hflat (r1.trans hs'.1)
    · exact hflat (r1.trans hl)
    · rcases h.sub (range f2) with hsm | hL
      · exact hBE.2 (((hEsum.trans (Emb.sum (r1.trans hq1) t1)).trans
          ((pkg h s).scone_Q_absorb hsm)).trans e1)
      · exact hEC.2 ((c2.trans (Emb.sum (hq2.trans r2) (hL.trans t2))).trans hsumE)
  · -- the `o`-th derivative of `C` contains the image of the top point
    have htop : (SCone.top : SCone s.Q) ∈ (univ : Set (SCone s.Q))ᵈ[o] :=
      SCone.top_mem_derived o fun b hb N ↦ by
        obtain ⟨k, hk, hbk⟩ := s.cof' hb N
        exact ⟨k, hk, s.Q_derived_nonempty k hbk⟩
    exact univ_derived_nonempty_iff.mp (derived_nonempty_of_emb hSC ⟨_, htop⟩)
  · -- the `(o + 1)`-th derivative of `C` is empty
    have hS : (univ : Set (SCone s.Q))ᵈ[o + 1] = ∅ :=
      SCone.derived_add_one_empty fun n ↦ SmallO.flat (s.small_Q h n)
    have hA : (univ : Set A)ᵈ[o + 1] = ∅ := derived_empty_mono (lt_add_one o).le h.empty
    exact univ_derived_eq_empty_iff.mp (derived_empty_of_emb c2 (derived_empty_sum hS hA))

/-- **Triples of infinite rank exist.** There are sets of reals `A p B p C` such that the `ω`-th
Cantor-Bendixson derivative of `C` is nonempty and the `(ω + 1)`-th is empty. -/
theorem exists_triple_infinite_rank :
    ∃ A B C : Set ℝ, Precedes A B ∧ Precedes B C ∧ (Cᵈ[Ordinal.omega0.{0}]).Nonempty ∧
      Cᵈ[Ordinal.omega0.{0} + 1] = ∅ := by
  obtain ⟨A, -, hlim, hE, hne⟩ := exists_limit_rank
  have hA : RankExactly Ordinal.omega0.{0} A :=
    ⟨hlim, univ_derived_eq_empty_iff.mpr hE, fun a ha ↦ univ_derived_nonempty_iff.mpr (hne a ha)⟩
  obtain ⟨B, C, h1, h2, h3, h4⟩ := exists_triple_of_rankExactly hA
  exact ⟨A, B, C, h1, h2, h3, h4⟩

/-- The formal statement `scottish_book_58.variants.triple_infinite_rank`. -/
theorem triple_infinite_rank : type_of% @scottish_book_58.variants.triple_infinite_rank :=
  exists_triple_infinite_rank

end triple

end Funktor.Open.P58
