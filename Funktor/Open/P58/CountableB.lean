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
import Funktor.Open.P58.SmallRank

/-!
# Problem 58, part (b): no solution with a countable set `C`

Let `A p B p C` be sets of reals and let some Cantor-Bendixson derivative of `C` be empty. Then
there is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`
(`no_chain_scattered`). Together with the case of countable sets that are not scattered
(`NotScattered.lean`) this gives part (b) for every countable `C` (`b_countable`).

The rank of `C` is `0`, a limit ordinal (`LimitRank.lean`), finite (`Rank.lean`), or `o + n` with
`o` an infinite limit ordinal and `n ≥ 1`. In the last case (`no_chain_succ_rank`):

* a set with an empty derivative of order below `o` precedes no set with a nonempty `o`-th
  derivative (`not_precedes_of_small`), so `B` has a nonempty `o`-th derivative and `A` is not
  small;
* if `A` has rank exactly `o` (`no_chain_case1`), then `B` is equivalent to the second base space
  `SCone Q` of the package built on `A`, and the second term of a chain already contains `B`;
* if `A` has a nonempty `o`-th derivative (`no_chain_case2`), then `C` embeds in the sum of the
  members of level `n` (`emb_USum`), so the subspaces of `C` containing a copy of `A` are in
  normal form over a good family, and `SmallPkg.Good.no_chain` applies.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58 CantorBendixson

section convert

variable {X : Set ℝ} {a : Ordinal.{0}}

theorem univ_derived_eq_empty_iff : (univ : Set X)ᵈ[a] = ∅ ↔ Xᵈ[a] = ∅ := by
  rw [← image_val_iteratedDerivedSet_univ X a, image_eq_empty]

theorem univ_derived_nonempty_iff : ((univ : Set X)ᵈ[a]).Nonempty ↔ (Xᵈ[a]).Nonempty := by
  rw [← image_val_iteratedDerivedSet_univ X a, image_nonempty]

end convert

/-- A space that embeds in the line and has an empty derivative is `T₁`, second countable and has
a basis of clopen sets. -/
theorem adm_of_derived_empty {T : Type} [TopologicalSpace T] (e : T ≼ ℝ) {c : Ordinal.{0}}
    (hT : (univ : Set T)ᵈ[c] = ∅) : T1Space T ∧ SecondCountableTopology T ∧ ZD T := by
  obtain ⟨f, hf⟩ := e
  have hc : (univ : Set T).Countable :=
    @countable_of_iteratedDerivedSet_eq_empty T _ _ _ hf.isInducing.secondCountableTopology hT
  exact ⟨hf.t1Space, hf.isInducing.secondCountableTopology,
    ZD.of_emb (Emb.of_homeomorph hf.toHomeomorph)
      (zd_of_countable (hc.image f |>.mono (by rw [image_univ])))⟩

/-- A scattered set of reals has an empty derivative of some order. -/
theorem exists_derived_empty_of_scattered {C : Set ℝ} (hs : Scattered C) :
    ∃ γ : Ordinal.{0}, Cᵈ[γ] = ∅ := by
  obtain ⟨a, ha⟩ := iteratedDerivedSet_mem_fixedPoints C
  refine ⟨a, ?_⟩
  by_contra hne
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr hne
  have hsub : Cᵈ[a] ⊆ C := iteratedDerivedSet_subset C a
  obtain ⟨x, hx, U, hU, hUS⟩ := hs {z : C | (z : ℝ) ∈ Cᵈ[a]} ⟨⟨y, hsub hy⟩, hy⟩
  have hfix : relDerivedSet Cᵈ[a] = Cᵈ[a] := Function.mem_fixedPoints_iff.mp ha
  have hx' : (x : ℝ) ∈ relDerivedSet Cᵈ[a] := by
    rw [hfix]
    exact hx
  rw [relDerivedSet_apply, mem_inter_iff, mem_derivedSet] at hx'
  obtain ⟨V, hV, hVU⟩ := (mem_nhds_subtype C x U).mp hU
  obtain ⟨z, ⟨hzV, hzT⟩, hzx⟩ := accPt_iff_nhds.mp hx'.1 V hV
  have hmem : (⟨z, hsub hzT⟩ : C) ∈ U ∩ {z : C | (z : ℝ) ∈ Cᵈ[a]} := ⟨hVU hzV, hzT⟩
  rw [hUS] at hmem
  exact hzx (congrArg Subtype.val hmem)

/-- Every ordinal is finite or of the form `o + n` with `o` a limit ordinal. -/
theorem lt_omega0_or_exists_limit_add (γ : Ordinal.{0}) :
    γ < Ordinal.omega0 ∨ ∃ (o : Ordinal.{0}) (n : ℕ), Order.IsSuccLimit o ∧ γ = o + n := by
  induction γ using Ordinal.limitRecOn with
  | zero => exact Or.inl Ordinal.omega0_pos
  | add_one a ih =>
    rcases ih with h | ⟨o, n, ho, rfl⟩
    · exact Or.inl (Ordinal.isSuccLimit_omega0.add_one_lt h)
    · exact Or.inr ⟨o, n + 1, ho, by rw [Nat.cast_succ, add_assoc]⟩
  | limit a ha _ => exact Or.inr ⟨a, 0, ha, by simp⟩

/-- **A small set precedes no set of much higher rank.** If the `γ`-th derivative of `B` is empty
and the `(2 * γ + 2)`-th derivative of `C` is not, then the cone over `B` lies strictly between
`B` and `C`. -/
theorem not_precedes_of_small {B C : Set ℝ} {γ : Ordinal.{0}} (hBγ : Bᵈ[γ] = ∅)
    (hC : (Cᵈ[2 * γ + 1 + 1]).Nonempty) : ¬ Precedes B C := by
  rintro ⟨-, hno⟩
  have hBγ' : (univ : Set ↥B)ᵈ[γ] = ∅ := univ_derived_eq_empty_iff.mpr hBγ
  have hBcnt : B.Countable := countable_of_iteratedDerivedSet_eq_empty hBγ
  have hzdB : ZD ↥B := zd_of_countable hBcnt
  have hsB : Scattered ↥B := scattered_of_iteratedDerivedSet hBγ'
  have habsB : ∀ w ∈ (univ : Set ↥C)ᵈ[2 * γ], ∀ W ∈ 𝓝 w, ↥B ≼ W := fun w hw W hW ↦
    absorb γ hzdB hBγ' w hw W hW
  have hcone : ∀ w ∈ (univ : Set ↥C)ᵈ[2 * γ + 1], ∀ W ∈ 𝓝 w, Cone ↥B ≼ W :=
    fun w hw W hW ↦ SCone.emb_of_accPt w (fun _ ↦ (univ : Set ↥C)ᵈ[2 * γ])
      (fun _ ↦ (mem_iteratedDerivedSet_add_one.mp hw).2) (fun _ ↦ habsB) hW
  obtain ⟨z2, hz2⟩ := univ_derived_nonempty_iff.mpr hC
  have hz1 : z2 ∈ (univ : Set ↥C)ᵈ[2 * γ + 1] := (mem_iteratedDerivedSet_add_one.mp hz2).1
  have hconeC : Cone ↥B ≼ ↥C := (hcone z2 hz1 univ univ_mem).trans (emb_subtype _)
  have hcone2 : Cone (Cone ↥B) ≼ ↥C :=
    (SCone.emb_of_accPt z2 (fun _ ↦ (univ : Set ↥C)ᵈ[2 * γ + 1])
      (fun _ ↦ (mem_iteratedDerivedSet_add_one.mp hz2).2) (fun _ ↦ hcone) univ_mem).trans
      (emb_subtype _)
  obtain ⟨g, hg⟩ := SCone.emb_real (X := fun _ : ℕ ↦ (B : Type)) fun _ ↦ emb_subtype B
  have e1 : Cone B ≼ range g := Emb.of_homeomorph hg.toHomeomorph
  have e2 : range g ≼ Cone B := emb_of_range hg
  have hBcone : B ≼ Cone B := emb_sigma_nat_self.trans emb_sigma_scone
  exact hno ⟨range g, ⟨hBcone.trans e1, fun h ↦ Cone.not_emb_of_scattered hsB (e1.trans h)⟩,
    ⟨e2.trans hconeC, fun h ↦ Cone.not_emb_of_scattered (SCone.scattered fun _ ↦ hsB)
      (hcone2.trans (Emb.trans h e2))⟩⟩

/-- A set with a nonempty `o`-th derivative contains a subset of rank exactly `o`, provided some
derivative of the set is empty. -/
theorem exists_rankExactly {C : Set ℝ} {o γ : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (hCo : (Cᵈ[o]).Nonempty) (hCγ : Cᵈ[γ] = ∅) : ∃ L : Set ℝ, RankExactly o L := by
  obtain ⟨x, hx, U, hU, hUx⟩ := exists_isolated_of_iteratedDerivedSet_eq_empty hCγ
    (iteratedDerivedSet_subset C o) hCo
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hW : IsOpen (Metric.ball x ε \ {x}) := Metric.isOpen_ball.sdiff isClosed_singleton
  have hder : ∀ a, (C ∩ (Metric.ball x ε \ {x}))ᵈ[a] = Cᵈ[a] ∩ (Metric.ball x ε \ {x}) :=
    iteratedDerivedSet_inter_of_isOpen hW C
  refine ⟨C ∩ (Metric.ball x ε \ {x}), ho, univ_derived_eq_empty_iff.mpr ?_,
    fun a ha ↦ univ_derived_nonempty_iff.mpr ?_⟩
  · rw [hder, eq_empty_iff_forall_notMem]
    rintro y ⟨hy, hyW⟩
    exact hyW.2 (hUx ⟨hball hyW.1, hy⟩)
  · rw [hder]
    have hx1 : x ∈ Cᵈ[a + 1] := iteratedDerivedSet_antitone C (Order.add_one_le_of_lt ha) hx
    obtain ⟨y, ⟨hyb, hyC⟩, hne⟩ := accPt_iff_nhds.mp (mem_iteratedDerivedSet_add_one.mp hx1).2
      (Metric.ball x ε) (Metric.ball_mem_nhds x hε)
    exact ⟨y, hyC, hyb, hne⟩

section levels

variable {o : Ordinal.{0}} {L : Set ℝ}

/-- The second base space embeds in every metric space with a nonempty `o`-th derivative. -/
theorem RankSeq.scone_emb_of_derived_nonempty (s : RankSeq o L) (h : RankExactly o L) {Y : Type}
    [MetricSpace Y] (hY : ((univ : Set Y)ᵈ[o]).Nonempty) : SCone s.Q ≼ Y := by
  obtain ⟨z, hz⟩ := hY
  have hzdQ : ∀ n, ZD (s.Q n) := fun n ↦ ZD.of_emb (emb_subtype _) h.zd
  have hlt : ∀ n, 2 * (s.r n + 1) + 1 ≤ o := fun n ↦ Order.add_one_le_of_lt
    (Ordinal.two_mul_lt_of_isSuccLimit h.lim (h.lim.add_one_lt (s.r_lt n)))
  exact (SCone.emb_of_accPt z (fun n ↦ (univ : Set Y)ᵈ[2 * (s.r n + 1)])
    (fun n ↦ (mem_iteratedDerivedSet_add_one.mp
      (iteratedDerivedSet_antitone _ (hlt n) hz)).2)
    (fun n w hw W hW ↦ absorb (s.r n + 1) (hzdQ n) (s.Q_derived_empty n) w hw W hW)
    univ_mem).trans (emb_subtype _)

/-- The sum of all members of level `n`. -/
abbrev USum (K : SmallPkg) (n : ℕ) : Type :=
  Σ m : (univ : Set ((K.lev n).ι × Bool)), Mem (K.lev n).P m.1

/-- A subspace of the line whose `(o + n)`-th derivative is empty embeds in the sum of the
members of level `n`. -/
theorem emb_USum (h : RankExactly o L) (s : RankSeq o L) : ∀ (n : ℕ) {X : Type}
    [TopologicalSpace X], (X ≼ ℝ) → (univ : Set X)ᵈ[o + n] = ∅ → (X ≼ USum (pkg h s) n) := by
  intro n
  induction n with
  | zero =>
    intro X _ e hX
    rw [Nat.cast_zero, add_zero] at hX
    exact (h.flat_emb e hX).trans
      (mem_emb_sigma (P := ((pkg h s).lev 0).P) univ ⟨((false : Bool), false), mem_univ _⟩)
  | succ n ih =>
    intro X _ e hX
    rw [Nat.cast_succ, ← add_assoc] at hX
    obtain ⟨_, _, hzd⟩ := adm_of_derived_empty e hX
    rcases isEmpty_or_nonempty X with hE | hN
    · exact ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩
    have hloc : ∀ p : X, ∃ Qp : Set X, IsClopen Qp ∧ p ∈ Qp ∧
        Qp ∩ (univ : Set X)ᵈ[o + n] ⊆ {p} := by
      intro p
      obtain ⟨b, hb, Qp, hQ, hpQ, hQp⟩ :=
        exists_clopen_of_notMem hzd (α := o + n + 1) (p := p) (by simp [hX])
      have hb' : b ≤ o + n := Order.lt_add_one_iff.mp (Order.add_one_le_iff.mp hb)
      exact ⟨Qp, hQ, hpQ, fun y hy ↦ hQp ⟨hy.1, iteratedDerivedSet_antitone _ hb' hy.2⟩⟩
    choose Q hQcl hpQ hQ using hloc
    obtain ⟨f, hf⟩ := exists_emb_sigma_of_clopen_nhds Q hQcl hpQ
    have hpiece : ∀ p, ↥(Q p) ≼ Cone (USum (pkg h s) n) := by
      intro p
      refine emb_cone_of_point (ZD.of_emb (emb_subtype _) hzd) ⟨p, hpQ p⟩ fun S hS ↦ ?_
      refine ih ((emb_subtype S).trans ((emb_subtype (Q p)).trans e)) ?_
      refine iteratedDerivedSet_univ_eq_empty_of_map (f := fun t : S ↦ (t.1.1 : X))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) fun t ht ↦ hS ?_
      have h1 : t.1 = ⟨p, hpQ p⟩ := Subtype.ext (hQ p ⟨t.1.2, ht⟩)
      rw [← h1]
      exact t.2
    obtain ⟨iL, -⟩ := (SmallPkg.lev_good (pkg_regular h s) n).hasL
    exact (hf.trans (Emb.sigma' fun k ↦ hpiece (f k))).trans
      (mem_emb_sigma (P := ((pkg h s).lev (n + 1)).P) univ
        ⟨(.inr ⟨univ, ⟨(iL, false), mem_univ _⟩⟩, true), mem_univ _⟩)

/-- A space that embeds in the sum of the members of a level is in normal form modulo small
spaces over that level. -/
theorem isNFs_of_emb_USum {K : SmallPkg} {n : ℕ} (hg : K.Good (K.lev n).P) {E : Type}
    [TopologicalSpace E] (e : E ≼ USum K n) : K.IsNFs (K.lev n).P E := by
  obtain ⟨f, hf⟩ := e
  exact (SmallPkg.IsNFs.of_subset_sigma hg.absorbs hg.hasL
    (B := fun m : (univ : Set ((K.lev n).ι × Bool)) ↦ Mem (K.lev n).P m.1)
    (fun m S ↦ SmallPkg.isNFs_subset_mem hg.absorbs hg.hasL hg.sub m.1 S) (range f)).congr
    (emb_of_range hf) (Emb.of_homeomorph hf.toHomeomorph)

/-- The case in which `A` has a nonempty `o`-th derivative. -/
theorem no_chain_case2 (h : RankExactly o L) {n : ℕ} {A B C : Set ℝ} (hCn : Cᵈ[o + n] = ∅)
    (hA : (Aᵈ[o]).Nonempty) (hAB : Precedes A B) (hBC : Precedes B C) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C := by
  obtain ⟨s⟩ := exists_rankSeq h
  have hg := SmallPkg.lev_good (pkg_regular h s) n
  have hCn' : (univ : Set C)ᵈ[o + n] = ∅ := univ_derived_eq_empty_iff.mpr hCn
  have hCU : C ≼ USum (pkg h s) n := emb_USum h s n (emb_subtype C) hCn'
  refine hg.no_chain (scattered_of_iteratedDerivedSet hCn')
    (zd_of_countable (countable_of_iteratedDerivedSet_eq_empty hCn)) hAB hBC fun E hE ↦ ?_
  rcases isNFs_of_emb_USum hg ((emb_subtype E).trans hCU) with hs | hn
  · exfalso
    have hE0 : (univ : Set E)ᵈ[o] = ∅ := SmallO.flat hs
    exact (derived_nonempty_of_emb hE (univ_derived_nonempty_iff.mpr hA)).ne_empty hE0
  · exact hn

end levels

/-- The case in which `A` has rank exactly `o`. -/
theorem no_chain_case1 {o : Ordinal.{0}} {A B C : Set ℝ} (h : RankExactly o A)
    (hB : (Bᵈ[o]).Nonempty) (hAB : Precedes A B) (hBC : Precedes B C) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C := by
  rintro ⟨As, h0, hstep, hC⟩
  obtain ⟨s⟩ := exists_rankSeq h
  have hR := pkg_regular h s
  obtain ⟨g, hg⟩ := SCone.emb_real (X := s.Q) fun k ↦ (emb_subtype _).trans (emb_subtype A)
  have e1 : SCone s.Q ≼ range g := Emb.of_homeomorph hg.toHomeomorph
  have e2 : range g ≼ SCone s.Q := emb_of_range hg
  have hAS : A ≼ SCone s.Q := hR.L_emb
  have hSA : ¬ (SCone s.Q ≼ A) := hR.not_emb
  have hSB : SCone s.Q ≼ B :=
    s.scone_emb_of_derived_nonempty h (univ_derived_nonempty_iff.mpr hB)
  have hBS : B ≼ range g := by
    by_contra hcon
    exact hAB.2 ⟨range g, ⟨hAS.trans e1, fun hc ↦ hSA (e1.trans hc)⟩, ⟨e2.trans hSB, hcon⟩⟩
  have h01 : Lower A (As 1) := by
    have h := hstep 0
    rwa [h0] at h
  have hA1 : ((univ : Set (As 1))ᵈ[o]).Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hE
    exact h01.2 (h.flat_emb (emb_subtype _) hE)
  have hBA1 : B ≼ As 1 := (hBS.trans e2).trans (s.scone_emb_of_derived_nonempty h hA1)
  have h12 : Lower (As 1) (As 2) := hstep 1
  exact hBC.2 ⟨As 2, ⟨hBA1.trans h12.1, fun hc ↦ h12.2 (Emb.trans hc hBA1)⟩, hC 2⟩

/-- **Sets of rank `o + n`.** Let `o` be a limit ordinal and let `A p B p C` be sets of reals such
that the `o`-th derivative of `C` is nonempty and the `(o + n)`-th derivative is empty. Then there
is no sequence `A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`. -/
theorem no_chain_succ_rank {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) {n : ℕ} {A B C : Set ℝ}
    (hCo : (Cᵈ[o]).Nonempty) (hCn : Cᵈ[o + n] = ∅) (hAB : Precedes A B) (hBC : Precedes B C) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C := by
  have hlt2 : ∀ a < o, 2 * a + 1 + 1 ≤ o := fun a ha ↦
    (ho.add_one_lt (ho.add_one_lt (Ordinal.two_mul_lt_of_isSuccLimit ho ha))).le
  have hBo : (Bᵈ[o]).Nonempty := by
    by_contra hE
    rw [not_nonempty_iff_eq_empty] at hE
    by_cases hBa : ∀ a < o, (Bᵈ[a]).Nonempty
    · exact not_precedes_of_limit_rank ho hE hBa hAB
    · push Not at hBa
      obtain ⟨a, ha, hBa⟩ := hBa
      exact not_precedes_of_small hBa (hCo.mono (iteratedDerivedSet_antitone C (hlt2 a ha))) hBC
  by_cases hA : (Aᵈ[o]).Nonempty
  · obtain ⟨L, hL⟩ := exists_rankExactly ho hCo hCn
    exact no_chain_case2 hL hCn hA hAB hBC
  · rw [not_nonempty_iff_eq_empty] at hA
    by_cases hAa : ∀ a < o, (Aᵈ[a]).Nonempty
    · exact no_chain_case1 ⟨ho, univ_derived_eq_empty_iff.mpr hA,
        fun a ha ↦ univ_derived_nonempty_iff.mpr (hAa a ha)⟩ hBo hAB hBC
    · push Not at hAa
      obtain ⟨a, ha, hAa⟩ := hAa
      exact fun _ ↦ not_precedes_of_small hAa
        (hBo.mono (iteratedDerivedSet_antitone B (hlt2 a ha))) hAB

/-- **No infinite chain below a countable scattered set.** If `A p B p C` are sets of reals and
some Cantor-Bendixson derivative of `C` is empty, then there is no sequence
`A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`. -/
theorem no_chain_scattered {A B C : Set ℝ} {γ : Ordinal.{0}} (hC : Cᵈ[γ] = ∅)
    (hAB : Precedes A B) (hBC : Precedes B C) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C := by
  obtain ⟨δ, hδ, hmin⟩ :=
    WellFounded.has_min Ordinal.lt_wf {c : Ordinal.{0} | Cᵈ[c] = ∅} ⟨γ, hC⟩
  have hδ' : Cᵈ[δ] = ∅ := hδ
  have hbelow : ∀ c < δ, (Cᵈ[c]).Nonempty := fun c hc ↦
    nonempty_iff_ne_empty.mpr fun hE ↦ hmin c hE hc
  rcases lt_omega0_or_exists_limit_add δ with hfin | ⟨o, n, ho, rfl⟩
  · obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hfin
    exact no_chain_finite_rank hAB hBC (n := n) (by rw [iterate_derived_eq]; exact hδ')
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [Nat.cast_zero, add_zero] at hδ' hbelow
      exact fun _ ↦ not_precedes_of_limit_rank ho hδ' hbelow hBC
    · have hpos : (0 : Ordinal.{0}) < (n : Ordinal.{0}) := by exact_mod_cast hn
      have hlt : o < o + (n : Ordinal.{0}) := lt_add_of_pos_right o hpos
      exact no_chain_succ_rank ho (hbelow o hlt) hδ' hAB hBC

/-- Part (b) of Problem 58 has no solution in which some Cantor-Bendixson derivative of `C` is
empty. -/
theorem b_scattered : type_of% @scottish_book_58.variants.b_scattered := by
  rintro ⟨A, B, C, As, hAB, hBC, h0, hstep, hC, γ, hγ⟩
  exact no_chain_scattered hγ hAB hBC ⟨As, h0, fun k ↦ (hstep k).1, hC⟩

/-- Part (b) of Problem 58 has no solution in which `C` is countable. -/
theorem b_countable : type_of% @scottish_book_58.variants.b_countable := by
  rintro ⟨A, B, C, As, hAB, hBC, h0, hstep, hC, hcnt⟩
  by_cases hs : Scattered C
  · obtain ⟨γ, hγ⟩ := exists_derived_empty_of_scattered hs
    exact no_chain_scattered hγ hAB hBC ⟨As, h0, fun k ↦ (hstep k).1, hC⟩
  · exact not_precedes_of_countable_of_not_scattered hcnt hs hBC

end Funktor.Open.P58
