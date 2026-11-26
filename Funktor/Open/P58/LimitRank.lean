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
import Funktor.Open.P58.Absorb
import Funktor.Open.P58.NotScattered
import Funktor.Open.P58.General

/-!
# Problem 58: no set precedes a set whose Cantor-Bendixson rank is a limit ordinal

* `derived_eq_relDerivedSet`, `iterate_derived_eq`: the operation `derived` of the statement file
  is Mathlib's relative derived set, and its finite iterates are the derivatives `Sᵈ[n]`.
* `scattered_of_iteratedDerivedSet`: a space with an empty derivative is scattered.
* `emb_of_limit_rank`: if `o` is a limit ordinal, `Cᵈ[o] = ∅` and `Bᵈ[a] ≠ ∅` for all `a < o`,
  then `C` embeds in `B` (all spaces of rank `o` are mutually embeddable).
* `not_precedes_of_limit_rank`: no set of reals precedes a set of limit rank (such a set is
  countable).
* `not_precedes_limit_rank` and `b_limit_rank`, the statements
  `scottish_book_58.variants.not_precedes_limit_rank` and
  `scottish_book_58.variants.b_limit_rank`.
* `itCone_rank`, `exists_limit_rank`: the iterated cones over a point have ranks `1, 2, …`, and
  their disjoint sum, embedded in the line, has rank `ω`; so the hypotheses of the two statements
  can be satisfied.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58 CantorBendixson

/-- The operation `derived` of the statement file is the relative derived set of Mathlib. -/
theorem derived_eq_relDerivedSet (S : Set ℝ) : derived S = relDerivedSet S := by
  ext x
  rw [relDerivedSet_apply, mem_inter_iff, mem_derivedSet, accPt_principal_iff_nhdsWithin,
    ← mem_closure_iff_nhdsWithin_neBot, and_comm]
  rfl

/-- The finite iterates of `derived` are the Cantor-Bendixson derivatives of finite order. -/
theorem iterate_derived_eq (n : ℕ) (S : Set ℝ) : derived^[n] S = Sᵈ[(n : Ordinal.{0})] := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, derived_eq_relDerivedSet, Nat.cast_succ,
      iteratedDerivedSet_succ]

/-- A space with an empty Cantor-Bendixson derivative is scattered. -/
theorem scattered_of_iteratedDerivedSet {X : Type} [TopologicalSpace X] {a : Ordinal.{0}}
    (h : (univ : Set X)ᵈ[a] = ∅) : Scattered X := by
  intro S hne
  obtain ⟨x, hx, U, hU, hUS⟩ :=
    exists_isolated_of_iteratedDerivedSet_eq_empty h (subset_univ S) hne
  exact ⟨x, hx, U, hU, hUS.antisymm (singleton_subset_iff.mpr ⟨mem_of_mem_nhds hU, hx⟩)⟩

/-- **All spaces of a given limit rank are mutually embeddable.** Let `o` be a limit ordinal. If
`C` is a second-countable `T₁` space with a basis of clopen sets and `Cᵈ[o] = ∅`, and `B` is a
metric space with a basis of clopen sets such that `Bᵈ[o] = ∅` and `Bᵈ[a] ≠ ∅` for all `a < o`,
then `C` embeds in `B`. -/
theorem emb_of_limit_rank {o : Ordinal.{0}} (ho : Order.IsSuccLimit o) {C : Type}
    [TopologicalSpace C] [T1Space C] [SecondCountableTopology C] (hzdC : ZD C)
    (hC : (univ : Set C)ᵈ[o] = ∅) {B : Type} [MetricSpace B] (hzdB : ZD B)
    (hBo : (univ : Set B)ᵈ[o] = ∅) (hB : ∀ a < o, ((univ : Set B)ᵈ[a]).Nonempty) : C ≼ B := by
  rcases isEmpty_or_nonempty C with hE | hN
  · exact ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩
  -- clopen pieces of `C` of rank below `o`
  have hloc : ∀ p : C, ∃ b, b + 1 ≤ o ∧ ∃ Q : Set C, IsClopen Q ∧ p ∈ Q ∧
      Q ∩ (univ : Set C)ᵈ[b] ⊆ {p} := fun p ↦ exists_clopen_of_notMem hzdC (by simp [hC])
  choose β hβ Q hQcl hpQ hQ using hloc
  obtain ⟨f, hf⟩ := exists_emb_sigma_of_clopen_nhds Q hQcl hpQ
  let a : ℕ → Ordinal.{0} := fun k ↦ β (f k) + 1
  have ha : ∀ k, a k < o := fun k ↦
    ho.add_one_lt (lt_of_lt_of_le (lt_add_one _) (hβ (f k)))
  have hQa : ∀ k, (univ : Set ↥(Q (f k)))ᵈ[a k] = ∅ := fun k ↦
    iteratedDerivedSet_add_one_eq_empty_of_inter (hQ (f k))
  -- points of `B` of strictly increasing ranks
  have hpos : (0 : Ordinal.{0}) < o := ho.bot_lt
  have hBne : Nonempty B := by
    obtain ⟨x, -⟩ := hB 0 hpos
    exact ⟨x⟩
  have hpick : ∀ γ, γ < o → ∃ x : B, x ∈ (univ : Set B)ᵈ[γ] := fun γ hγ ↦ hB γ hγ
  choose! pick hpick using hpick
  have hrk : ∀ x : B, ∃ r, r < o ∧ x ∈ (univ : Set B)ᵈ[r] ∧ x ∉ (univ : Set B)ᵈ[r + 1] :=
    fun x ↦ exists_mem_notMem_add_one (mem_univ x) (by simp [hBo])
  choose rk hrko hrk1 hrk2 using hrk
  let g : ℕ → Ordinal.{0} := fun n ↦ Nat.rec (2 * a 0)
    (fun k prev ↦ max (2 * a (k + 1)) (rk (pick prev) + 1)) n
  have hg0 : g 0 = 2 * a 0 := rfl
  have hgs : ∀ k, g (k + 1) = max (2 * a (k + 1)) (rk (pick (g k)) + 1) := fun k ↦ rfl
  have hgo : ∀ k, g k < o := by
    intro k
    induction k with
    | zero => exact Ordinal.two_mul_lt_of_isSuccLimit ho (ha 0)
    | succ k ih =>
      rw [hgs]
      exact max_lt (Ordinal.two_mul_lt_of_isSuccLimit ho (ha (k + 1))) (ho.add_one_lt (hrko _))
  let b : ℕ → B := fun k ↦ pick (g k)
  let r : ℕ → Ordinal.{0} := fun k ↦ rk (b k)
  have hbg : ∀ k, b k ∈ (univ : Set B)ᵈ[g k] := fun k ↦ hpick (g k) (hgo k)
  have hbr : ∀ k, b k ∈ (univ : Set B)ᵈ[r k] := fun k ↦ hrk1 (b k)
  have hgr : ∀ k, g k ≤ r k := by
    intro k
    by_contra hcon
    push Not at hcon
    exact hrk2 (b k) (iteratedDerivedSet_antitone _ (Order.add_one_le_of_lt hcon) (hbg k))
  have har : ∀ k, 2 * a k ≤ r k := by
    intro k
    refine le_trans ?_ (hgr k)
    cases k with
    | zero => exact le_of_eq hg0.symm
    | succ k =>
      rw [hgs]
      exact le_max_left _ _
  have hrs : ∀ k, r k + 1 ≤ r (k + 1) := fun k ↦
    le_trans (by rw [hgs]; exact le_max_right _ _) (hgr (k + 1))
  have hrmono : ∀ i k, i < k → r i + 1 ≤ r k := by
    intro i k hik
    induction k with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hik with h | h
      · exact (ih h).trans (le_trans (le_of_lt (lt_add_one _)) (hrs k))
      · rw [h]
        exact hrs k
  -- pairwise disjoint clopen neighbourhoods of these points
  have hN : ∀ k, ∃ N : Set B, IsClopen N ∧ b k ∈ N ∧ N ∩ (univ : Set B)ᵈ[r k] ⊆ {b k} := by
    intro k
    obtain ⟨U, hU, hUb⟩ := exists_nhds_inter_subset_singleton (hbr k) (hrk2 (b k))
    obtain ⟨N, hNcl, hbN, hNU⟩ := hzdB (b k) U hU
    exact ⟨N, hNcl, hbN, fun y hy ↦ hUb ⟨hNU hy.1, hy.2⟩⟩
  choose N hNcl hbN hNb using hN
  have hnot : ∀ i k, i < k → b k ∉ N i := by
    intro i k hik hmem
    have h1 : b k ∈ (univ : Set B)ᵈ[r i + 1] :=
      iteratedDerivedSet_antitone _ (hrmono i k hik) (hbr k)
    have h2 : b k = b i :=
      hNb i ⟨hmem, iteratedDerivedSet_antitone _ (le_of_lt (lt_add_one _)) h1⟩
    have h3 : b i ∈ (univ : Set B)ᵈ[r i + 1] := h2 ▸ h1
    exact hrk2 (b i) h3
  let V : ℕ → Set B := fun k ↦ N k ∩ ⋂ i ∈ Finset.range k, (N i)ᶜ
  have hVo : ∀ k, IsOpen (V k) := fun k ↦
    (hNcl k).isOpen.inter (isOpen_biInter_finset fun i _ ↦ (hNcl i).isClosed.isOpen_compl)
  have hbV : ∀ k, b k ∈ V k := fun k ↦
    ⟨hbN k, mem_iInter₂.mpr fun i hi ↦ hnot i k (Finset.mem_range.mp hi)⟩
  have hVdisj : ∀ i j x, x ∈ V i → x ∈ V j → i = j := by
    intro i j x hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact mem_iInter₂.mp hj.2 i (Finset.mem_range.mpr h) hi.1
    · exact mem_iInter₂.mp hi.2 j (Finset.mem_range.mpr h) hj.1
  have hpiece : ∀ k, ↥(Q (f k)) ≼ ↥(V k) := fun k ↦
    absorb (a k) (ZD.of_emb (emb_subtype (Q (f k))) hzdC) (hQa k) (b k)
      (iteratedDerivedSet_antitone _ (har k) (hbr k)) (V k) ((hVo k).mem_nhds (hbV k))
  exact hf.trans ((Emb.sigma' hpiece).trans
    ⟨_, (isOpenEmbedding_sigma_val V hVo hVdisj).isEmbedding⟩)

/-- **No set precedes a set of limit rank.** If `C` is a set of reals, `o` is a limit ordinal,
`Cᵈ[o] = ∅` and `Cᵈ[a] ≠ ∅` for all `a < o`, then no set of reals precedes `C` (such a `C` is
countable, `CantorBendixson.countable_of_iteratedDerivedSet_eq_empty`): a set `B` below `C` with
`Bᵈ[a] ≠ ∅` for all `a < o` contains a copy of `C`, and for any other `B` below `C` the cone over
`B` lies strictly between `B` and `C`. -/
theorem not_precedes_of_limit_rank {B C : Set ℝ} {o : Ordinal.{0}}
    (ho : Order.IsSuccLimit o) (hCo : Cᵈ[o] = ∅) (hCa : ∀ a < o, (Cᵈ[a]).Nonempty) :
    ¬ Precedes B C := by
  rintro ⟨⟨hBC, hCB⟩, hno⟩
  have hC : C.Countable := countable_of_iteratedDerivedSet_eq_empty hCo
  obtain ⟨e, he⟩ := hBC
  have hCc := hC.to_subtype
  have hBcnt : B.Countable := Set.countable_coe_iff.mp he.injective.countable
  have hzdC : ZD ↥C := zd_of_countable hC
  have hzdB : ZD ↥B := zd_of_countable hBcnt
  have hCo' : (univ : Set ↥C)ᵈ[o] = ∅ := by
    have h := image_val_iteratedDerivedSet_univ C o
    rw [hCo] at h
    exact image_eq_empty.mp h
  have hCa' : ∀ a < o, ((univ : Set ↥C)ᵈ[a]).Nonempty := fun a ha ↦ by
    have hne := hCa a ha
    rw [← image_val_iteratedDerivedSet_univ C a] at hne
    exact hne.of_image
  have hBo : (univ : Set ↥B)ᵈ[o] = ∅ :=
    iteratedDerivedSet_univ_eq_empty_of_map he.continuous he.injective fun s ↦ by simp [hCo']
  by_cases hB : ∀ a < o, ((univ : Set ↥B)ᵈ[a]).Nonempty
  · exact hCB (emb_of_limit_rank ho hzdC hCo' hzdB hBo hB)
  · push Not at hB
    obtain ⟨γ, hγ, hBγ⟩ := hB
    have hsB : Scattered ↥B := scattered_of_iteratedDerivedSet hBγ
    have h2γ : 2 * γ < o := Ordinal.two_mul_lt_of_isSuccLimit ho hγ
    have habsB : ∀ w ∈ (univ : Set ↥C)ᵈ[2 * γ], ∀ W ∈ 𝓝 w, ↥B ≼ W := fun w hw W hW ↦
      absorb γ hzdB hBγ w hw W hW
    have hcone : ∀ w ∈ (univ : Set ↥C)ᵈ[2 * γ + 1], ∀ W ∈ 𝓝 w, Cone ↥B ≼ W :=
      fun w hw W hW ↦ SCone.emb_of_accPt w (fun _ ↦ (univ : Set ↥C)ᵈ[2 * γ])
        (fun _ ↦ (mem_iteratedDerivedSet_add_one.mp hw).2) (fun _ ↦ habsB) hW
    obtain ⟨z1, hz1⟩ := hCa' (2 * γ + 1) (ho.add_one_lt h2γ)
    obtain ⟨z2, hz2⟩ := hCa' (2 * γ + 1 + 1) (ho.add_one_lt (ho.add_one_lt h2γ))
    have hconeC : Cone ↥B ≼ ↥C := (hcone z1 hz1 univ univ_mem).trans (emb_subtype _)
    have hcone2 : Cone (Cone ↥B) ≼ ↥C :=
      (SCone.emb_of_accPt z2 (fun _ ↦ (univ : Set ↥C)ᵈ[2 * γ + 1])
        (fun _ ↦ (mem_iteratedDerivedSet_add_one.mp hz2).2) (fun _ ↦ hcone) univ_mem).trans
        (emb_subtype _)
    have hBc := hBcnt.to_subtype
    obtain ⟨g, hg⟩ := SCone.emb_real (X := fun _ : ℕ ↦ (B : Type)) fun _ ↦ emb_subtype B
    have e1 : Cone B ≼ range g := Emb.of_homeomorph hg.toHomeomorph
    have e2 : range g ≼ Cone B := emb_of_range hg
    have hBcone : B ≼ Cone B := emb_sigma_nat_self.trans emb_sigma_scone
    exact hno ⟨range g, ⟨hBcone.trans e1, fun h ↦ Cone.not_emb_of_scattered hsB (e1.trans h)⟩,
      ⟨e2.trans hconeC, fun h ↦ Cone.not_emb_of_scattered (SCone.scattered fun _ ↦ hsB)
        (hcone2.trans (Emb.trans h e2))⟩⟩

/-- No set precedes a set of reals whose Cantor-Bendixson rank is a limit ordinal. -/
theorem not_precedes_limit_rank :
    type_of% @scottish_book_58.variants.not_precedes_limit_rank := by
  intro B C o ho hCo hCa
  exact not_precedes_of_limit_rank ho hCo hCa

/-- Part (b) of Problem 58 has no solution in which `C` has limit rank. -/
theorem b_limit_rank :
    type_of% @scottish_book_58.variants.b_limit_rank := by
  rintro ⟨A, B, C, As, -, hBC, -, -, -, o, ho, hCo, hCa⟩
  exact not_precedes_of_limit_rank ho hCo hCa hBC

/- The hypotheses can be satisfied: a set of reals of rank `ω`. -/

/-- If the `a`-th derivative of `X` is empty, the `(a + 1)`-th derivative of the cone is empty. -/
theorem Cone.iteratedDerivedSet_add_one_eq_empty {X : Type} [TopologicalSpace X]
    {a : Ordinal.{0}} (h : (univ : Set X)ᵈ[a] = ∅) : (univ : Set (Cone X))ᵈ[a + 1] = ∅ := by
  refine iteratedDerivedSet_add_one_eq_empty_of_subset_singleton (p := SCone.top) fun c hc ↦ ?_
  induction c using SCone.rec with
  | htop => rfl
  | hmk p =>
    exfalso
    obtain ⟨k, x⟩ := p
    have hemb : IsOpenEmbedding fun x : X ↦ (SCone.mk ⟨k, x⟩ : Cone X) :=
      SCone.isOpenEmbedding_mk.comp IsOpenEmbedding.sigmaMk
    have hx : x ∈ (univ : Set X)ᵈ[a] := by
      rw [← hemb.preimage_iteratedDerivedSet_univ]
      exact hc
    rw [h] at hx
    exact hx

/-- If the derivatives of `X` of order below `a` are nonempty, the top of the cone lies in the
`a`-th derivative of the cone. -/
theorem Cone.top_mem_iteratedDerivedSet {X : Type} [TopologicalSpace X] (a : Ordinal.{0})
    (h : ∀ b < a, ((univ : Set X)ᵈ[b]).Nonempty) :
    (SCone.top : Cone X) ∈ (univ : Set (Cone X))ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    refine mem_iteratedDerivedSet_add_one.mpr
      ⟨ih fun b hb ↦ h b (hb.trans (lt_add_one a)), ?_⟩
    obtain ⟨x, hx⟩ := h a (lt_add_one a)
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp hU
    have hemb : IsOpenEmbedding fun x : X ↦ (SCone.mk ⟨N, x⟩ : Cone X) :=
      SCone.isOpenEmbedding_mk.comp IsOpenEmbedding.sigmaMk
    have hmem : x ∈ (fun x : X ↦ (SCone.mk ⟨N, x⟩ : Cone X)) ⁻¹' (univ : Set (Cone X))ᵈ[a] := by
      rw [hemb.preimage_iteratedDerivedSet_univ]
      exact hx
    exact ⟨SCone.mk ⟨N, x⟩, ⟨hN (SCone.mk_mem_tail.mpr le_rfl), hmem⟩, SCone.mk_ne_top _⟩
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha]
    exact mem_iInter.mpr fun b ↦ ih b.1 b.2 fun c hc ↦ h c (hc.trans b.2)

/-- The iterated cones over a point: a point, a convergent sequence, …. -/
def itCone : ℕ → Tm
  | 0 => .pt
  | n + 1 => .cone (itCone n)

/-- The `n`-th iterated cone has rank exactly `n + 1`. -/
theorem itCone_rank (n : ℕ) :
    ((univ : Set (itCone n).space)ᵈ[(n : Ordinal.{0})]).Nonempty ∧
      (univ : Set (itCone n).space)ᵈ[((n : Ordinal.{0}) + 1)] = ∅ := by
  induction n with
  | zero =>
    refine ⟨⟨PUnit.unit, ?_⟩, ?_⟩
    · rw [Nat.cast_zero, iteratedDerivedSet_zero]
      exact mem_univ _
    · exact iteratedDerivedSet_add_one_eq_empty_of_subset_singleton (p := PUnit.unit)
        fun x _ ↦ Subsingleton.elim (α := PUnit) x _
  | succ n ih =>
    have hne : ∀ b < ((n + 1 : ℕ) : Ordinal.{0}),
        ((univ : Set (itCone n).space)ᵈ[b]).Nonempty := fun b hb ↦ by
      rw [Nat.cast_succ, Order.lt_add_one_iff] at hb
      exact ih.1.mono (iteratedDerivedSet_antitone _ hb)
    refine ⟨⟨SCone.top, Cone.top_mem_iteratedDerivedSet (X := (itCone n).space) _ hne⟩, ?_⟩
    rw [Nat.cast_succ]
    exact Cone.iteratedDerivedSet_add_one_eq_empty (X := (itCone n).space) ih.2

/-- **The hypotheses of `not_precedes_of_limit_rank` can be satisfied**: there is a set of reals
of Cantor-Bendixson rank `ω`. -/
theorem exists_limit_rank : ∃ C : Set ℝ, C.Countable ∧ Order.IsSuccLimit (Ordinal.omega0.{0}) ∧
    Cᵈ[Ordinal.omega0.{0}] = ∅ ∧ ∀ a < Ordinal.omega0.{0}, (Cᵈ[a]).Nonempty := by
  obtain ⟨g, hg⟩ := sigma_emb_real (X := fun n ↦ (itCone n).space) fun n ↦ Tm.emb_real (itCone n)
  have hder : ∀ a, (range g)ᵈ[a] = g '' (univ : Set (Σ n, (itCone n).space))ᵈ[a] := fun a ↦ by
    rw [hg.image_iteratedDerivedSet, image_univ]
  have hmk : ∀ n, IsOpenEmbedding
      fun x : (itCone n).space ↦ (⟨n, x⟩ : Σ n, (itCone n).space) :=
    fun n ↦ @IsOpenEmbedding.sigmaMk ℕ (fun n ↦ (itCone n).space) _ n
  have hempty : (range g)ᵈ[Ordinal.omega0.{0}] = ∅ := by
    rw [hder, image_eq_empty, eq_empty_iff_forall_notMem]
    rintro ⟨n, x⟩ hx
    have h1 : (⟨n, x⟩ : Σ n, (itCone n).space) ∈
        (univ : Set (Σ n, (itCone n).space))ᵈ[((n : Ordinal.{0}) + 1)] :=
      iteratedDerivedSet_antitone _
        (Order.add_one_le_of_lt (Ordinal.natCast_lt_omega0 n)) hx
    have h2 : x ∈ (fun x : (itCone n).space ↦ (⟨n, x⟩ : Σ n, (itCone n).space)) ⁻¹'
        (univ : Set (Σ n, (itCone n).space))ᵈ[((n : Ordinal.{0}) + 1)] := h1
    rw [(hmk n).preimage_iteratedDerivedSet_univ, (itCone_rank n).2] at h2
    exact h2
  refine ⟨range g, countable_of_iteratedDerivedSet_eq_empty hempty, Ordinal.isSuccLimit_omega0,
    hempty, fun a ha ↦ ?_⟩
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ha
  obtain ⟨x, hx⟩ := (itCone_rank n).1
  rw [hder]
  refine ⟨g ⟨n, x⟩, ⟨n, x⟩, ?_, rfl⟩
  have h2 : x ∈ (fun x : (itCone n).space ↦ (⟨n, x⟩ : Σ n, (itCone n).space)) ⁻¹'
      (univ : Set (Σ n, (itCone n).space))ᵈ[(n : Ordinal.{0})] := by
    rw [(hmk n).preimage_iteratedDerivedSet_univ]
    exact hx
  exact h2

end Funktor.Open.P58
