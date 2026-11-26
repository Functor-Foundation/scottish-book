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
import Funktor.Open.P58.GoodFlat
import Funktor.Open.P58.LimitRank

/-!
# The package of small spaces for a limit ordinal (towards Scottish Book Problem 58, part (b))

Let `o` be a limit ordinal and `L` a set of reals of Cantor-Bendixson rank exactly `o`
(`RankExactly o L`: the `o`-th derivative is empty, the derivatives of order below `o` are not).
A space is *small* (`SmallO o L`) if it embeds in `L` and has an empty derivative of some order
below `o`.

* `exists_rankSeq`: a sequence of points `b k` of `L` of ranks `r k` with
  `2 * (r k + 1) ≤ r (k + 1)`, cofinal in `o`, with clopen neighbourhoods `N k` that meet the
  `r k`-th derivative only in `b k` (`RankSeq`).
* `pkg`: the package `SmallPkg` with `L`, the blocks `N k` and the small spaces.
* `pkg_regular`: the package is regular (`SmallPkg.Regular`).

The proofs use the absorption lemma (`absorb`) and the uniqueness of the space of limit rank
(`emb_of_limit_rank`).
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58 CantorBendixson

section derived

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]
  {a b c : Ordinal.{0}}

theorem derived_empty_mono {s : Set X} (hab : a ≤ b) (h : sᵈ[a] = ∅) : sᵈ[b] = ∅ :=
  subset_empty_iff.mp (h ▸ iteratedDerivedSet_antitone s hab)

/-- A space covered by open copies of spaces with empty `c`-th derivative has empty `c`-th
derivative. -/
theorem derived_empty_of_cover
    (h : ∀ t : T, ∃ (Z : Type) (_ : TopologicalSpace Z) (f : Z → T),
      IsOpenEmbedding f ∧ t ∈ range f ∧ (univ : Set Z)ᵈ[c] = ∅) :
    (univ : Set T)ᵈ[c] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro t ht
  obtain ⟨Z, _, f, hf, ⟨z, rfl⟩, hZ⟩ := h t
  have hz : z ∈ f ⁻¹' (univ : Set T)ᵈ[c] := ht
  rw [hf.preimage_iteratedDerivedSet_univ, hZ] at hz
  exact hz

theorem derived_empty_sum (hX : (univ : Set X)ᵈ[c] = ∅) (hY : (univ : Set Y)ᵈ[c] = ∅) :
    (univ : Set (X ⊕ Y))ᵈ[c] = ∅ := by
  refine derived_empty_of_cover ?_
  rintro (x | y)
  · exact ⟨X, inferInstance, Sum.inl, IsOpenEmbedding.inl, ⟨x, rfl⟩, hX⟩
  · exact ⟨Y, inferInstance, Sum.inr, IsOpenEmbedding.inr, ⟨y, rfl⟩, hY⟩

theorem derived_empty_sigma {κ : Type} {B : κ → Type} [∀ k, TopologicalSpace (B k)]
    (h : ∀ k, (univ : Set (B k))ᵈ[c] = ∅) : (univ : Set (Σ k, B k))ᵈ[c] = ∅ := by
  refine derived_empty_of_cover ?_
  rintro ⟨k, x⟩
  exact ⟨B k, inferInstance, Sigma.mk k, IsOpenEmbedding.sigmaMk, ⟨x, rfl⟩, h k⟩

theorem derived_empty_of_emb (e : X ≼ Y) (hY : (univ : Set Y)ᵈ[c] = ∅) :
    (univ : Set X)ᵈ[c] = ∅ := by
  obtain ⟨f, hf⟩ := e
  exact iteratedDerivedSet_univ_eq_empty_of_map hf.continuous hf.injective fun s ↦ by simp [hY]

theorem derived_nonempty_of_emb (e : X ≼ Y) (hX : ((univ : Set X)ᵈ[c]).Nonempty) :
    ((univ : Set Y)ᵈ[c]).Nonempty := by
  rw [nonempty_iff_ne_empty] at hX ⊢
  exact fun hY ↦ hX (derived_empty_of_emb e hY)

/-- If the `a`-th derivatives of the blocks are empty, the `(a + 1)`-th derivative of the cone
is empty. -/
theorem SCone.derived_add_one_empty {B : ℕ → Type} [∀ n, TopologicalSpace (B n)]
    (h : ∀ n, (univ : Set (B n))ᵈ[a] = ∅) : (univ : Set (SCone B))ᵈ[a + 1] = ∅ := by
  refine iteratedDerivedSet_add_one_eq_empty_of_subset_singleton (p := SCone.top) fun x hx ↦ ?_
  induction x using SCone.rec with
  | htop => rfl
  | hmk p =>
    exfalso
    have hp : p ∈ (univ : Set (Σ n, B n))ᵈ[a] := by
      rw [← (SCone.isOpenEmbedding_mk (X := B)).preimage_iteratedDerivedSet_univ]
      exact hx
    rw [derived_empty_sigma h] at hp
    exact hp

/-- If for every `b < a` blocks with arbitrarily large indices have nonempty `b`-th derivative,
the top of the cone lies in the `a`-th derivative of the cone. -/
theorem SCone.top_mem_derived {B : ℕ → Type} [∀ n, TopologicalSpace (B n)] (a : Ordinal.{0})
    (h : ∀ b < a, ∀ N, ∃ n, N ≤ n ∧ ((univ : Set (B n))ᵈ[b]).Nonempty) :
    (SCone.top : SCone B) ∈ (univ : Set (SCone B))ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    refine mem_iteratedDerivedSet_add_one.mpr
      ⟨ih fun b hb ↦ h b (hb.trans (lt_add_one a)), ?_⟩
    rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨N, hN⟩ := SCone.mem_nhds_top.mp hU
    obtain ⟨n, hn, x, hx⟩ := h a (lt_add_one a) N
    have hemb : IsOpenEmbedding fun x : B n ↦ (SCone.mk ⟨n, x⟩ : SCone B) :=
      SCone.isOpenEmbedding_mk.comp IsOpenEmbedding.sigmaMk
    have hmem : x ∈ (fun x : B n ↦ (SCone.mk ⟨n, x⟩ : SCone B)) ⁻¹'
        (univ : Set (SCone B))ᵈ[a] := by
      rw [hemb.preimage_iteratedDerivedSet_univ]
      exact hx
    exact ⟨SCone.mk ⟨n, x⟩, ⟨hN (SCone.mk_mem_tail.mpr hn), hmem⟩, SCone.mk_ne_top _⟩
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha]
    exact mem_iInter.mpr fun b ↦ ih b.1 b.2 fun c hc ↦ h c (hc.trans b.2)

end derived

/-- A strictly increasing choice from a property that holds for arbitrarily large indices. -/
theorem exists_strictMono_of_forall {p : ℕ → ℕ → Prop} (h : ∀ n K, ∃ k, K ≤ k ∧ p n k) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n, p n (φ n) := by
  choose g hg1 hg2 using h
  let φ : ℕ → ℕ := fun n ↦ Nat.rec (g 0 0) (fun n k ↦ g (n + 1) (k + 1)) n
  refine ⟨φ, strictMono_nat_of_lt_succ fun n ↦ ?_, fun n ↦ ?_⟩
  · exact Nat.lt_of_succ_le (hg1 (n + 1) (φ n + 1))
  · cases n with
    | zero => exact hg2 0 0
    | succ n => exact hg2 (n + 1) (φ n + 1)

/-- `L` has Cantor-Bendixson rank exactly the limit ordinal `o`. -/
structure RankExactly (o : Ordinal.{0}) (L : Set ℝ) : Prop where
  lim : Order.IsSuccLimit o
  empty : (univ : Set L)ᵈ[o] = ∅
  nonempty : ∀ a < o, ((univ : Set L)ᵈ[a]).Nonempty

/-- A space is small if it embeds in `L` and has an empty derivative of order below `o`. -/
def SmallO (o : Ordinal.{0}) (L : Set ℝ) (X : Type) [TopologicalSpace X] : Prop :=
  (X ≼ L) ∧ ∃ a < o, (univ : Set X)ᵈ[a] = ∅

section rank

variable {o : Ordinal.{0}} {L : Set ℝ}

theorem RankExactly.countable (h : RankExactly o L) : L.Countable := by
  have hc : (univ : Set L).Countable := countable_of_iteratedDerivedSet_eq_empty h.empty
  exact Set.countable_coe_iff.mp (countable_univ_iff.mp hc)

theorem RankExactly.zd (h : RankExactly o L) : ZD L := zd_of_countable h.countable

/-- A space that embeds in the line and has empty `o`-th derivative embeds in `L`. -/
theorem RankExactly.flat_emb (h : RankExactly o L) {T : Type} [TopologicalSpace T] (e : T ≼ ℝ)
    (hT : (univ : Set T)ᵈ[o] = ∅) : T ≼ L := by
  obtain ⟨f, hf⟩ := e
  have := hf.t1Space
  have : SecondCountableTopology T := hf.isInducing.secondCountableTopology
  have hc : (univ : Set T).Countable := countable_of_iteratedDerivedSet_eq_empty hT
  have hzd : ZD T := ZD.of_emb (Emb.of_homeomorph hf.toHomeomorph)
    (zd_of_countable (hc.image f |>.mono (by rw [image_univ])))
  exact emb_of_limit_rank h.lim hzd hT h.zd h.empty h.nonempty

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

theorem SmallO.mono (e : X ≼ Y) (hY : SmallO o L Y) : SmallO o L X := by
  obtain ⟨hYL, a, ha, hYa⟩ := hY
  exact ⟨e.trans hYL, a, ha, derived_empty_of_emb e hYa⟩

theorem SmallO.emb_real (hX : SmallO o L X) : X ≼ ℝ := hX.1.trans (emb_subtype L)

theorem SmallO.flat (hX : SmallO o L X) : (univ : Set X)ᵈ[o] = ∅ := by
  obtain ⟨-, a, ha, hXa⟩ := hX
  exact derived_empty_mono ha.le hXa

theorem SmallO.sum (h : RankExactly o L) (hX : SmallO o L X) (hY : SmallO o L Y) :
    SmallO o L (X ⊕ Y) := by
  obtain ⟨a, ha, hXa⟩ := hX.2
  obtain ⟨b, hb, hYb⟩ := hY.2
  have hab : (univ : Set (X ⊕ Y))ᵈ[max a b] = ∅ :=
    derived_empty_sum (derived_empty_mono (le_max_left a b) hXa)
      (derived_empty_mono (le_max_right a b) hYb)
  exact ⟨h.flat_emb (sum_emb_real hX.emb_real hY.emb_real)
    (derived_empty_mono (max_lt ha hb).le hab), max a b, max_lt ha hb, hab⟩

/-- The admissibility of a small space: `T₁`, second countable, with a basis of clopen sets. -/
theorem SmallO.adm (h : RankExactly o L) (hX : SmallO o L X) :
    T1Space X ∧ SecondCountableTopology X ∧ ZD X := by
  obtain ⟨f, hf⟩ := hX.1
  exact ⟨hf.t1Space, hf.isInducing.secondCountableTopology, ZD.of_emb ⟨f, hf⟩ h.zd⟩

theorem RankExactly.omega (h : RankExactly o L) : (Σ _ : ℕ, L) ≼ L :=
  h.flat_emb (sigma_emb_real fun _ ↦ emb_subtype L) (derived_empty_sigma fun _ ↦ h.empty)

theorem RankExactly.sub (h : RankExactly o L) (S : Set L) : SmallO o L S ∨ (L ≼ S) := by
  by_cases hS : ∃ a < o, (univ : Set S)ᵈ[a] = ∅
  · exact Or.inl ⟨emb_subtype S, hS⟩
  · push Not at hS
    exact Or.inr (emb_of_limit_rank h.lim h.zd h.empty (ZD.of_emb (emb_subtype S) h.zd)
      (derived_empty_of_emb (emb_subtype S) h.empty) hS)

end rank

/-- A sequence of points of `L` of quickly growing ranks, cofinal in `o`, with clopen
neighbourhoods that isolate them in the derivative of their rank. -/
structure RankSeq (o : Ordinal.{0}) (L : Set ℝ) where
  /-- The points. -/
  b : ℕ → L
  /-- Their ranks. -/
  r : ℕ → Ordinal.{0}
  /-- Their neighbourhoods. -/
  N : ℕ → Set L
  r_lt : ∀ k, r k < o
  mem : ∀ k, b k ∈ (univ : Set L)ᵈ[r k]
  grow : ∀ k, 2 * (r k + 1) ≤ r (k + 1)
  cof : ∀ a < o, ∃ k, a ≤ r k
  clopen : ∀ k, IsClopen (N k)
  mem_N : ∀ k, b k ∈ N k
  inter : ∀ k, N k ∩ (univ : Set L)ᵈ[r k] ⊆ {b k}

section seq

variable {o : Ordinal.{0}} {L : Set ℝ}

theorem exists_rankSeq (h : RankExactly o L) : Nonempty (RankSeq o L) := by
  have hne : Nonempty L := (h.nonempty 0 h.lim.bot_lt).to_subtype.map Subtype.val
  have := h.countable.to_subtype
  obtain ⟨e, he⟩ := exists_surjective_nat L
  have hrank : ∀ x : L, ∃ b < o, x ∈ (univ : Set L)ᵈ[b] ∧ x ∉ (univ : Set L)ᵈ[b + 1] :=
    fun x ↦ exists_mem_notMem_add_one (mem_univ x) (by simp [h.empty])
  choose ρ hρlt hρmem hρnot using hrank
  have hle : ∀ (x : L) (c : Ordinal.{0}), x ∈ (univ : Set L)ᵈ[c] → c ≤ ρ x := by
    intro x c hx
    by_contra hcon
    exact hρnot x (iteratedDerivedSet_antitone _ (Order.add_one_le_of_lt (not_le.mp hcon)) hx)
  have hpick : ∀ c < o, ∃ x : L, x ∈ (univ : Set L)ᵈ[c] := h.nonempty
  choose! pk hpk using hpick
  let b : ℕ → L := fun k ↦
    Nat.rec (pk (ρ (e 0))) (fun k x ↦ pk (max (2 * (ρ x + 1)) (ρ (e (k + 1))))) k
  have hstep : ∀ x : L, 2 * (ρ x + 1) < o := fun x ↦
    Ordinal.two_mul_lt_of_isSuccLimit h.lim (h.lim.add_one_lt (hρlt x))
  have hb_succ : ∀ k, b (k + 1) = pk (max (2 * (ρ (b k) + 1)) (ρ (e (k + 1)))) := fun k ↦ rfl
  have hc_lt : ∀ k, max (2 * (ρ (b k) + 1)) (ρ (e (k + 1))) < o := fun k ↦
    max_lt (hstep (b k)) (hρlt (e (k + 1)))
  have hge : ∀ k, max (2 * (ρ (b k) + 1)) (ρ (e (k + 1))) ≤ ρ (b (k + 1)) := fun k ↦ by
    rw [hb_succ]
    exact hle _ _ (hpk _ (hc_lt k))
  have hcof : ∀ j, ρ (e j) ≤ ρ (b j) := by
    intro j
    cases j with
    | zero => exact hle _ _ (hpk _ (hρlt (e 0)))
    | succ k => exact (le_max_right _ _).trans (hge k)
  have hiso : ∀ k, ∃ N : Set L, IsClopen N ∧ b k ∈ N ∧
      N ∩ (univ : Set L)ᵈ[ρ (b k)] ⊆ {b k} := by
    intro k
    obtain ⟨U, hU, hUx⟩ := exists_nhds_inter_subset_singleton (hρmem (b k)) (hρnot (b k))
    obtain ⟨N, hN, hbN, hNU⟩ := h.zd (b k) U hU
    exact ⟨N, hN, hbN, fun y hy ↦ hUx ⟨hNU hy.1, hy.2⟩⟩
  choose N hNcl hbN hNi using hiso
  exact ⟨{ b := b, r := fun k ↦ ρ (b k), N := N, r_lt := fun k ↦ hρlt (b k),
           mem := fun k ↦ hρmem (b k), grow := fun k ↦ (le_max_left _ _).trans (hge k),
           cof := fun a ha ↦ by
             obtain ⟨x, hx⟩ := h.nonempty a ha
             obtain ⟨j, rfl⟩ := he x
             exact ⟨j, (hle _ _ hx).trans (hcof j)⟩,
           clopen := hNcl, mem_N := hbN, inter := hNi }⟩

variable (s : RankSeq o L)

theorem RankSeq.r_lt_succ (k : ℕ) : s.r k < s.r (k + 1) :=
  calc s.r k < s.r k + 1 := lt_add_one _
    _ ≤ 2 * (s.r k + 1) := Ordinal.le_mul_right _ (by norm_num)
    _ ≤ s.r (k + 1) := s.grow k

theorem RankSeq.r_strictMono : StrictMono s.r := strictMono_nat_of_lt_succ s.r_lt_succ

/-- Ranks at least `a` occur at arbitrarily large indices. -/
theorem RankSeq.cof' {a : Ordinal.{0}} (ha : a < o) (K : ℕ) : ∃ k, K ≤ k ∧ a ≤ s.r k := by
  obtain ⟨j, hj⟩ := s.cof a ha
  exact ⟨max j K, le_max_right j K, hj.trans (s.r_strictMono.monotone (le_max_left j K))⟩

/-- The blocks of the second base space. -/
abbrev RankSeq.Q (k : ℕ) : Type := ↥(s.N k)

theorem RankSeq.Q_derived_empty (k : ℕ) : (univ : Set (s.Q k))ᵈ[s.r k + 1] = ∅ :=
  iteratedDerivedSet_add_one_eq_empty_of_inter (s.inter k)

theorem RankSeq.Q_derived_nonempty (k : ℕ) {c : Ordinal.{0}} (hc : c ≤ s.r k) :
    ((univ : Set (s.Q k))ᵈ[c]).Nonempty := by
  refine ⟨⟨s.b k, s.mem_N k⟩, ?_⟩
  have hemb : IsOpenEmbedding (Subtype.val : s.Q k → L) :=
    (s.clopen k).isOpen.isOpenEmbedding_subtypeVal
  rw [← hemb.preimage_iteratedDerivedSet_univ]
  exact iteratedDerivedSet_antitone _ hc (s.mem k)

theorem RankSeq.small_Q (h : RankExactly o L) (k : ℕ) : SmallO o L (s.Q k) :=
  ⟨emb_subtype _, s.r k + 1, h.lim.add_one_lt (s.r_lt k), s.Q_derived_empty k⟩

/-- A space with empty `a`-th derivative embeds in the block `Q k` as soon as `2 * a ≤ r k`. -/
theorem RankSeq.emb_Q (h : RankExactly o L) {D : Type} [TopologicalSpace D]
    (hD : SmallO o L D) {a : Ordinal.{0}} (ha : (univ : Set D)ᵈ[a] = ∅) {k : ℕ}
    (hk : 2 * a ≤ s.r k) : D ≼ s.Q k := by
  obtain ⟨_, _, hzd⟩ := hD.adm h
  obtain ⟨y, hy⟩ := s.Q_derived_nonempty k hk
  exact (absorb a hzd ha y hy univ univ_mem).trans (emb_subtype _)

/-- A block embeds in every space that embeds in `L` and has a nonempty derivative of order
`2 * (r k + 1)`. -/
theorem RankSeq.Q_emb (h : RankExactly o L) {D : Type} [TopologicalSpace D] (hD : D ≼ L) (k : ℕ)
    (hne : ((univ : Set D)ᵈ[2 * (s.r k + 1)]).Nonempty) : s.Q k ≼ D := by
  obtain ⟨f, hf⟩ := hD
  have e1 : D ≼ range f := Emb.of_homeomorph hf.toHomeomorph
  obtain ⟨y, hy⟩ := derived_nonempty_of_emb e1 hne
  have hzdQ : ZD (s.Q k) := ZD.of_emb (emb_subtype _) h.zd
  exact ((absorb (s.r k + 1) hzdQ (s.Q_derived_empty k) y hy univ univ_mem).trans
    (emb_subtype _)).trans (emb_of_range hf)

theorem RankSeq.scone_emb (h : RankExactly o L) {D : ℕ → Type} [∀ n, TopologicalSpace (D n)]
    (hD : ∀ n, SmallO o L (D n)) : SCone D ≼ SCone s.Q := by
  choose a ha hDa using fun n ↦ (hD n).2
  obtain ⟨φ, hφ, hφa⟩ := exists_strictMono_of_forall (p := fun n k ↦ 2 * a n ≤ s.r k)
    fun n K ↦ s.cof' (Ordinal.two_mul_lt_of_isSuccLimit h.lim (ha n)) K
  exact (SCone.emb_of_blocks (Y := fun n ↦ s.Q (φ n)) fun n ↦
    s.emb_Q h (hD n) (hDa n) (hφa n)).trans (SCone.emb_subseq (X := s.Q) φ hφ)

theorem RankSeq.scone_small_or (h : RankExactly o L) {D : ℕ → Type}
    [∀ n, TopologicalSpace (D n)] (hD : ∀ n, SmallO o L (D n)) :
    SmallO o L (SCone D) ∨ (SCone s.Q ≼ SCone D) := by
  by_cases hbd : ∃ c < o, ∀ n, (univ : Set (D n))ᵈ[c] = ∅
  · obtain ⟨c, hc, hDc⟩ := hbd
    have hS : (univ : Set (SCone D))ᵈ[c + 1] = ∅ := SCone.derived_add_one_empty hDc
    have hc1 : c + 1 < o := h.lim.add_one_lt hc
    exact Or.inl ⟨h.flat_emb (SCone.emb_real fun n ↦ (hD n).emb_real)
      (derived_empty_mono hc1.le hS), c + 1, hc1, hS⟩
  · push Not at hbd
    choose a ha hDa using fun n ↦ (hD n).2
    have hfin : ∀ J : ℕ, ∃ c < o, ∀ n < J, (univ : Set (D n))ᵈ[c] = ∅ := by
      intro J
      induction J with
      | zero => exact ⟨0, h.lim.bot_lt, fun n hn ↦ absurd hn (Nat.not_lt_zero n)⟩
      | succ J ih =>
        obtain ⟨c, hc, hcJ⟩ := ih
        refine ⟨max c (a J), max_lt hc (ha J), fun n hn ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn' | rfl
        · exact derived_empty_mono (le_max_left _ _) (hcJ n hn')
        · exact derived_empty_mono (le_max_right _ _) (hDa n)
    have hfar : ∀ k J, ∃ j, J ≤ j ∧ (s.Q k ≼ D j) := by
      intro k J
      obtain ⟨c, hc, hcJ⟩ := hfin J
      have hk : 2 * (s.r k + 1) < o :=
        Ordinal.two_mul_lt_of_isSuccLimit h.lim (h.lim.add_one_lt (s.r_lt k))
      obtain ⟨n, hn⟩ := hbd (max (2 * (s.r k + 1)) c) (max_lt hk hc)
      have hJn : J ≤ n := by
        by_contra hcon
        exact hn.ne_empty (derived_empty_mono (le_max_right _ _) (hcJ n (not_le.mp hcon)))
      exact ⟨n, hJn, s.Q_emb h (hD n).1 k
        (hn.mono (iteratedDerivedSet_antitone _ (le_max_left _ _)))⟩
    obtain ⟨ψ, hψ, hψe⟩ := exists_strictMono_of_forall hfar
    exact Or.inr ((SCone.emb_of_blocks (X := s.Q) (Y := fun k ↦ D (ψ k)) hψe).trans
      (SCone.emb_subseq (X := D) ψ hψ))

/-- The package of small spaces of a set of limit rank. -/
def pkg (h : RankExactly o L) (s : RankSeq o L) : SmallPkg where
  Small := fun X _ ↦ SmallO o L X
  L := L
  Q := s.Q
  small_mono := fun e hY ↦ hY.mono e
  small_sum := fun hX hY ↦ hX.sum h hY
  small_emb := fun hX ↦ hX.1
  omega_L := h.omega
  sub_L := h.sub
  small_Q := s.small_Q h
  scone_emb := fun hD ↦ s.scone_emb h hD
  scone_small_or := fun hD ↦ s.scone_small_or h hD

/-- The package of a set of limit rank is regular. -/
theorem pkg_regular (h : RankExactly o L) (s : RankSeq o L) : (pkg h s).Regular where
  t1_L := inferInstanceAs (T1Space L)
  zd_L := h.zd
  sc_L := scattered_of_iteratedDerivedSet h.empty
  t1_Q := fun k ↦ inferInstanceAs (T1Space (s.Q k))
  zd_Q := fun k ↦ ZD.of_emb (emb_subtype _) h.zd
  sc_Q := fun k ↦ scattered_of_iteratedDerivedSet (s.Q_derived_empty k)
  Q_mono := fun k ↦ s.emb_Q h (s.small_Q h k) (s.Q_derived_empty k) (s.grow k)
  L_emb := by
    rcases (pkg h s).sigma_small_or (pkg h s).small_Q with hs | hl
    · exfalso
      obtain ⟨-, a, ha, hE⟩ := hs
      obtain ⟨k, hk⟩ := s.cof a ha
      have hne := derived_nonempty_of_emb
        (⟨Sigma.mk k, IsEmbedding.sigmaMk⟩ : s.Q k ≼ Σ k, s.Q k) (s.Q_derived_nonempty k hk)
      exact hne.ne_empty hE
    · exact hl.trans (emb_sigma_scone (X := s.Q))
  not_emb := by
    intro hc
    have htop : (SCone.top : SCone s.Q) ∈ (univ : Set (SCone s.Q))ᵈ[o] :=
      SCone.top_mem_derived o fun b hb N ↦ by
        obtain ⟨k, hk, hbk⟩ := s.cof' hb N
        exact ⟨k, hk, s.Q_derived_nonempty k hbk⟩
    exact (derived_nonempty_of_emb hc ⟨_, htop⟩).ne_empty h.empty

end seq

end Funktor.Open.P58
