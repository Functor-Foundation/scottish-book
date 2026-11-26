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
import FormalConjecturesForMathlib.Topology.CantorBendixson

/-!
# Problem 58: points of high Cantor-Bendixson rank absorb spaces of low rank

Notation: `Xᵈ[a]` is the `a`-th Cantor-Bendixson derivative (`CantorBendixson.iteratedDerivedSet`,
`a` an ordinal) of the whole space `X`.

* `isOpenEmbedding_sigma_val`, `emb_sigma_of_clopen_cover`, `exists_emb_sigma_of_clopen_nhds`:
  disjoint open sets form a disjoint sum; a space covered by a sequence of clopen sets embeds in
  their disjoint sum.
* `exists_shells`: around an accumulation point `z` of each of the sets `D n` of a metric space
  there are pairwise disjoint open sets `W n`, each meeting `D n`, which converge to `z`.
* `SCone.isEmbedding_of_tendsto`: a criterion for a map of a cone into a `T₁` space to be an
  embedding.
* `SCone.emb_of_accPt`: a cone embeds in every neighbourhood of a point `z` of a metric space if
  `z` is an accumulation point of points all of whose neighbourhoods contain the `n`-th block.
* `absorb` (the absorption lemma): if `P` is a second-countable `T₁` space with a basis of clopen
  sets and `Pᵈ[α] = ∅`, then `P` embeds in every neighbourhood of every point of `Yᵈ[2 * α]`, for
  every metric space `Y`. (Some loss in the rank is necessary: a point to which a sequence of
  infinite discrete spaces converges has empty second derivative, and countably many copies of
  this space do not embed in the space `ω² + 1`, whose second derivative is nonempty.)
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58 CantorBendixson

universe u

section sigma

/-- Pairwise disjoint open subspaces form a disjoint sum. -/
theorem isOpenEmbedding_sigma_val {X : Type*} [TopologicalSpace X] (V : ℕ → Set X)
    (hV : ∀ k, IsOpen (V k)) (hdisj : ∀ i j x, x ∈ V i → x ∈ V j → i = j) :
    IsOpenEmbedding fun p : Σ k, ↥(V k) ↦ (p.2.1 : X) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_sigma fun k ↦ continuous_subtype_val) ?_
    (isOpenMap_sigma.mpr fun k ↦ (hV k).isOpenMap_subtype_val)
  rintro ⟨k, a⟩ ⟨k', a'⟩ h
  have h' : a.1 = a'.1 := h
  have hk : k = k' := hdisj k k' a.1 a.2 (h' ▸ a'.2)
  subst hk
  rw [Subtype.ext h']

/-- A space covered by a sequence of clopen sets embeds in their disjoint sum. -/
theorem emb_sigma_of_clopen_cover {X : Type*} [TopologicalSpace X] (V : ℕ → Set X)
    (hV : ∀ k, IsClopen (V k)) (hcov : ∀ x, ∃ k, x ∈ V k) : X ≼ Σ k, ↥(V k) := by
  classical
  let A : ℕ → Set X := fun k ↦ {x | Nat.find (hcov x) = k}
  have hAV : ∀ k, A k ⊆ V k := fun k x hx ↦ by
    have h1 := Nat.find_spec (hcov x)
    rwa [show Nat.find (hcov x) = k from hx] at h1
  have hAopen : ∀ k, IsOpen (A k) := by
    intro k
    have hA : A k = V k ∩ ⋂ j ∈ Finset.range k, (V j)ᶜ := by
      ext x
      simp only [A, mem_ofPred_eq, Nat.find_eq_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
        mem_compl_iff]
    rw [hA]
    exact (hV k).isOpen.inter (isOpen_biInter_finset fun j _ ↦ (hV j).isClosed.isOpen_compl)
  have hΦ := isOpenEmbedding_sigma_val A hAopen fun i j x hi hj ↦ Eq.trans (Eq.symm hi) hj
  have hsurj : Function.Surjective fun p : Σ k, ↥(A k) ↦ (p.2.1 : X) :=
    fun x ↦ ⟨⟨Nat.find (hcov x), ⟨x, rfl⟩⟩, rfl⟩
  exact (emb_symm_of_surjective hΦ.isEmbedding hsurj).trans
    (Emb.sigma' fun k ↦ emb_inclusion (hAV k))

/-- In a nonempty second-countable space, every family of clopen neighbourhoods of the points has
a sequence of members whose disjoint sum contains the space. -/
theorem exists_emb_sigma_of_clopen_nhds {X : Type*} [TopologicalSpace X]
    [SecondCountableTopology X] [Nonempty X] (Q : X → Set X) (hQ : ∀ x, IsClopen (Q x))
    (hxQ : ∀ x, x ∈ Q x) : ∃ f : ℕ → X, X ≼ Σ k, ↥(Q (f k)) := by
  obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
    fun x ↦ (hQ x).isOpen.mem_nhds (hxQ x)
  have hmem : ∀ x, ∃ y ∈ s, x ∈ Q y := fun x ↦ by
    have hx : x ∈ ⋃ y ∈ s, Q y := hcov ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
    exact ⟨y, hy, hxy⟩
  have hsne : s.Nonempty := by
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨y, hy, -⟩ := hmem x
    exact ⟨y, hy⟩
  obtain ⟨f, hf⟩ := hs.exists_eq_range hsne
  refine ⟨f, emb_sigma_of_clopen_cover (fun k ↦ Q (f k)) (fun k ↦ hQ (f k)) fun x ↦ ?_⟩
  obtain ⟨y, hy, hxy⟩ := hmem x
  rw [hf] at hy
  obtain ⟨k, rfl⟩ := hy
  exact ⟨k, hxy⟩

end sigma

section shells

/-- Around a point `z` of a metric space which is an accumulation point of each of the sets
`D n` there are pairwise disjoint open sets `W n`, inside a given neighbourhood of `z`, such that
`W n` meets `D n`, every neighbourhood of `z` contains almost all `W n`, and for every `N` some
neighbourhood of `z` misses `W n` for `n < N`. -/
theorem exists_shells {Y : Type*} [MetricSpace Y] (z : Y) (D : ℕ → Set Y)
    (hz : ∀ n, AccPt z (𝓟 (D n))) {U : Set Y} (hU : U ∈ 𝓝 z) :
    ∃ W : ℕ → Set Y, (∀ n, IsOpen (W n)) ∧ (∀ n, W n ⊆ U) ∧ (∀ n, ∃ w ∈ D n, w ∈ W n) ∧
      (∀ i j y, y ∈ W i → y ∈ W j → i = j) ∧
      (∀ O ∈ 𝓝 z, ∃ N, ∀ n, N ≤ n → W n ⊆ O) ∧
      (∀ N, ∃ O ∈ 𝓝 z, ∀ n y, y ∈ W n → y ∈ O → N ≤ n) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  have hpick : ∀ (n : ℕ) (δ : ℝ), 0 < δ → ∃ w, w ∈ D n ∧ w ≠ z ∧ dist w z < δ := by
    intro n δ hδ
    obtain ⟨w, ⟨hw1, hw2⟩, hw3⟩ :=
      accPt_iff_nhds.mp (hz n) (Metric.ball z δ) (Metric.ball_mem_nhds z hδ)
    exact ⟨w, hw2, hw3, hw1⟩
  have : Nonempty Y := ⟨z⟩
  choose! pick hpick using hpick
  let w : ℕ → Y := fun n ↦ Nat.rec (pick 0 (ε / 2))
    (fun k prev ↦ pick (k + 1) (min (dist prev z / 2) (ε / ((k : ℝ) + 3)))) n
  let d : ℕ → ℝ := fun n ↦ dist (w n) z
  have hws : ∀ k, w (k + 1) = pick (k + 1) (min (d k / 2) (ε / ((k : ℝ) + 3))) := fun k ↦ rfl
  have h0 : w 0 ∈ D 0 ∧ 0 < d 0 ∧ d 0 < ε / 2 := by
    obtain ⟨h1, h2, h3⟩ := hpick 0 (ε / 2) (by positivity)
    exact ⟨h1, dist_pos.mpr h2, h3⟩
  have hstep : ∀ k, 0 < d k → w (k + 1) ∈ D (k + 1) ∧ 0 < d (k + 1) ∧ d (k + 1) < d k / 2 ∧
      d (k + 1) < ε / ((k : ℝ) + 3) := by
    intro k hk
    have hδ : 0 < min (d k / 2) (ε / ((k : ℝ) + 3)) := lt_min (by linarith) (by positivity)
    obtain ⟨h1, h2, h3⟩ := hpick (k + 1) _ hδ
    rw [← hws k] at h1 h2 h3
    exact ⟨h1, dist_pos.mpr h2, lt_of_lt_of_le h3 (min_le_left _ _),
      lt_of_lt_of_le h3 (min_le_right _ _)⟩
  have hpos : ∀ n, 0 < d n := by
    intro n
    induction n with
    | zero => exact h0.2.1
    | succ k ih => exact (hstep k ih).2.1
  have hD : ∀ n, w n ∈ D n := by
    intro n
    cases n with
    | zero => exact h0.1
    | succ k => exact (hstep k (hpos k)).1
  have hhalf : ∀ k, d (k + 1) < d k / 2 := fun k ↦ (hstep k (hpos k)).2.2.1
  have hbound : ∀ n, d n < ε / ((n : ℝ) + 2) := by
    intro n
    cases n with
    | zero => simpa using h0.2.2
    | succ k =>
      have h := (hstep k (hpos k)).2.2.2
      have he : ((k + 1 : ℕ) : ℝ) + 2 = (k : ℝ) + 3 := by push_cast; ring
      rwa [he]
  have hanti : Antitone d := antitone_nat_of_succ_le fun k ↦ by linarith [hhalf k, hpos k]
  have hsmall : ∀ n, d n < ε / 2 := fun n ↦ lt_of_le_of_lt (hanti (Nat.zero_le n)) h0.2.2
  let W : ℕ → Set Y := fun n ↦ Metric.ball (w n) (d n / 4)
  have hWdist : ∀ n y, y ∈ W n → 3 * d n / 4 < dist y z ∧ dist y z < 5 * d n / 4 := by
    intro n y hy
    have h1 : dist y (w n) < d n / 4 := hy
    have h2 : dist y z ≤ dist y (w n) + d n := dist_triangle y (w n) z
    have h3 : d n ≤ dist (w n) y + dist y z := dist_triangle (w n) y z
    rw [dist_comm (w n) y] at h3
    constructor <;> linarith
  have hsep : ∀ i j, i < j → ∀ y, y ∈ W i → y ∉ W j := by
    intro i j hij y hi hj
    have h1 := (hWdist i y hi).1
    have h2 := (hWdist j y hj).2
    have h3 : d j ≤ d (i + 1) := hanti (Nat.succ_le_of_lt hij)
    linarith [hhalf i, hpos i]
  refine ⟨W, fun n ↦ Metric.isOpen_ball, fun n y hy ↦ hball ?_,
    fun n ↦ ⟨w n, hD n, Metric.mem_ball_self (by linarith [hpos n])⟩, ?_, ?_, ?_⟩
  · rw [Metric.mem_ball]
    linarith [(hWdist n y hy).2, hsmall n]
  · intro i j y hi hj
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hj (hsep i j h y hi)
    · exact h
    · exact absurd hi (hsep j i h y hj)
  · intro O hO
    obtain ⟨δ, hδ, hOball⟩ := Metric.mem_nhds_iff.mp hO
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * ε / δ)
    refine ⟨N, fun n hn y hy ↦ hOball ?_⟩
    have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : 2 * ε / δ < (n : ℝ) + 2 := by linarith
    rw [div_lt_iff₀ hδ] at h1
    have h2 := hbound n
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : d n * ((n : ℝ) + 2) < δ / 2 * ((n : ℝ) + 2) := by linarith
    have h4 : d n < δ / 2 := lt_of_mul_lt_mul_right h3 (by positivity)
    rw [Metric.mem_ball]
    linarith [(hWdist n y hy).2]
  · intro N
    refine ⟨Metric.ball z (3 * d N / 4), Metric.ball_mem_nhds z (by linarith [hpos N]), ?_⟩
    intro n y hy hyO
    rw [Metric.mem_ball] at hyO
    by_contra hcon
    have h1 : d N ≤ d n := hanti (by omega)
    linarith [(hWdist n y hy).1]

end shells

section cone

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)]

/-- A map from a cone into a `T₁` space is an embedding if it is an embedding on the sum of the
blocks, far blocks are sent into small neighbourhoods of the image of the top, and only far blocks
meet small neighbourhoods of the image of the top. -/
theorem SCone.isEmbedding_of_tendsto {T : Type*} [TopologicalSpace T] [T1Space T]
    (Ψ : SCone X → T) (hG : IsEmbedding fun p : Σ n, X n ↦ Ψ (SCone.mk p))
    (hC : ∀ O ∈ 𝓝 (Ψ SCone.top), ∃ N, ∀ p : Σ n, X n, N ≤ p.1 → Ψ (SCone.mk p) ∈ O)
    (hI : ∀ N, ∃ O ∈ 𝓝 (Ψ SCone.top), ∀ p : Σ n, X n, Ψ (SCone.mk p) ∈ O → N ≤ p.1) :
    IsEmbedding Ψ := by
  have hne : ∀ p : Σ n, X n, Ψ (SCone.mk p) ≠ Ψ SCone.top := by
    intro p h
    obtain ⟨O, hO, hp⟩ := hI (p.1 + 1)
    have h1 := hp p (h ▸ mem_of_mem_nhds hO)
    omega
  refine ⟨isInducing_iff_nhds.mpr ?_, ?_⟩
  · intro c
    induction c using SCone.rec with
    | htop =>
      ext U
      rw [SCone.mem_nhds_top, mem_comap]
      constructor
      · rintro ⟨N, hN⟩
        obtain ⟨O, hO, hp⟩ := hI N
        refine ⟨O, hO, ?_⟩
        intro c hc
        induction c using SCone.rec with
        | htop => exact hN (SCone.top_mem_tail N)
        | hmk p => exact hN (SCone.mk_mem_tail.mpr (hp p hc))
      · rintro ⟨V, hV, hVU⟩
        obtain ⟨N, hN⟩ := hC V hV
        refine ⟨N, ?_⟩
        rintro c (rfl | ⟨p, hp, rfl⟩)
        · exact hVU (show Ψ SCone.top ∈ V from mem_of_mem_nhds hV)
        · exact hVU (show Ψ (SCone.mk p) ∈ V from hN p hp)
    | hmk p =>
      rw [SCone.nhds_mk]
      ext U
      rw [mem_map, hG.isInducing.nhds_eq_comap, mem_comap, mem_comap]
      constructor
      · rintro ⟨V, hV, hVU⟩
        refine ⟨V ∩ {Ψ SCone.top}ᶜ,
          inter_mem hV (isOpen_compl_singleton.mem_nhds (hne p)), ?_⟩
        intro c hc
        induction c using SCone.rec with
        | htop => exact absurd rfl hc.2
        | hmk q => exact hVU hc.1
      · rintro ⟨V, hV, hVU⟩
        exact ⟨V, hV, fun q hq ↦ hVU hq⟩
  · intro c c' h
    induction c using SCone.rec with
    | htop =>
      induction c' using SCone.rec with
      | htop => rfl
      | hmk p' => exact absurd h.symm (hne p')
    | hmk p =>
      induction c' using SCone.rec with
      | htop => exact absurd h (hne p)
      | hmk p' => rw [hG.injective h]

end cone

/-- A cone embeds in every neighbourhood of a point `z` of a metric space, provided that for each
`n` the point `z` is an accumulation point of a set of points all of whose neighbourhoods contain
a copy of the `n`-th block. -/
theorem SCone.emb_of_accPt {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {Y : Type}
    [MetricSpace Y] (z : Y) (D : ℕ → Set Y) (hz : ∀ n, AccPt z (𝓟 (D n)))
    (hX : ∀ n, ∀ w ∈ D n, ∀ W ∈ 𝓝 w, X n ≼ W) {U : Set Y} (hU : U ∈ 𝓝 z) : SCone X ≼ U := by
  obtain ⟨W, hWo, hWU, hWD, hdisj, hC, hI⟩ := exists_shells z D hz hU
  have hblocks : ∀ n, X n ≼ W n := fun n ↦ by
    obtain ⟨w, hw, hwW⟩ := hWD n
    exact hX n w hw (W n) ((hWo n).mem_nhds hwW)
  let Ψ : SCone (fun n ↦ ↥(W n)) → Y := fun q ↦ Option.elim q z fun p ↦ p.2.1
  have hΨ : IsEmbedding Ψ :=
    SCone.isEmbedding_of_tendsto Ψ (isOpenEmbedding_sigma_val W hWo hdisj).isEmbedding
      (fun O hO ↦ by
        obtain ⟨N, hN⟩ := hC O hO
        exact ⟨N, fun p hp ↦ hN p.1 hp p.2.2⟩)
      (fun N ↦ by
        obtain ⟨O, hO, h⟩ := hI N
        exact ⟨O, hO, fun p hp ↦ h p.1 _ p.2.2 hp⟩)
  have hmem : ∀ q, Ψ q ∈ U := by
    intro q
    induction q using SCone.rec with
    | htop => exact mem_of_mem_nhds hU
    | hmk p => exact hWU p.1 p.2.2
  exact (SCone.emb_of_blocks hblocks).trans (emb_set_of_forall_mem hΨ U hmem)

section absorb

/-- A point outside the derivative `Pᵈ[α]` has a rank `b` with `b + 1 ≤ α` and a clopen
neighbourhood which meets `Pᵈ[b]` only in the point. -/
theorem exists_clopen_of_notMem {P : Type} [TopologicalSpace P] (hzd : ZD P) {α : Ordinal.{0}}
    {p : P} (hp : p ∉ (univ : Set P)ᵈ[α]) :
    ∃ b, b + 1 ≤ α ∧ ∃ Q : Set P, IsClopen Q ∧ p ∈ Q ∧ Q ∩ (univ : Set P)ᵈ[b] ⊆ {p} := by
  obtain ⟨b, hb, h1, h2⟩ := exists_mem_notMem_add_one (mem_univ p) hp
  obtain ⟨U, hU, hUp⟩ := exists_nhds_inter_subset_singleton h1 h2
  obtain ⟨Q, hQ, hpQ, hQU⟩ := hzd p U hU
  exact ⟨b, Order.add_one_le_of_lt hb, Q, hQ, hpQ, fun y hy ↦ hUp ⟨hQU hy.1, hy.2⟩⟩

/-- A space with a continuous injective map into `P` whose image misses `Pᵈ[b]` has empty `b`-th
derivative. -/
theorem iteratedDerivedSet_univ_eq_empty_of_map {S P : Type} [TopologicalSpace S]
    [TopologicalSpace P] {f : S → P} (hf : Continuous f) (hinj : Function.Injective f)
    {b : Ordinal.{0}} (h : ∀ s, f s ∉ (univ : Set P)ᵈ[b]) : (univ : Set S)ᵈ[b] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro s hs
  exact h s (iteratedDerivedSet_mono (subset_univ (f '' univ)) b
    (image_iteratedDerivedSet_subset hf hinj univ b ⟨s, hs, rfl⟩))

/-- If the clopen set `Q` meets `Pᵈ[b]` in at most one point, then the `(b + 1)`-th derivative of
the space `Q` is empty. -/
theorem iteratedDerivedSet_add_one_eq_empty_of_inter {P : Type} [TopologicalSpace P]
    {Q : Set P} {b : Ordinal.{0}} {p : P} (hQ : Q ∩ (univ : Set P)ᵈ[b] ⊆ {p}) :
    (univ : Set ↥Q)ᵈ[b + 1] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_iteratedDerivedSet_add_one.mp hx
  have hval : ∀ y ∈ (univ : Set ↥Q)ᵈ[b], (y : P) = p := fun y hy ↦
    hQ ⟨y.2, iteratedDerivedSet_mono (subset_univ (Subtype.val '' univ)) b
      (image_iteratedDerivedSet_subset continuous_subtype_val Subtype.val_injective univ b
        ⟨y, hy, rfl⟩)⟩
  obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.mp hx2 univ univ_mem
  exact hne (Subtype.ext ((hval y hy).trans (hval x hx1).symm))

/-- **Absorption lemma.** Let `P` be a second-countable `T₁` space with a basis of clopen sets
whose `α`-th Cantor-Bendixson derivative is empty. Then `P` embeds in every neighbourhood of every
point of the `(2 * α)`-th derivative of every metric space. -/
theorem absorb (α : Ordinal.{0}) : ∀ {P : Type} [TopologicalSpace P] [T1Space P]
    [SecondCountableTopology P], ZD P → (univ : Set P)ᵈ[α] = ∅ → ∀ {Y : Type} [MetricSpace Y]
    (y : Y), y ∈ (univ : Set Y)ᵈ[2 * α] → ∀ U ∈ 𝓝 y, P ≼ U := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro P _ _ _ hzd hP Y _ y hy U hU
    rcases isEmpty_or_nonempty P with hE | hN
    · exact ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩
    have hloc : ∀ p : P, ∃ b, b + 1 ≤ α ∧ ∃ Q : Set P, IsClopen Q ∧ p ∈ Q ∧
        Q ∩ (univ : Set P)ᵈ[b] ⊆ {p} := fun p ↦ exists_clopen_of_notMem hzd (by simp [hP])
    choose β hβ Q hQcl hpQ hQ using hloc
    have hpiece : ∀ p, ∀ z ∈ (univ : Set Y)ᵈ[2 * β p + 1], ∀ V ∈ 𝓝 z, ↥(Q p) ≼ V := by
      intro p z hz V hV
      have hzdQ : ZD ↥(Q p) := ZD.of_emb (emb_subtype (Q p)) hzd
      obtain ⟨B, hcB, hemb⟩ := emb_scone_of_point hzdQ ⟨p, hpQ p⟩
      refine hemb.trans (SCone.emb_of_accPt z (fun _ ↦ (univ : Set Y)ᵈ[2 * β p])
        (fun _ ↦ (mem_iteratedDerivedSet_add_one.mp hz).2) (fun j w hw W hW ↦ ?_) hV)
      have hlt : β p < α := lt_of_lt_of_le (lt_add_one _) (hβ p)
      refine ih (β p) hlt (ZD.of_emb ((emb_subtype (B j)).trans (emb_subtype (Q p))) hzd) ?_
        w hw W hW
      refine iteratedDerivedSet_univ_eq_empty_of_map (f := fun s : ↥(B j) ↦ (s.1.1 : P))
        (continuous_subtype_val.comp continuous_subtype_val)
        (Subtype.val_injective.comp Subtype.val_injective) fun s hs ↦ ?_
      have h1 : (s.1.1 : P) = p := hQ p ⟨s.1.2, hs⟩
      exact hcB j ((Subtype.ext h1 : s.1 = ⟨p, hpQ p⟩) ▸ s.2)
    obtain ⟨f, hf⟩ := exists_emb_sigma_of_clopen_nhds Q hQcl hpQ
    refine hf.trans (emb_sigma_scone.trans (SCone.emb_of_accPt y
      (fun k ↦ (univ : Set Y)ᵈ[2 * β (f k) + 1]) (fun k ↦ ?_)
      (fun k w hw W hW ↦ hpiece (f k) w hw W hW) hU))
    have h2 : 2 * β (f k) + 1 + 1 ≤ 2 * α := by
      rw [add_assoc, one_add_one_eq_two]
      exact Ordinal.two_mul_add_two_le (hβ (f k))
    exact (mem_iteratedDerivedSet_add_one.mp (iteratedDerivedSet_antitone _ h2 hy)).2

end absorb

end Funktor.Open.P58
