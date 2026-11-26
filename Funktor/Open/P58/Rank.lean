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
import Funktor.Open.P58.Levels

/-!
# Part (b) of Scottish Book Problem 58 has no solution of finite Cantor-Bendixson rank

A set of reals whose `n`-th Cantor-Bendixson derivative is empty embeds in a term space
(`emb_term_of_derived`), so `no_chain_of_term` (`Levels.lean`) applies to it.

* `Rk n X`: the space `X` has rank at most `n` (`Rk 0 X`: `X` is empty; `Rk (n + 1) X`: every
  point `x` has a neighbourhood `U` such that `U \ {x}` has rank at most `n`).
* `Rk.countable`: a second-countable space of finite rank is countable.
* `emb_scone_of_point`: a first-countable `T₁` space with a basis of clopen sets is the cone over
  a sequence of its subspaces avoiding a given point.
* `emb_cone_of_point`: a first-countable `T₁` space with a basis of clopen sets embeds in the cone
  over `Z` if all its subspaces avoiding a given point embed in `Z`.
* `Rk.emb_term`: a second-countable `T₁` space of rank at most `n` with a basis of clopen sets
  embeds in the term space `rt n` (`rt 0` empty, `rt (n + 1) = ω · C(rt n)`).
* `rk_of_derived`: a set of reals with empty `n`-th derivative has rank at most `n`.
* `no_chain_finite_rank` and `b_finite_rank`, the statement
  `scottish_book_58.variants.b_finite_rank`.
-/

namespace Funktor.Open.P58

open Set Filter Topology ScottishBook58

section rank

/-- `X` has (Cantor-Bendixson) rank at most `n`. -/
def Rk : ℕ → ∀ (X : Type) [TopologicalSpace X], Prop
  | 0, X, _ => IsEmpty X
  | n + 1, X, _ => ∀ x : X, ∃ U ∈ 𝓝 x, Rk n ↥(U \ {x})

theorem rk_zero {X : Type} [TopologicalSpace X] : Rk 0 X ↔ IsEmpty X := Iff.rfl

theorem rk_succ {n : ℕ} {X : Type} [TopologicalSpace X] :
    Rk (n + 1) X ↔ ∀ x : X, ∃ U ∈ 𝓝 x, Rk n ↥(U \ {x}) := Iff.rfl

theorem Rk.of_emb (n : ℕ) : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y],
    X ≼ Y → Rk n Y → Rk n X := by
  induction n with
  | zero =>
    rintro X Y _ _ ⟨f, -⟩ h
    rw [rk_zero] at h ⊢
    exact ⟨fun x ↦ h.false (f x)⟩
  | succ n ih =>
    rintro X Y _ _ ⟨f, hf⟩ h
    rw [rk_succ] at h ⊢
    intro x
    obtain ⟨U, hU, hr⟩ := h (f x)
    exact ⟨f ⁻¹' U, hf.continuous.continuousAt hU,
      ih (emb_set_of_forall_mem (f := fun u : ↥(f ⁻¹' U \ {x}) ↦ f u.1)
        (hf.comp IsEmbedding.subtypeVal) (U \ {f x})
        fun u ↦ ⟨u.2.1, fun hu ↦ u.2.2 (hf.injective hu)⟩) hr⟩

/-- A second-countable space of finite rank is countable. -/
theorem Rk.countable (n : ℕ) : ∀ {X : Type} [TopologicalSpace X] [SecondCountableTopology X],
    Rk n X → Countable X := by
  induction n with
  | zero =>
    intro X _ _ h
    rw [rk_zero] at h
    infer_instance
  | succ n ih =>
    intro X _ _ h
    rw [rk_succ] at h
    choose U hU hr using h
    obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds hU
    have hUc : ∀ x, (U x).Countable := fun x ↦ by
      have h1 : (U x \ {x}).Countable := Set.countable_coe_iff.mp (ih (hr x))
      refine (h1.insert x).mono fun y hy ↦ ?_
      by_cases hyx : y = x
      · exact Or.inl hyx
      · exact Or.inr ⟨hy, hyx⟩
    have huniv : (univ : Set X).Countable := by
      rw [← hcov]
      exact hs.biUnion fun x _ ↦ hUc x
    exact Set.countable_univ_iff.mp huniv

/-- A countable set of reals has a basis of clopen sets. -/
theorem zd_of_countable {C : Set ℝ} (hC : C.Countable) : ZD ↥C := by
  have hd : Dense Cᶜ := hC.dense_compl ℝ
  intro x U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨a, haC, ha1, ha2⟩ := dense_iff_exists_between.mp hd (x.1 - ε) x.1 (by linarith)
  obtain ⟨b, hbC, hb1, hb2⟩ := dense_iff_exists_between.mp hd x.1 (x.1 + ε) (by linarith)
  refine ⟨{y : ↥C | a < y.1 ∧ y.1 < b}, ⟨?_, ?_⟩, ⟨ha2, hb1⟩, fun y hy ↦ hball ?_⟩
  · have h : {y : ↥C | a < y.1 ∧ y.1 < b} = Subtype.val ⁻¹' Icc a b := by
      ext y
      constructor
      · exact fun h ↦ ⟨h.1.le, h.2.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨lt_of_le_of_ne h1 fun h ↦ haC (h ▸ y.2), lt_of_le_of_ne h2 fun h ↦ hbC (h ▸ y.2)⟩
    rw [h]
    exact isClosed_Icc.preimage continuous_subtype_val
  · exact isOpen_Ioo.preimage continuous_subtype_val
  · rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]

/-- A first-countable `T₁` space with a basis of clopen sets is a cone with top `c`: it embeds in
(in fact is homeomorphic to) the cone over a sequence of its subspaces avoiding `c`. -/
theorem emb_scone_of_point {Y : Type} [TopologicalSpace Y] [T1Space Y] [FirstCountableTopology Y]
    (hzd : ZD Y) (c : Y) : ∃ B : ℕ → Set Y, (∀ j, c ∉ B j) ∧ (Y ≼ SCone fun j ↦ ↥(B j)) := by
  classical
  obtain ⟨W, hW⟩ := (𝓝 c).exists_antitone_basis
  have hN : ∀ j, ∃ N : Set Y, IsClopen N ∧ c ∈ N ∧ N ⊆ W j := fun j ↦ hzd c (W j) (hW.mem j)
  choose N hNcl hcN hNW using hN
  let M : ℕ → Set Y := fun j ↦ ⋂ i ∈ Finset.range j, N i
  have hMcl : ∀ j, IsClopen (M j) := fun j ↦ isClopen_biInter_finset fun i _ ↦ hNcl i
  have hcM : ∀ j, c ∈ M j := fun j ↦ mem_iInter₂.mpr fun i _ ↦ hcN i
  have hMmono : ∀ {i j}, i ≤ j → M j ⊆ M i := fun hij y hy ↦ mem_iInter₂.mpr fun k hk ↦
    mem_iInter₂.mp hy k (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hij))
  have hMW : ∀ j, M (j + 1) ⊆ W j := fun j y hy ↦
    hNW j (mem_iInter₂.mp hy j (Finset.mem_range.mpr (Nat.lt_succ_self j)))
  have hM0 : M 0 = univ := by simp [M]
  have hbasis : ∀ U ∈ 𝓝 c, ∃ j, M j ⊆ U := fun U hU ↦ by
    obtain ⟨j, -, hj⟩ := hW.toHasBasis.mem_iff.mp hU
    exact ⟨j + 1, (hMW j).trans hj⟩
  let B : ℕ → Set Y := fun j ↦ M j \ M (j + 1)
  have hBopen : ∀ j, IsOpen (B j) := fun j ↦ (hMcl j).isOpen.sdiff (hMcl (j + 1)).isClosed
  have hcB : ∀ j, c ∉ B j := fun j h ↦ h.2 (hcM (j + 1))
  have hexB : ∀ y, y ≠ c → ∃ j, y ∈ B j := by
    intro y hy
    have hex : ∃ j, y ∉ M j := by
      obtain ⟨j, hj⟩ := hbasis {y}ᶜ (isOpen_compl_singleton.mem_nhds (Ne.symm hy))
      exact ⟨j, fun h ↦ hj h rfl⟩
    have h0 : Nat.find hex ≠ 0 := fun h ↦ by
      have h1 := Nat.find_spec hex
      rw [h, hM0] at h1
      exact h1 (mem_univ y)
    obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h0
    have h1 := Nat.find_spec hex
    rw [hi] at h1
    exact ⟨i, not_not.mp (Nat.find_min hex (m := i) (by omega)), h1⟩
  have hBdisj : ∀ {i j} (y : Y), y ∈ B i → y ∈ B j → i = j := by
    intro i j y hi hj
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact hi.2 (hMmono (Nat.succ_le_of_lt h) hj.1)
    · exact hj.2 (hMmono (Nat.succ_le_of_lt h) hi.1)
  let Ψ : SCone (fun j ↦ ↥(B j)) → Y := fun q ↦ Option.elim q c fun p ↦ p.2.1
  have hΨtop : Ψ SCone.top = c := rfl
  have hΨmk : ∀ p : Σ j, ↥(B j), Ψ (SCone.mk p) = p.2.1 := fun _ ↦ rfl
  have hcontS : Continuous fun p : Σ j, ↥(B j) ↦ (p.2.1 : Y) :=
    continuous_sigma fun j ↦ continuous_subtype_val
  have hopenS : IsOpenMap fun p : Σ j, ↥(B j) ↦ (p.2.1 : Y) :=
    isOpenMap_sigma.mpr fun j ↦ (hBopen j).isOpenMap_subtype_val
  have hcont : Continuous Ψ := by
    refine continuous_def.mpr fun U hU ↦ SCone.isOpen_iff.mpr ⟨hU.preimage hcontS, fun htop ↦ ?_⟩
    obtain ⟨J, hJ⟩ := hbasis U (hU.mem_nhds htop)
    exact ⟨J, fun p hp ↦ hJ (hMmono hp p.2.2.1)⟩
  have hinj : Function.Injective Ψ := by
    intro q q' h
    induction q using SCone.rec with
    | htop =>
      induction q' using SCone.rec with
      | htop => rfl
      | hmk p' =>
        rw [hΨtop, hΨmk] at h
        exact absurd (h ▸ p'.2.2) (hcB p'.1)
    | hmk p =>
      induction q' using SCone.rec with
      | htop =>
        rw [hΨtop, hΨmk] at h
        exact absurd (h ▸ p.2.2) (hcB p.1)
      | hmk p' =>
        rw [hΨmk, hΨmk] at h
        obtain ⟨j, b⟩ := p
        obtain ⟨j', b'⟩ := p'
        have hjj : j = j' := hBdisj b.1 b.2 (show b.1 ∈ B j' from h ▸ b'.2)
        subst hjj
        have hb : b = b' := Subtype.ext h
        rw [hb]
  have hopen : IsOpenMap Ψ := by
    intro O hO
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨q, hq, rfl⟩
    induction q using SCone.rec with
    | htop =>
      obtain ⟨J, hJ⟩ := (SCone.isOpen_iff.mp hO).2 hq
      refine mem_of_superset ((hMcl J).isOpen.mem_nhds (hcM J)) fun y hy ↦ ?_
      by_cases hyc : y = c
      · exact ⟨SCone.top, hq, hyc.symm⟩
      · obtain ⟨j, hj⟩ := hexB y hyc
        have hJj : J ≤ j := by
          by_contra hcon
          exact hj.2 (hMmono (by omega) hy)
        exact ⟨SCone.mk ⟨j, ⟨y, hj⟩⟩, hJ _ hJj, rfl⟩
    | hmk p =>
      refine mem_of_superset ((hopenS _ (SCone.isOpen_iff.mp hO).1).mem_nhds ⟨p, hq, rfl⟩) ?_
      rintro _ ⟨p', hp', rfl⟩
      exact ⟨SCone.mk p', hp', rfl⟩
  have hsurj : Function.Surjective Ψ := by
    intro y
    by_cases hyc : y = c
    · exact ⟨SCone.top, hyc.symm⟩
    · obtain ⟨j, hj⟩ := hexB y hyc
      exact ⟨SCone.mk ⟨j, ⟨y, hj⟩⟩, rfl⟩
  have hΨ : IsEmbedding Ψ :=
    (IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen).isEmbedding
  exact ⟨B, hcB, emb_symm_of_surjective hΨ hsurj⟩

/-- A first-countable `T₁` space with a basis of clopen sets embeds in the cone over `Z` if all
its subspaces avoiding the point `c` embed in `Z`. -/
theorem emb_cone_of_point {Y : Type} [TopologicalSpace Y] [T1Space Y] [FirstCountableTopology Y]
    (hzd : ZD Y) (c : Y) {Z : Type} [TopologicalSpace Z] (hZ : ∀ S : Set Y, c ∉ S → ↥S ≼ Z) :
    Y ≼ Cone Z := by
  obtain ⟨B, hcB, h⟩ := emb_scone_of_point hzd c
  exact h.trans
    (SCone.emb_of_blocks (X := fun j ↦ ↥(B j)) (Y := fun _ ↦ Z) fun j ↦ hZ (B j) (hcB j))

/-- The term spaces `∅`, `ω · C(∅)`, `ω · C(ω · C(∅))`, …. -/
def rt : ℕ → Tm
  | 0 => .zero
  | n + 1 => .om (.cone (rt n))

/-- A second-countable `T₁` space of rank at most `n` with a basis of clopen sets embeds in the
term space `rt n`. -/
theorem Rk.emb_term (n : ℕ) : ∀ {X : Type} [TopologicalSpace X] [T1Space X]
    [SecondCountableTopology X], ZD X → Rk n X → X ≼ (rt n).space := by
  induction n with
  | zero =>
    intro X _ _ _ _ h
    rw [rk_zero] at h
    exact ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩
  | succ n ih =>
    intro X _ _ _ hzd h
    rw [rk_succ] at h
    choose U hU hr using h
    have hV : ∀ x, ∃ V : Set X, IsClopen V ∧ x ∈ V ∧ V ⊆ U x := fun x ↦ hzd x (U x) (hU x)
    choose V hVcl hxV hVU using hV
    have hpiece : ∀ x, ↥(V x) ≼ Cone (rt n).space := by
      intro x
      refine emb_cone_of_point (ZD.of_emb (emb_subtype (V x)) hzd) ⟨x, hxV x⟩ fun S hS ↦ ?_
      have hSU : ↥S ≼ ↥(U x \ {x}) :=
        emb_set_of_forall_mem (f := fun s : ↥S ↦ (s.1.1 : X))
          (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal) _ fun s ↦
          ⟨hVU x s.1.2, fun hs ↦ hS ((Subtype.ext hs : s.1 = ⟨x, hxV x⟩) ▸ s.2)⟩
      exact ih (ZD.of_emb ((emb_subtype S).trans (emb_subtype (V x))) hzd)
        (Rk.of_emb n hSU (hr x))
    rcases isEmpty_or_nonempty X with hX | hX
    · exact ⟨fun x ↦ isEmptyElim x, IsEmbedding.of_subsingleton _⟩
    obtain ⟨s, hs, hcov⟩ := TopologicalSpace.countable_cover_nhds
      fun x ↦ (hVcl x).isOpen.mem_nhds (hxV x)
    have hmem : ∀ x, ∃ y ∈ s, x ∈ V y := fun x ↦ by
      have hx : x ∈ ⋃ y ∈ s, V y := hcov ▸ mem_univ x
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp hx
      exact ⟨y, hy, hxy⟩
    have hsne : s.Nonempty := by
      obtain ⟨x⟩ := hX
      obtain ⟨y, hy, -⟩ := hmem x
      exact ⟨y, hy⟩
    obtain ⟨f, hf⟩ := hs.exists_eq_range hsne
    have hex : ∀ x, ∃ k, x ∈ V (f k) := by
      intro x
      obtain ⟨y, hy, hxy⟩ := hmem x
      rw [hf] at hy
      obtain ⟨k, rfl⟩ := hy
      exact ⟨k, hxy⟩
    classical
    let A : ℕ → Set X := fun k ↦ {x | Nat.find (hex x) = k}
    have hAV : ∀ k, A k ⊆ V (f k) := fun k x hx ↦ by
      have h1 := Nat.find_spec (hex x)
      rwa [show Nat.find (hex x) = k from hx] at h1
    have hAopen : ∀ k, IsOpen (A k) := by
      intro k
      have hA : A k = V (f k) ∩ ⋂ j ∈ Finset.range k, (V (f j))ᶜ := by
        ext x
        simp only [A, mem_ofPred_eq, Nat.find_eq_iff, mem_inter_iff, mem_iInter, Finset.mem_range,
          mem_compl_iff]
      rw [hA]
      exact (hVcl (f k)).isOpen.inter
        (isOpen_biInter_finset fun j _ ↦ (hVcl (f j)).isClosed.isOpen_compl)
    have hinj : Function.Injective fun p : Σ k, ↥(A k) ↦ (p.2.1 : X) := by
      rintro ⟨k, a⟩ ⟨k', a'⟩ h
      have h' : a.1 = a'.1 := h
      have hk : k = k' := by
        have h1 : Nat.find (hex a.1) = k := a.2
        have h2 : Nat.find (hex a'.1) = k' := a'.2
        rw [h'] at h1
        exact h1.symm.trans h2
      subst hk
      rw [Subtype.ext h']
    have hΦ : IsEmbedding fun p : Σ k, ↥(A k) ↦ (p.2.1 : X) :=
      (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_sigma fun k ↦ continuous_subtype_val) hinj
        (isOpenMap_sigma.mpr fun k ↦ (hAopen k).isOpenMap_subtype_val)).isEmbedding
    have hsurj : Function.Surjective fun p : Σ k, ↥(A k) ↦ (p.2.1 : X) :=
      fun x ↦ ⟨⟨Nat.find (hex x), ⟨x, rfl⟩⟩, rfl⟩
    exact show X ≼ Σ _ : ℕ, Cone (rt n).space from
      (emb_symm_of_surjective hΦ hsurj).trans
        (Emb.sigma' fun k ↦ (emb_inclusion (hAV k)).trans (hpiece (f k)))

end rank

section derived

theorem derived_subset (S : Set ℝ) : derived S ⊆ S := fun _ hx ↦ hx.1

theorem derived_mono {S T : Set ℝ} (h : S ⊆ T) : derived S ⊆ derived T := fun _ hx ↦
  ⟨h hx.1, closure_mono (sdiff_subset_sdiff_left h) hx.2⟩

theorem iterate_derived_subset (n : ℕ) (S : Set ℝ) : derived^[n] S ⊆ S := by
  induction n generalizing S with
  | zero => exact subset_rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    exact (ih (derived S)).trans (derived_subset S)

theorem iterate_derived_mono (n : ℕ) {S T : Set ℝ} (h : S ⊆ T) :
    derived^[n] S ⊆ derived^[n] T := by
  induction n generalizing S T with
  | zero => exact h
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    exact ih (derived_mono h)

/-- The iterated derivatives of `S` are relatively closed in `S`. -/
theorem inter_closure_iterate_derived (n : ℕ) (S : Set ℝ) :
    S ∩ closure (derived^[n] S) ⊆ derived^[n] S := by
  induction n with
  | zero =>
    rintro x ⟨hx, -⟩
    exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    rintro y ⟨hyS, hy⟩
    have hyE : y ∈ derived^[n] S :=
      ih ⟨hyS, closure_mono (derived_subset _) hy⟩
    refine ⟨hyE, ?_⟩
    by_contra hcon
    obtain ⟨z, hzO, hz⟩ := mem_closure_iff.mp hy _ isClosed_closure.isOpen_compl hcon
    have hzy : z = y := by
      by_contra hne
      exact hzO (subset_closure ⟨hz.1, hne⟩)
    exact hcon (hzy ▸ hz.2)

/-- A set of reals whose `n`-th derivative is empty has rank at most `n`. -/
theorem rk_of_derived (n : ℕ) : ∀ S : Set ℝ, derived^[n] S = ∅ → Rk n ↥S := by
  induction n with
  | zero =>
    intro S hS
    rw [rk_zero]
    exact Set.isEmpty_coe_sort.mpr hS
  | succ n ih =>
    intro S hS
    rw [Function.iterate_succ_apply'] at hS
    rw [rk_succ]
    intro x
    have hxO : x.1 ∉ closure (derived^[n] S \ {x.1}) := by
      intro hx
      have hxE : x.1 ∈ derived^[n] S :=
        inter_closure_iterate_derived n S ⟨x.2, closure_mono sdiff_subset hx⟩
      have : x.1 ∈ derived (derived^[n] S) := ⟨hxE, hx⟩
      rw [hS] at this
      exact this
    refine ⟨Subtype.val ⁻¹' (closure (derived^[n] S \ {x.1}))ᶜ,
      (isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds hxO, ?_⟩
    have hS' : derived^[n] ((S ∩ (closure (derived^[n] S \ {x.1}))ᶜ) \ {x.1}) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro z hz
      have hz1 : z ∈ derived^[n] S :=
        iterate_derived_mono n (sdiff_subset.trans inter_subset_left) hz
      have hz2 := iterate_derived_subset n _ hz
      exact hz2.1.2 (subset_closure ⟨hz1, hz2.2⟩)
    exact Rk.of_emb n (emb_set_of_forall_mem (f := fun u :
        ↥((Subtype.val ⁻¹' (closure (derived^[n] S \ {x.1}))ᶜ : Set ↥S) \ {x}) ↦ (u.1.1 : ℝ))
      (IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal)
      ((S ∩ (closure (derived^[n] S \ {x.1}))ᶜ) \ {x.1})
      fun u ↦ ⟨⟨u.1.2, u.2.1⟩, fun hu ↦ u.2.2 (Subtype.ext hu)⟩) (ih _ hS')

/-- A set of reals with empty `n`-th derivative embeds in a term space. -/
theorem emb_term_of_derived {C : Set ℝ} {n : ℕ} (hC : derived^[n] C = ∅) :
    ↥C ≼ (rt n).space := by
  have hr := rk_of_derived n C hC
  have hc : Countable ↥C := Rk.countable n hr
  exact Rk.emb_term n (zd_of_countable (Set.countable_coe_iff.mp hc)) hr

/-- **No infinite chain below a set of finite Cantor-Bendixson rank.** If `A p B p C` are sets of
reals and some iterated derivative of `C` is empty, then there is no sequence
`A = A₀ < A₁ < A₂ < ⋯` of sets of reals with `Aₙ < C` for all `n`. -/
theorem no_chain_finite_rank {A B C : Set ℝ} (hAB : Precedes A B) (hBC : Precedes B C) {n : ℕ}
    (hC : derived^[n] C = ∅) :
    ¬ ∃ As : ℕ → Set ℝ, As 0 = A ∧ (∀ k, Lower (As k) (As (k + 1))) ∧ ∀ k, Lower (As k) C :=
  no_chain_of_term hAB hBC (rt n) (emb_term_of_derived hC)

/-- **Finitely many classes between `A` and a set `C` of finite Cantor-Bendixson rank.** If
`A p B p C` are sets of reals and some iterated derivative of `C` is empty, then every sequence of
sets of reals `E` with `A ≼ E ≼ C` contains two mutually embeddable members; that is, the sets
between `A` and `C` fall into finitely many classes of mutual embeddability. -/
theorem finite_between_finite_rank {A B C : Set ℝ} (hAB : Precedes A B) (hBC : Precedes B C)
    {n : ℕ} (hC : derived^[n] C = ∅) (Es : ℕ → Set ℝ) (hE : ∀ k, (A ≼ Es k) ∧ (Es k ≼ C)) :
    ∃ i j, i < j ∧ (Es i ≼ Es j) ∧ (Es j ≼ Es i) :=
  exists_equiv_pair_of_term hAB hBC (rt n) (emb_term_of_derived hC) Es hE

/-- Part (b) of Problem 58 has no solution in which `C` has finite Cantor-Bendixson rank. -/
theorem b_finite_rank : type_of% @scottish_book_58.variants.b_finite_rank := by
  rintro ⟨A, B, C, As, hAB, hBC, h0, hstep, hC, n, hn⟩
  exact no_chain_finite_rank hAB hBC hn ⟨As, h0, fun k ↦ (hstep k).1, hC⟩

end derived

end Funktor.Open.P58
