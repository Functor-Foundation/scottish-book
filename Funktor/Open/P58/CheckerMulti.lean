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
import Funktor.Open.P58.General
import Funktor.Open.P58.Multi

/-!
# Examples from a certificate, for flags with several absorbing cones

The flag is `ω·F ⊔ ω·C(z₂)` where the term `F` is a sum of cones (`Tm.absOk`). The Boolean test
`Tm.mcheck F z₂ W Ys` is the analogue of `Tm.checkGen`; `Tm.example_of_mcheck` turns a passed test
into sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C` with `N = Ys.length`:

* `A`: countably many copies of `F` and of the cone over `z₂`;
* `B`: countably many copies of `F` and a point over the cone over `z₂`;
* `Aⱼ`: `A` together with a point over `W ⊕ Y₁ ⊕ ⋯ ⊕ Y_{j-1}`; `C` is the last of them.
-/

namespace Funktor.Open.P58

open ScottishBook58 Set Filter Topology

/-- A point over `Cone Z₂` together with the copies of `Cone Z₂` does not embed in the copies of
`F` together with that point. -/
theorem not_mflag_top_emb {F Z₂ : Type} [TopologicalSpace F] [TopologicalSpace Z₂]
    (hC1 : ¬ (Cone (Cone Z₂) ≼ Σ _ : ℕ, F)) (hC2 : ¬ (Cone (Cone Z₂) ≼ Cone Z₂))
    (h2 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Σ _ : ℕ, F)) (h3 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone Z₂)) :
    ¬ (MFlag F Z₂ ⊕ Cone (Cone Z₂) ≼ (Σ _ : ℕ, F) ⊕ Cone (Cone Z₂)) := by
  intro hh
  obtain ⟨φ, hφ⟩ := (Emb.sum (emb_inr : (Σ _ : ℕ, Cone Z₂) ≼ MFlag F Z₂)
    (Emb.refl (Cone (Cone Z₂)))).trans hh
  have htop : φ (.inr SCone.top) = .inr SCone.top :=
    Cone.top_of_emb_sum_scone (f := fun c ↦ φ (.inr c))
      (hφ.comp IsOpenEmbedding.inr.isEmbedding) hC1 (fun _ ↦ hC2)
  obtain ⟨K, hK⟩ := emb_away_of_top hφ htop
  rcases Cone.omega_emb_sum hK with h | h
  · exact h2 h
  · exact h3 (Cone.omega_emb_finite_sigma h).choose_spec

namespace Tm

/-- The blocks of the cones of an absorbing term. -/
def bases : Tm → List Tm
  | cone a => [a]
  | sum a b => bases a ++ bases b
  | _ => []

/-- The term is a sum of cones (the empty term is allowed as a summand). -/
def absOk : Tm → Bool
  | zero => true
  | cone _ => true
  | sum a b => absOk a && absOk b
  | _ => false

/-- No countable family of copies of a cone of `F` embeds in `T`. -/
def Small (F : Tm) (T : Type) [TopologicalSpace T] : Prop :=
  ∀ a ∈ bases F, ¬ ((Σ _ : ℕ, Cone a.space) ≼ T)

theorem small_closed (F : Tm) : Closed (Small F) where
  mono h hN a ha hh := hN a ha (hh.trans h)
  sigma hN a ha hh := by
    obtain ⟨i, hi⟩ := Cone.omega_emb_finite_sigma hh
    exact hN i a ha hi
  sum h h' a ha hh := (Cone.omega_emb_sum hh).elim (h a ha) (h' a ha)

theorem leftAbs_of_absOk : ∀ F : Tm, absOk F = true →
    ∀ N : ∀ (T : Type) [TopologicalSpace T], Prop, Closed N →
      (∀ a ∈ bases F, ∀ (T : Type) [TopologicalSpace T], N T →
        ¬ ((Σ _ : ℕ, Cone a.space) ≼ T)) → LeftAbs F.space N
  | cone a, _, _, _, h =>
    LeftAbs.cone (Z := a.space) fun T _ hT ↦ h a (List.mem_singleton.mpr rfl) T hT
  | sum a b, hab, N, hN, h => by
    simp only [absOk, Bool.and_eq_true] at hab
    exact LeftAbs.sum
      (leftAbs_of_absOk a hab.1 N hN fun c hc ↦ h c (List.mem_append_left _ hc))
      (leftAbs_of_absOk b hab.2 N hN fun c hc ↦ h c (List.mem_append_right _ hc)) hN
  | zero, _, _, _, _ => fun S _ _ _ _ _ ↦ by
    have : Subsingleton (Σ _ : ℕ, zero.space) := ⟨fun p _ ↦ (p.2 : PEmpty.{1}).elim⟩
    exact ⟨fun p ↦ (p.2 : PEmpty.{1}).elim, IsEmbedding.of_subsingleton _⟩
  | pt, h, _, _, _ => by simp [absOk] at h
  | om _, h, _, _, _ => by simp [absOk] at h

theorem leftAbs_small {F : Tm} (hF : absOk F = true) : LeftAbs F.space (Small F) :=
  leftAbs_of_absOk F hF _ (small_closed F) fun a ha _ _ hT ↦ hT a ha

/-- The term of the flag `ω·F ⊔ ω·C(z₂)`. -/
def mflag (F z₂ : Tm) : Tm := sum (om F) (om (cone z₂))

/-- The computable form of `Small F s.space`. -/
def smallB (F s : Tm) : Bool := (bases F).all fun a ↦ !fo (cone a) s

theorem small_of_smallB {F s : Tm} (h : smallB F s = true) : Small F s.space := by
  intro a ha hh
  have h' := List.all_eq_true.mp h a ha
  simp only [Bool.not_eq_true'] at h'
  exact not_emb_of_fo_false h' hh

/-- The conditions for a covering step. -/
def mstepOk (F z₂ W Y : Tm) : Bool :=
  allPrime W && (atomic Y && (fe (dT Y) W && (fo (sum W Y) (mflag F z₂) &&
    (!fe (cone W) (mflag F z₂) && (!fe (cone W) (sum W Y) && (smallB F (sum W Y) &&
      (!fo (cone z₂) (sum W Y) && !fe (cone (sum W Y)) (sum (mflag F z₂) (cone W)))))))))

/-- The conditions for the short chain. -/
def mshortOk (F z₂ : Tm) : Bool :=
  smallB F (cone (cone z₂)) && (!fo (cone z₂) (om F) && (!fo (cone z₂) (cone z₂) &&
    (!fo (cone z₂) (cone (dT (cone z₂))) && (smallB F (om (cone z₂)) &&
      (!fe (cone (cone z₂)) (mflag F z₂) && (fo (dT (cone z₂)) (om F) &&
        !fe (cone (cone z₂)) (cone z₂)))))))

/-- The conditions for the first covering step: a point over `W` all of whose proper parts are
absorbed by the flag. -/
def mfirstGenOk (F z₂ W : Tm) : Bool :=
  (D W).all (fun W' ↦ fe (cone W') (mflag F z₂)) && (fo W (mflag F z₂) &&
    (!fe (cone W) (mflag F z₂) && (smallB F (cone W) && !fo (cone z₂) (cone W))))

theorem mcov_step {F z₂ W Y : Tm} (hF : absOk F = true) (h : mstepOk F z₂ W Y = true) :
    Cov (MFlag F.space z₂.space ⊕ Cone W.space)
      (MFlag F.space z₂.space ⊕ Cone (W.space ⊕ Y.space)) := by
  simp only [mstepOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine Cov.of_subsets (Emb.sum (Emb.refl _) (SCone.emb_of_blocks fun _ ↦ emb_inl))
    (fun hh ↦ not_emb_of_fe_false h9 (emb_inr.trans hh))
    (mcover_cone_step (leftAbs_small hF) (small_closed F)
      (g := fun p : {p // p ∈ atoms W} ↦ p.1.space)
      (fun p ↦ isPrime_of_primeAtom p.1 (List.all_eq_true.mp h1 p.1 p.2)) (fun p ↦ atom_emb p.2)
      (finEmb_atoms W) (fun T ↦ ?_) ?_ (not_emb_of_fe_false h5) (not_emb_of_fe_false h6)
      (small_of_smallB h7) (not_emb_of_fo_false h8))
  · obtain ⟨e⟩ := nonempty_homeomorph_sum_traces T
    rcases atomic_dich h2 (Sum.inr ⁻¹' T) with h | h
    · exact .inl (h.trans (trace_inr_emb T))
    · exact .inr (FinEmb.emb_trans (Emb.of_homeomorph e)
        (FinEmb.sum (FinEmb.of_emb (emb_subtype _)) (h.trans ((fe_iff _ _).mp h3))))
  · obtain ⟨k, hk⟩ := (fo_iff _ _).mp h4
    exact hk.trans (MFlag.fin_absorb k)

theorem mcov_short {F z₂ : Tm} (hF : absOk F = true) (h : mshortOk F z₂ = true) :
    Cov (MFlag F.space z₂.space) ((Σ _ : ℕ, F.space) ⊕ Cone (Cone z₂.space)) ∧
      Cov ((Σ _ : ℕ, F.space) ⊕ Cone (Cone z₂.space))
        (MFlag F.space z₂.space ⊕ Cone (Cone z₂.space)) := by
  simp only [mshortOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hdP : ∀ T : Set (Cone z₂.space), (Cone z₂.space ≼ T) ∨
      ∃ k, T ≼ Σ _ : Fin k, (dT (cone z₂)).space := fun T ↦ atomic_dich (a := cone z₂) rfl T
  have n1 : Small F (Cone (Cone z₂.space)) := small_of_smallB h1
  have n2 : ¬ ((Σ _ : ℕ, Cone z₂.space) ≼ Σ _ : ℕ, F.space) := not_emb_of_fo_false h2
  have n3 := not_emb_of_fo_false h3
  have n4 := not_emb_of_fo_false h4
  have n5 : Small F (Σ _ : ℕ, Cone z₂.space) := small_of_smallB h5
  have n6 := not_emb_of_fe_false h6
  have n8 := not_emb_of_fe_false h8
  have h7' : (Σ _ : ℕ, (dT (cone z₂)).space) ≼ Σ _ : ℕ, F.space := by
    obtain ⟨k, hk⟩ := (fo_iff _ _).mp h7
    exact hk.trans ((fin_sigma_emb_nat_sigma k).trans sigma_nat_sigma_nat)
  constructor
  · exact Cov.of_subsets
      (Emb.sum (Emb.refl _) (emb_sigma_scone (X := fun _ ↦ Cone z₂.space)))
      (fun hh ↦ n6 (emb_inr.trans hh))
      (mcover_flag_closed (leftAbs_small hF) (small_closed F) hdP n1 n2 n3 n4)
  · exact Cov.of_subsets (Emb.sum emb_inl (Emb.refl _))
      (not_mflag_top_emb (fun hh ↦ n6 (hh.trans emb_inl)) n8 n2 n3)
      (mcover_closed_top (leftAbs_small hF) (small_closed F) hdP n1 n5 n6 h7')

theorem mcov_first_gen {F z₂ W : Tm} (hF : absOk F = true) (h : mfirstGenOk F z₂ W = true) :
    Cov (MFlag F.space z₂.space) (MFlag F.space z₂.space ⊕ Cone W.space) := by
  simp only [mfirstGenOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hW : (Σ _ : ℕ, W.space) ≼ MFlag F.space z₂.space := by
    obtain ⟨k, hk⟩ := (fo_iff _ _).mp h2
    exact hk.trans (MFlag.fin_absorb k)
  refine Cov.of_subsets emb_inl (fun hh ↦ not_emb_of_fe_false h3 (emb_inr.trans hh)) fun S hS ↦ ?_
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set (Cone W.space)) ≼ MFlag F.space z₂.space) →
      S ≼ MFlag F.space z₂.space := fun h ↦
    (Emb.of_homeomorph e).trans (MFlag.absorb (emb_subtype _) h)
  by_cases htop : SCone.top ∈ (Sum.inr ⁻¹' S : Set (Cone W.space))
  · obtain ⟨e'⟩ := SCone.nonempty_homeomorph_of_top_mem _ htop
    rcases dich W (fun k ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone W.space)) k) with
      hl | ⟨W', hW', hev⟩
    · right
      obtain ⟨K, hK⟩ := finEmb_atoms W
      have hC : Cone W.space ≼ (Sum.inr ⁻¹' S : Set (Cone W.space)) :=
        (SCone.emb_cone_of_blocks (X := fun _ ↦ W.space) (fun _ ↦ K) fun _ ↦ hK).trans
          ((SCone.cone_sigma_emb_of_frequently
            (Z := fun p : {p // p ∈ atoms W} ↦ p.1.space) fun p ↦ hl p.1 p.2).trans
            (Emb.of_homeomorph e'.symm))
      have hsm : Small F (Cone W.space) := small_of_smallB h4
      have hA : MFlag F.space z₂.space ≼ (Sum.inl ⁻¹' S : Set (MFlag F.space z₂.space)) :=
        MFlag.emb_left (leftAbs_small hF) (small_closed F) (hS.trans (Emb.of_homeomorph e))
          ((small_closed F).mono (emb_subtype _) hsm)
          (fun hh ↦ not_emb_of_fo_false h5 (hh.trans (emb_subtype _)))
      exact (Emb.sum hA hC).trans (Emb.of_homeomorph e.symm)
    · left
      obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun k ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone W.space)) k) (V := W.space)
        (W := W'.space) (fun _ ↦ emb_subtype _) hev
      have hc : Cone W'.space ≼ MFlag F.space z₂.space :=
        Cone.finEmb_iff.mp ((fe_iff _ _).mp (List.all_eq_true.mp h1 W' hW'))
      exact hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (MFlag.absorb ((fin_sigma_emb_nat_sigma J).trans hW) hc))
  · exact .inl (hsmall ((SCone.emb_sigma_of_top_notMem _ htop).trans hW))

/-- The conditions for the long chain starting from a point over `W`. -/
def mchainOk (F z₂ : Tm) : Tm → List Tm → Bool
  | W, [] => fe W (cone z₂) && fe (cone z₂) W
  | W, Y :: Ys => mstepOk F z₂ W Y && mchainOk F z₂ (sum W Y) Ys

/-- The complete test for a flag with the absorbing part `F`. -/
def mcheck (F z₂ W : Tm) (Ys : List Tm) : Bool :=
  absOk F && (mfirstGenOk F z₂ W && (mchainOk F z₂ W Ys && mshortOk F z₂))

/-- The term of the flag with a point over `W`. -/
def mwithPoint (F z₂ W : Tm) : Tm := sum (mflag F z₂) (cone W)

theorem mchain_cov {F z₂ : Tm} (hF : absOk F = true) :
    ∀ (Ys : List Tm) (W : Tm), mchainOk F z₂ W Ys = true →
    (∀ j, j < Ys.length → Cov (mwithPoint F z₂ (wAt W Ys j)).space
      (mwithPoint F z₂ (wAt W Ys (j + 1))).space) ∧
    fe (wAt W Ys Ys.length) (cone z₂) = true ∧ fe (cone z₂) (wAt W Ys Ys.length) = true
  | [], W, h => by
    simp only [mchainOk, Bool.and_eq_true] at h
    exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h.1, h.2⟩
  | Y :: Ys, W, h => by
    simp only [mchainOk, Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    obtain ⟨ih1, ih2, ih3⟩ := mchain_cov hF Ys (sum W Y) hrest
    refine ⟨fun j hj ↦ ?_, ih2, ih3⟩
    cases j with
    | zero =>
      cases Ys with
      | nil => exact mcov_step hF hstep
      | cons Y' Ys' => exact mcov_step hF hstep
    | succ j => exact ih1 j (Nat.lt_of_succ_lt_succ hj)

/-- **Examples from a certificate, with several absorbing cones.** Terms passing the test give
sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C` with `N` the length of the list. -/
theorem example_of_mcheck (F z₂ W : Tm) (Ys : List Tm) (h : mcheck F z₂ W Ys = true) :
    ∃ (A B C : Set ℝ) (As : Fin (Ys.length + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧
      ∀ i : Fin (Ys.length + 1), Precedes (As i.castSucc) (As i.succ) := by
  simp only [mcheck, Bool.and_eq_true] at h
  obtain ⟨hF, hfirst, hchain, hshort⟩ := h
  obtain ⟨hcov, htop1, htop2⟩ := mchain_cov hF Ys W hchain
  obtain ⟨hAB, hBC⟩ := mcov_short hF hshort
  let seq : ℕ → Tm := fun i ↦ match i with
    | 0 => mflag F z₂
    | j + 1 => mwithPoint F z₂ (wAt W Ys j)
  have hseq : ∀ i, i < Ys.length + 1 → Cov (seq i).space (seq (i + 1)).space := by
    intro i hi
    cases i with
    | zero =>
      have h0 : wAt W Ys 0 = W := by cases Ys <;> rfl
      change Cov (mflag F z₂).space (mwithPoint F z₂ (wAt W Ys 0)).space
      rw [h0]
      exact mcov_first_gen hF hfirst
    | succ j => exact hcov j (Nat.lt_of_succ_lt_succ hi)
  have hBC' : Cov (sum (om F) (cone (cone z₂))).space (seq (Ys.length + 1)).space := by
    obtain ⟨k₁, hk₁⟩ := (fe_iff _ _).mp htop1
    obtain ⟨k₂, hk₂⟩ := (fe_iff _ _).mp htop2
    exact hBC.congr_right
      (Emb.sum (Emb.refl _) (SCone.emb_cone_of_blocks
        (X := fun _ ↦ Cone z₂.space) (fun _ ↦ k₂) fun _ ↦ hk₂))
      (Emb.sum (Emb.refl _) (SCone.emb_cone_of_blocks
        (X := fun _ ↦ (wAt W Ys Ys.length).space) (fun _ ↦ k₁) fun _ ↦ hk₁))
  refine ⟨(mflag F z₂).set, (sum (om F) (cone (cone z₂))).set,
    (seq (Ys.length + 1)).set, fun i ↦ (seq i).set, precedes_of_cov hAB, precedes_of_cov hBC',
    rfl, rfl, fun i ↦ ?_⟩
  exact precedes_of_cov (hseq i i.2)

end Tm

end Funktor.Open.P58
