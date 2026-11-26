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
import Funktor.Open.P58.Terms

/-!
# Proper parts of the space of a term

For a term `a`, `Tm.atoms a` is the list of its summands (points, cones, countable sums) and
`Tm.D a` is a list of terms describing the proper parts of the space of `a`:

`Tm.dich`: for every sequence of subspaces `B n` of the space of `a`, either every atom of `a`
embeds in infinitely many of the `B n`, or for some `a' ∈ D a` almost all `B n` embed in finitely
many copies of the space of `a'`.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

section tools

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem trace_inl_emb (S : Set (X ⊕ Y)) : (Sum.inl ⁻¹' S : Set X) ≼ S := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  exact emb_inl.trans (Emb.of_homeomorph e.symm)

theorem trace_inr_emb (S : Set (X ⊕ Y)) : (Sum.inr ⁻¹' S : Set Y) ≼ S := by
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  exact emb_inr.trans (Emb.of_homeomorph e.symm)

/-- Finitely many properties, each holding infinitely often, can be realised along an injective
choice of indices. -/
theorem exists_interleave {κ : Type} [Finite κ] {P : κ → ℕ → Prop}
    (h : ∀ i, ∃ᶠ n in atTop, P i n) :
    ∃ φ : ℕ → κ → ℕ, (∀ k i k' i', φ k i = φ k' i' → k = k' ∧ i = i') ∧ ∀ k i, P i (φ k i) := by
  obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin κ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have : IsEmpty κ := e.isEmpty
    exact ⟨fun _ i ↦ isEmptyElim i, fun _ i ↦ isEmptyElim i, fun _ i ↦ isEmptyElim i⟩
  · have hstep : ∀ j a : ℕ, ∃ b, a < b ∧ ∀ i, (e i : ℕ) = j % r → P i b := by
      intro j a
      obtain ⟨b, hb, hP⟩ := frequently_atTop'.mp (h (e.symm ⟨j % r, Nat.mod_lt j hr⟩)) a
      refine ⟨b, hb, fun i hi ↦ ?_⟩
      have hi' : i = e.symm ⟨j % r, Nat.mod_lt j hr⟩ := by
        rw [Equiv.eq_symm_apply]
        exact Fin.ext hi
      rw [hi']
      exact hP
    choose nxt hnxt using hstep
    let m : ℕ → ℕ := fun j ↦ Nat.rec (nxt 0 0) (fun j prev ↦ nxt (j + 1) prev) j
    have hm : StrictMono m := strictMono_nat_of_lt_succ fun j ↦ (hnxt (j + 1) (m j)).1
    have hP : ∀ j i, (e i : ℕ) = j % r → P i (m j) := by
      intro j
      cases j with
      | zero => exact (hnxt 0 0).2
      | succ j => exact (hnxt (j + 1) (m j)).2
    have hdiv : ∀ (k : ℕ) (s : Fin r), (k * r + s) / r = k := fun k s ↦ by
      rw [Nat.mul_comm k r, Nat.mul_add_div hr, Nat.div_eq_of_lt s.2, Nat.add_zero]
    refine ⟨fun k i ↦ m (k * r + (e i : ℕ)), fun k i k' i' hh ↦ ?_, fun k i ↦
      hP _ i (Nat.mul_add_mod_of_lt (e i).2).symm⟩
    have h1 : k * r + (e i : ℕ) = k' * r + (e i' : ℕ) := hm.injective hh
    have h2 : k = k' := by
      have := congrArg (· / r) h1
      simpa only [hdiv] using this
    subst h2
    have h3 : (e i : ℕ) = (e i' : ℕ) := by omega
    exact ⟨rfl, e.injective (Fin.ext h3)⟩

/-- If each member of a finite family embeds in infinitely many blocks, the disjoint sum of the
blocks contains countably many copies of the sum of the family. -/
theorem sigma_sigma_emb_of_frequently {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {κ : Type}
    [Finite κ] {Z : κ → Type u} [∀ i, TopologicalSpace (Z i)]
    (h : ∀ i, ∃ᶠ n in atTop, Z i ≼ X n) : (Σ _ : ℕ, Σ i, Z i) ≼ Σ n, X n := by
  obtain ⟨φ, hφ, hP⟩ := exists_interleave h
  choose f hf using hP
  refine (sigma_sigma_emb (X := fun (_ : ℕ) (i : κ) ↦ Z i)).trans
    ⟨Sigma.map (fun p : (Σ _ : ℕ, κ) ↦ φ p.1 p.2) (fun p ↦ f p.1 p.2),
      (isEmbedding_sigmaMap (σ := fun p : (Σ _ : ℕ, κ) ↦ Z p.2) (τ := X) ?_).mpr
        fun p ↦ hf p.1 p.2⟩
  rintro ⟨k, i⟩ ⟨k', i'⟩ hh
  obtain ⟨rfl, rfl⟩ := hφ k i k' i' hh
  rfl

end tools

namespace Tm

/-- The summands of a term. -/
def atoms : Tm → List Tm
  | zero => []
  | pt => [pt]
  | cone a => [cone a]
  | om a => [om a]
  | sum a b => atoms a ++ atoms b

/-- The sum of a list of terms. -/
def sumL : List Tm → Tm
  | [] => zero
  | t :: l => sum t (sumL l)

/-- Terms describing the proper parts of the space of a term. -/
def D : Tm → List Tm
  | zero => []
  | pt => [zero]
  | cone a => [sum (om a) (sumL ((D a).map cone))]
  | om a => [sum a (sumL ((D a).map om))]
  | sum a b => (D a).map (fun a' ↦ sum a' b) ++ (D b).map (fun b' ↦ sum a b')

theorem emb_sumL : ∀ {l : List Tm} {t : Tm}, t ∈ l → t.space ≼ (sumL l).space
  | x :: l, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact emb_inl (X := t.space) (Y := (sumL l).space)
    · exact (emb_sumL h).trans (emb_inr (X := x.space) (Y := (sumL l).space))

/-- The space of a term embeds in finitely many copies of the sum of its atoms. -/
theorem finEmb_atoms : ∀ a : Tm, FinEmb a.space (Σ p : {p // p ∈ atoms a}, p.1.space)
  | zero => by
    have h0 : Subsingleton zero.space := inferInstanceAs (Subsingleton PEmpty.{1})
    exact ⟨0, fun x ↦ (x : PEmpty.{1}).elim, IsEmbedding.of_subsingleton _⟩
  | pt => FinEmb.of_emb ⟨fun x ↦ ⟨⟨pt, List.mem_singleton_self _⟩, x⟩,
      IsEmbedding.sigmaMk (σ := fun p : {p // p ∈ atoms pt} ↦ p.1.space)
        (i := ⟨pt, List.mem_singleton_self _⟩)⟩
  | cone a => FinEmb.of_emb ⟨fun x ↦ ⟨⟨cone a, List.mem_singleton_self _⟩, x⟩,
      IsEmbedding.sigmaMk (σ := fun p : {p // p ∈ atoms (cone a)} ↦ p.1.space)
        (i := ⟨cone a, List.mem_singleton_self _⟩)⟩
  | om a => FinEmb.of_emb ⟨fun x ↦ ⟨⟨om a, List.mem_singleton_self _⟩, x⟩,
      IsEmbedding.sigmaMk (σ := fun p : {p // p ∈ atoms (om a)} ↦ p.1.space)
        (i := ⟨om a, List.mem_singleton_self _⟩)⟩
  | sum a b => by
    refine FinEmb.sum ((finEmb_atoms a).mono_right ?_) ((finEmb_atoms b).mono_right ?_)
    · exact ⟨Sigma.map (fun p ↦ ⟨p.1, List.mem_append_left _ p.2⟩) (fun _ x ↦ x),
        (isEmbedding_sigmaMap (σ := fun p : {p // p ∈ atoms a} ↦ p.1.space)
          (τ := fun p : {p // p ∈ atoms (sum a b)} ↦ p.1.space)
          (fun p q h ↦ Subtype.ext (Subtype.mk.inj h))).mpr fun _ ↦ IsEmbedding.id⟩
    · exact ⟨Sigma.map (fun p ↦ ⟨p.1, List.mem_append_right _ p.2⟩) (fun _ x ↦ x),
        (isEmbedding_sigmaMap (σ := fun p : {p // p ∈ atoms b} ↦ p.1.space)
          (τ := fun p : {p // p ∈ atoms (sum a b)} ↦ p.1.space)
          (fun p q h ↦ Subtype.ext (Subtype.mk.inj h))).mpr fun _ ↦ IsEmbedding.id⟩

/-- From a pointwise dichotomy to the dichotomy for sequences, for a term that is its own atom. -/
theorem dich_of_pointwise {a m : Tm} (hat : atoms a = [a]) (hD : D a = [m])
    (B : ℕ → Set a.space) (h : ∀ n, (a.space ≼ B n) ∨ FinEmb (B n) m.space) :
    (∀ p ∈ atoms a, ∃ᶠ n in atTop, p.space ≼ B n) ∨
      ∃ a' ∈ D a, ∀ᶠ n in atTop, FinEmb (B n) a'.space := by
  by_cases hf : ∃ᶠ n in atTop, a.space ≼ B n
  · left
    intro p hp
    rw [hat] at hp
    obtain rfl := List.mem_singleton.mp hp
    exact hf
  · right
    refine ⟨m, by rw [hD]; exact List.mem_singleton_self _, ?_⟩
    filter_upwards [not_frequently.mp hf] with n hn
    exact (h n).resolve_left hn

/-- **Dichotomy.** For a sequence of subspaces of the space of `a`: either every atom of `a` embeds
in infinitely many of them, or almost all of them embed in finitely many copies of a proper part. -/
theorem dich : ∀ (a : Tm) (B : ℕ → Set a.space),
    (∀ p ∈ atoms a, ∃ᶠ n in atTop, p.space ≼ B n) ∨
      ∃ a' ∈ D a, ∀ᶠ n in atTop, FinEmb (B n) a'.space
  | zero, B => .inl fun p hp ↦ by simp [atoms] at hp
  | pt, B => by
    have h0 : Subsingleton pt.space := inferInstanceAs (Subsingleton Pt)
    refine dich_of_pointwise rfl rfl B fun n ↦ ?_
    by_cases hB : (B n).Nonempty
    · obtain ⟨x, hx⟩ := hB
      exact .inl ⟨fun _ ↦ ⟨x, hx⟩, IsEmbedding.of_subsingleton _⟩
    · have : Subsingleton (B n) := ⟨fun a _ ↦ (hB ⟨a, a.2⟩).elim⟩
      exact .inr ⟨0, fun a ↦ (hB ⟨a, a.2⟩).elim, IsEmbedding.of_subsingleton _⟩
  | cone a, B => by
    refine dich_of_pointwise rfl rfl B fun n ↦ ?_
    by_cases htop : SCone.top ∈ (B n : Set (Cone a.space))
    · obtain ⟨e⟩ := SCone.nonempty_homeomorph_of_top_mem (B n : Set (Cone a.space)) htop
      rcases dich a (fun k ↦ SCone.blockOf (B n : Set (Cone a.space)) k) with
        hl | ⟨a', ha', hev⟩
      · left
        obtain ⟨K, hK⟩ := finEmb_atoms a
        exact (SCone.emb_cone_of_blocks (X := fun _ ↦ a.space) (fun _ ↦ K) fun _ ↦ hK).trans
          ((SCone.cone_sigma_emb_of_frequently
            (Z := fun p : {p // p ∈ atoms a} ↦ p.1.space) fun p ↦ hl p.1 p.2).trans
            (Emb.of_homeomorph e.symm))
      · right
        obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
          (B := fun k ↦ SCone.blockOf (B n : Set (Cone a.space)) k) (V := a.space)
          (W := a'.space) (fun _ ↦ emb_subtype _) hev
        exact FinEmb.of_emb (((Emb.of_homeomorph e).trans hJ).trans
          (Emb.sum (X' := (om a).space) (Y' := (sumL ((D a).map cone)).space)
            (fin_sigma_emb_nat_sigma J) (emb_sumL (t := cone a') (List.mem_map_of_mem ha'))))
    · exact .inr (FinEmb.of_emb ((SCone.emb_sigma_of_top_notMem _ htop).trans
        (emb_inl (X := (om a).space) (Y := (sumL ((D a).map cone)).space))))
  | om a, B => by
    refine dich_of_pointwise rfl rfl B fun n ↦ ?_
    obtain ⟨e⟩ := nonempty_homeomorph_sigma_traces (B n : Set (Σ _ : ℕ, a.space))
    rcases dich a (fun k ↦ Sigma.mk (β := fun _ : ℕ ↦ a.space) k ⁻¹' B n) with
      hl | ⟨a', ha', hev⟩
    · left
      obtain ⟨K, hK⟩ := finEmb_atoms a
      have h1 : (Σ _ : ℕ, a.space) ≼
          Σ _ : ℕ, Σ q : (Σ _ : Fin K, {p // p ∈ atoms a}), q.2.1.space :=
        Emb.sigma fun _ ↦ hK.trans
          (sigma_sigma_emb (X := fun (_ : Fin K) (p : {p // p ∈ atoms a}) ↦ p.1.space))
      exact (h1.trans (sigma_sigma_emb_of_frequently
        (Z := fun q : (Σ _ : Fin K, {p // p ∈ atoms a}) ↦ q.2.1.space)
        fun q ↦ hl q.2.1 q.2.2)).trans (Emb.of_homeomorph e.symm)
    · right
      obtain ⟨J, hJ⟩ := eventually_atTop.mp hev
      have hsplit := sigma_emb_split_of_ge
        (B := fun k ↦ (Sigma.mk (β := fun _ : ℕ ↦ a.space) k ⁻¹' B n : Set a.space))
        (W := Σ _ : ℕ, a'.space) J fun k hk ↦ by
          obtain ⟨j, hj⟩ := hJ k hk
          exact hj.trans (fin_sigma_emb_nat_sigma j)
      have h1 : FinEmb (Σ k : Fin J,
          (Sigma.mk (β := fun _ : ℕ ↦ a.space) k ⁻¹' B n : Set a.space)) a.space :=
        ⟨J, Emb.sigma' fun k ↦ emb_subtype _⟩
      have h2 : (Σ _ : ℕ, Σ _ : ℕ, a'.space) ≼ (sumL ((D a).map om)).space :=
        sigma_nat_sigma_nat.trans (emb_sumL (t := om a') (List.mem_map_of_mem ha'))
      exact FinEmb.emb_trans ((Emb.of_homeomorph e).trans hsplit)
        (FinEmb.sum (h1.mono_right (emb_inl (X := a.space) (Y := (sumL ((D a).map om)).space)))
          (FinEmb.of_emb (h2.trans (emb_inr (X := a.space)
            (Y := (sumL ((D a).map om)).space)))))
  | sum a b, B => by
    rcases dich a (fun n ↦ Sum.inl ⁻¹' (B n : Set (a.space ⊕ b.space))) with
      hl | ⟨a', ha', hev⟩
    · rcases dich b (fun n ↦ Sum.inr ⁻¹' (B n : Set (a.space ⊕ b.space))) with
        hl' | ⟨b', hb', hev'⟩
      · left
        intro p hp
        rcases List.mem_append.mp hp with h | h
        · exact (hl p h).mono fun n hn ↦ hn.trans (trace_inl_emb _)
        · exact (hl' p h).mono fun n hn ↦ hn.trans (trace_inr_emb _)
      · right
        refine ⟨sum a b', List.mem_append_right _ (List.mem_map_of_mem hb'), ?_⟩
        filter_upwards [hev'] with n hn
        obtain ⟨e⟩ := nonempty_homeomorph_sum_traces (B n : Set (a.space ⊕ b.space))
        exact FinEmb.emb_trans (Emb.of_homeomorph e)
          (FinEmb.sum (FinEmb.of_emb ((emb_subtype _).trans
            (emb_inl (X := a.space) (Y := b'.space))))
            (hn.mono_right (emb_inr (X := a.space) (Y := b'.space))))
    · right
      refine ⟨sum a' b, List.mem_append_left _ (List.mem_map_of_mem ha'), ?_⟩
      filter_upwards [hev] with n hn
      obtain ⟨e⟩ := nonempty_homeomorph_sum_traces (B n : Set (a.space ⊕ b.space))
      exact FinEmb.emb_trans (Emb.of_homeomorph e)
        (FinEmb.sum (hn.mono_right (emb_inl (X := a'.space) (Y := b.space)))
          (FinEmb.of_emb ((emb_subtype _).trans (emb_inr (X := a'.space) (Y := b.space)))))

end Tm

end Funktor.Open.P58
