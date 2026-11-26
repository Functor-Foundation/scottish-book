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
import Funktor.Open.P58.Deriv

/-!
# Checking covering relations by computation

`Cov X Y`: `X` embeds in `Y`, not conversely, and every space between them is bi-embeddable with
one of the two. For terms `z₁`, `z₂`, `W`, `Y` we define Boolean conditions (computed with `Tm.fe`,
`Tm.fo` and `Tm.D`) and prove that they imply the covering relations of the two chains:

* `Tm.cov_first`: the flag is covered by the flag with a point over `z₁ ⊕ z₂`;
* `Tm.cov_step`: the flag with a point over `W` is covered by the flag with a point over `W ⊕ Y`;
* `Tm.cov_short`: the two covering relations of the short chain.
-/

namespace Funktor.Open.P58

open Set Filter Topology

section cov

/-- `X` is covered by `Y`: `X` embeds in `Y`, `Y` does not embed in `X`, and every space between
them embeds in `X` or contains a copy of `Y`. -/
def Cov (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] : Prop :=
  (X ≼ Y) ∧ ¬ (Y ≼ X) ∧ ∀ (E : Type) [TopologicalSpace E], X ≼ E → E ≼ Y → (E ≼ X) ∨ (Y ≼ E)

variable {X Y Y' : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Y']

theorem Cov.of_subsets (h1 : X ≼ Y) (h2 : ¬ (Y ≼ X))
    (hc : ∀ S : Set Y, X ≼ S → (S ≼ X) ∨ (Y ≼ S)) : Cov X Y := by
  refine ⟨h1, h2, fun E _ hXE hEY ↦ ?_⟩
  obtain ⟨φ, hφ⟩ := hEY
  have e := hφ.toHomeomorph
  rcases hc (range φ) (hXE.trans (Emb.of_homeomorph e)) with h | h
  · exact .inl ((Emb.of_homeomorph e).trans h)
  · exact .inr (h.trans (Emb.of_homeomorph e.symm))

theorem Cov.congr_right (h : Cov X Y) (e₁ : Y ≼ Y') (e₂ : Y' ≼ Y) : Cov X Y' :=
  ⟨h.1.trans e₁, fun h' ↦ h.2.1 (e₁.trans h'), fun E _ hXE hEY ↦
    (h.2.2 E hXE (hEY.trans e₂)).imp id fun h' ↦ e₂.trans h'⟩

theorem Flag.fin_absorb {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂] (k : ℕ) :
    (Σ _ : Fin k, Flag Z₁ Z₂) ≼ Flag Z₁ Z₂ :=
  (fin_sigma_emb_nat_sigma k).trans
    (sigma_nat_sum_emb.trans (Emb.sum sigma_nat_sigma_nat sigma_nat_sigma_nat))

theorem IsPrime.of_equiv {g g' : Type} [TopologicalSpace g] [TopologicalSpace g'] (h₁ : g ≼ g')
    (h₂ : g' ≼ g) (hp : IsPrime g') : IsPrime g :=
  fun κ _ X _ h ↦ (hp κ X (h₂.trans h)).imp fun _ hi ↦ h₁.trans hi

theorem Pt.isPrime : IsPrime Pt :=
  IsPrime.of_equiv (g' := Cone PEmpty.{1}) ⟨fun _ ↦ SCone.top, IsEmbedding.of_subsingleton _⟩
    ⟨fun _ ↦ PUnit.unit, IsEmbedding.of_subsingleton _⟩ Cone.isPrime

theorem Nn.isPrime : IsPrime Nn :=
  IsPrime.of_equiv (g' := Σ _ : ℕ, Cone PEmpty.{1})
    (Emb.sigma (X := fun _ ↦ Pt) (Y := fun _ ↦ Cone PEmpty.{1})
      fun _ ↦ ⟨fun _ ↦ SCone.top, IsEmbedding.of_subsingleton _⟩)
    (Emb.sigma (X := fun _ ↦ Cone PEmpty.{1}) (Y := fun _ ↦ Pt)
      fun _ ↦ ⟨fun _ ↦ PUnit.unit, IsEmbedding.of_subsingleton _⟩) Cone.omega_isPrime

/-- A point over `Cone Z₂` together with the copies of `Cone Z₂` does not embed in the copies of
`Cone Z₁` together with that point. -/
theorem not_flag_top_emb {Z₁ Z₂ : Type} [TopologicalSpace Z₁] [TopologicalSpace Z₂]
    (hC1 : ¬ (Cone (Cone Z₂) ≼ Σ _ : ℕ, Cone Z₁)) (hC2 : ¬ (Cone (Cone Z₂) ≼ Cone Z₂))
    (h2 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Σ _ : ℕ, Cone Z₁)) (h3 : ¬ ((Σ _ : ℕ, Cone Z₂) ≼ Cone Z₂)) :
    ¬ (Flag Z₁ Z₂ ⊕ Cone (Cone Z₂) ≼ (Σ _ : ℕ, Cone Z₁) ⊕ Cone (Cone Z₂)) := by
  intro hh
  obtain ⟨φ, hφ⟩ := (Emb.sum (emb_inr : (Σ _ : ℕ, Cone Z₂) ≼ Flag Z₁ Z₂)
    (Emb.refl (Cone (Cone Z₂)))).trans hh
  have htop : φ (.inr SCone.top) = .inr SCone.top :=
    Cone.top_of_emb_sum_scone (f := fun c ↦ φ (.inr c))
      (hφ.comp IsOpenEmbedding.inr.isEmbedding) hC1 (fun _ ↦ hC2)
  obtain ⟨K, hK⟩ := emb_away_of_top hφ htop
  rcases Cone.omega_emb_sum hK with h | h
  · exact h2 h
  · exact h3 (Cone.omega_emb_finite_sigma h).choose_spec

end cov

namespace Tm

/-- The term is a point, a cone or a countable sum. -/
def atomic : Tm → Bool
  | pt => true
  | cone _ => true
  | om _ => true
  | _ => false

/-- The term denotes a prime space: a point, a cone, countably many points or countably many
copies of a cone. -/
def primeAtom : Tm → Bool
  | pt => true
  | cone _ => true
  | om pt => true
  | om (cone _) => true
  | _ => false

/-- All summands of the term are prime. -/
def allPrime (W : Tm) : Bool := (atoms W).all primeAtom

/-- The term of the flag `ω·C(z₁) ⊔ ω·C(z₂)`. -/
def flag (z₁ z₂ : Tm) : Tm := sum (om (cone z₁)) (om (cone z₂))

/-- The sum of the proper parts. -/
def dT (t : Tm) : Tm := sumL (D t)

theorem isPrime_of_primeAtom : ∀ p : Tm, primeAtom p = true → IsPrime p.space
  | pt, _ => Pt.isPrime
  | cone a, _ => Cone.isPrime (Z := a.space)
  | om pt, _ => Nn.isPrime
  | om (cone a), _ => Cone.omega_isPrime (Z := a.space)
  | zero, h => by simp [primeAtom] at h
  | sum _ _, h => by simp [primeAtom] at h
  | om zero, h => by simp [primeAtom] at h
  | om (om _), h => by simp [primeAtom] at h
  | om (sum _ _), h => by simp [primeAtom] at h

theorem atom_emb : ∀ {a p : Tm}, p ∈ atoms a → p.space ≼ a.space
  | zero, p, h => by simp [atoms] at h
  | pt, p, h => by
    obtain rfl := List.mem_singleton.mp h
    exact Emb.refl _
  | cone a, p, h => by
    obtain rfl := List.mem_singleton.mp h
    exact Emb.refl _
  | om a, p, h => by
    obtain rfl := List.mem_singleton.mp h
    exact Emb.refl _
  | sum a b, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact (atom_emb h).trans (emb_inl (X := a.space) (Y := b.space))
    · exact (atom_emb h).trans (emb_inr (X := a.space) (Y := b.space))

/-- A subspace of the space of an atomic term contains a copy of the whole space or embeds in
finitely many copies of its proper part. -/
theorem atomic_dich {a : Tm} (ha : atomic a = true) (T : Set a.space) :
    (a.space ≼ T) ∨ FinEmb T (dT a).space := by
  have hmem : a ∈ atoms a := by
    cases a <;> simp [atomic] at ha <;> simp [atoms]
  rcases dich a (fun _ ↦ T) with h | ⟨a', ha', hev⟩
  · exact .inl (h a hmem).exists.choose_spec
  · exact .inr (hev.exists.choose_spec.mono_right (emb_sumL ha'))

theorem not_emb_of_fe_false {t s : Tm} (h : fe t s = false) : ¬ (t.space ≼ s.space) := fun he ↦ by
  have h' := (fe_iff t s).mpr (FinEmb.of_emb he)
  rw [h] at h'
  exact Bool.false_ne_true h'

theorem not_emb_of_fo_false {t s : Tm} (h : fo t s = false) :
    ¬ ((Σ _ : ℕ, t.space) ≼ s.space) := fun he ↦ by
  have h' := (fo_iff t s).mpr (FinEmb.of_emb he)
  rw [h] at h'
  exact Bool.false_ne_true h'

/-- The conditions for the first covering step. -/
def firstOk (z₁ z₂ : Tm) : Bool :=
  atomic z₁ && (atomic z₂ && (fe (dT z₁) z₂ && (fe (dT z₂) z₁ &&
    (!fo (cone z₁) (cone (sum z₁ z₂)) && (!fo (cone z₂) (cone (sum z₁ z₂)) &&
      !fe (cone (sum z₁ z₂)) (flag z₁ z₂))))))

/-- The conditions for a later covering step. -/
def stepOk (z₁ z₂ W Y : Tm) : Bool :=
  allPrime W && (atomic Y && (fe (dT Y) W && (fo (sum W Y) (flag z₁ z₂) &&
    (!fe (cone W) (flag z₁ z₂) && (!fe (cone W) (sum W Y) && (!fo (cone z₁) (sum W Y) &&
      (!fo (cone z₂) (sum W Y) && !fe (cone (sum W Y)) (sum (flag z₁ z₂) (cone W)))))))))

/-- The conditions for the short chain. -/
def shortOk (z₁ z₂ : Tm) : Bool :=
  !fo (cone z₁) (cone (cone z₂)) && (!fo (cone z₂) (om (cone z₁)) && (!fo (cone z₂) (cone z₂) &&
    (!fo (cone z₂) (cone (dT (cone z₂))) && (!fo (cone z₁) (om (cone z₂)) &&
      (!fe (cone (cone z₂)) (flag z₁ z₂) && (fo (dT (cone z₂)) (om (cone z₁)) &&
        !fe (cone (cone z₂)) (cone z₂)))))))

theorem cov_first {z₁ z₂ : Tm} (h : firstOk z₁ z₂ = true) :
    Cov (Flag z₁.space z₂.space) (Flag z₁.space z₂.space ⊕ Cone (z₁.space ⊕ z₂.space)) := by
  simp only [firstOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  refine Cov.of_subsets emb_inl (fun hh ↦ not_emb_of_fe_false h7 (emb_inr.trans hh))
    (cover_first_step (fun T ↦ ?_) (fun T ↦ ?_) (not_emb_of_fo_false h5)
      (not_emb_of_fo_false h6))
  · obtain ⟨e⟩ := nonempty_homeomorph_sum_traces T
    rcases atomic_dich h1 (Sum.inl ⁻¹' T) with h | h
    · exact .inl (h.trans (trace_inl_emb T))
    · exact .inr (FinEmb.emb_trans (Emb.of_homeomorph e)
        (FinEmb.sum (h.trans ((fe_iff _ _).mp h3)) (FinEmb.of_emb (emb_subtype _))))
  · obtain ⟨e⟩ := nonempty_homeomorph_sum_traces T
    rcases atomic_dich h2 (Sum.inr ⁻¹' T) with h | h
    · exact .inl (h.trans (trace_inr_emb T))
    · exact .inr (FinEmb.emb_trans (Emb.of_homeomorph e)
        (FinEmb.sum (FinEmb.of_emb (emb_subtype _)) (h.trans ((fe_iff _ _).mp h4))))

theorem cov_step {z₁ z₂ W Y : Tm} (h : stepOk z₁ z₂ W Y = true) :
    Cov (Flag z₁.space z₂.space ⊕ Cone W.space)
      (Flag z₁.space z₂.space ⊕ Cone (W.space ⊕ Y.space)) := by
  simp only [stepOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  refine Cov.of_subsets (Emb.sum (Emb.refl _) (SCone.emb_of_blocks fun _ ↦ emb_inl))
    (fun hh ↦ not_emb_of_fe_false h9 (emb_inr.trans hh))
    (cover_cone_step (g := fun p : {p // p ∈ atoms W} ↦ p.1.space)
      (fun p ↦ isPrime_of_primeAtom p.1 (List.all_eq_true.mp h1 p.1 p.2)) (fun p ↦ atom_emb p.2)
      (finEmb_atoms W) (fun T ↦ ?_) ?_ (not_emb_of_fe_false h5) (not_emb_of_fe_false h6)
      (not_emb_of_fo_false h7) (not_emb_of_fo_false h8))
  · obtain ⟨e⟩ := nonempty_homeomorph_sum_traces T
    rcases atomic_dich h2 (Sum.inr ⁻¹' T) with h | h
    · exact .inl (h.trans (trace_inr_emb T))
    · exact .inr (FinEmb.emb_trans (Emb.of_homeomorph e)
        (FinEmb.sum (FinEmb.of_emb (emb_subtype _)) (h.trans ((fe_iff _ _).mp h3))))
  · obtain ⟨k, hk⟩ := (fo_iff _ _).mp h4
    exact hk.trans (Flag.fin_absorb k)

theorem cov_short {z₁ z₂ : Tm} (h : shortOk z₁ z₂ = true) :
    Cov (Flag z₁.space z₂.space) ((Σ _ : ℕ, Cone z₁.space) ⊕ Cone (Cone z₂.space)) ∧
      Cov ((Σ _ : ℕ, Cone z₁.space) ⊕ Cone (Cone z₂.space))
        (Flag z₁.space z₂.space ⊕ Cone (Cone z₂.space)) := by
  simp only [shortOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hdP : ∀ T : Set (Cone z₂.space), (Cone z₂.space ≼ T) ∨
      ∃ k, T ≼ Σ _ : Fin k, (dT (cone z₂)).space := fun T ↦ atomic_dich (a := cone z₂) rfl T
  have n1 := not_emb_of_fo_false h1
  have n2 := not_emb_of_fo_false h2
  have n3 := not_emb_of_fo_false h3
  have n4 := not_emb_of_fo_false h4
  have n5 := not_emb_of_fo_false h5
  have n6 := not_emb_of_fe_false h6
  have n8 := not_emb_of_fe_false h8
  have h7' : (Σ _ : ℕ, (dT (cone z₂)).space) ≼ Σ _ : ℕ, Cone z₁.space := by
    obtain ⟨k, hk⟩ := (fo_iff _ _).mp h7
    exact hk.trans ((fin_sigma_emb_nat_sigma k).trans sigma_nat_sigma_nat)
  constructor
  · exact Cov.of_subsets
      (Emb.sum (Emb.refl _) (emb_sigma_scone (X := fun _ ↦ Cone z₂.space)))
      (fun hh ↦ n6 (emb_inr.trans hh)) (cover_flag_closed hdP n1 n2 n3 n4)
  · exact Cov.of_subsets (Emb.sum emb_inl (Emb.refl _))
      (not_flag_top_emb (fun hh ↦ n6 (hh.trans emb_inl)) n8 n2 n3)
      (cover_closed_top hdP n1 n5 n6 h7')

/-- The conditions for a general first covering step: a point over `W` all of whose proper parts
are absorbed by the flag. -/
def firstGenOk (z₁ z₂ W : Tm) : Bool :=
  (D W).all (fun W' ↦ fe (cone W') (flag z₁ z₂)) && (fo W (flag z₁ z₂) &&
    (!fe (cone W) (flag z₁ z₂) && (!fo (cone z₁) (cone W) && !fo (cone z₂) (cone W))))

theorem cov_first_gen {z₁ z₂ W : Tm} (h : firstGenOk z₁ z₂ W = true) :
    Cov (Flag z₁.space z₂.space) (Flag z₁.space z₂.space ⊕ Cone W.space) := by
  simp only [firstGenOk, Bool.and_eq_true, Bool.not_eq_true'] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hW : (Σ _ : ℕ, W.space) ≼ Flag z₁.space z₂.space := by
    obtain ⟨k, hk⟩ := (fo_iff _ _).mp h2
    exact hk.trans (Flag.fin_absorb k)
  refine Cov.of_subsets emb_inl (fun hh ↦ not_emb_of_fe_false h3 (emb_inr.trans hh)) fun S hS ↦ ?_
  obtain ⟨e⟩ := nonempty_homeomorph_sum_traces S
  have hsmall : ((Sum.inr ⁻¹' S : Set (Cone W.space)) ≼ Flag z₁.space z₂.space) →
      S ≼ Flag z₁.space z₂.space := fun h ↦
    (Emb.of_homeomorph e).trans (Flag.absorb (emb_subtype _) h)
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
      have hA : Flag z₁.space z₂.space ≼ (Sum.inl ⁻¹' S : Set (Flag z₁.space z₂.space)) :=
        omega_sum_emb_left (hS.trans (Emb.of_homeomorph e))
          (fun hh ↦ not_emb_of_fo_false h4 (hh.trans (emb_subtype _)))
          (fun hh ↦ not_emb_of_fo_false h5 (hh.trans (emb_subtype _)))
      exact (Emb.sum hA hC).trans (Emb.of_homeomorph e.symm)
    · left
      obtain ⟨J, hJ⟩ := SCone.emb_of_eventually
        (B := fun k ↦ SCone.blockOf (Sum.inr ⁻¹' S : Set (Cone W.space)) k) (V := W.space)
        (W := W'.space) (fun _ ↦ emb_subtype _) hev
      have hc : Cone W'.space ≼ Flag z₁.space z₂.space :=
        Cone.finEmb_iff.mp ((fe_iff _ _).mp (List.all_eq_true.mp h1 W' hW'))
      exact hsmall (((Emb.of_homeomorph e').trans hJ).trans
        (Flag.absorb ((fin_sigma_emb_nat_sigma J).trans hW) hc))
  · exact .inl (hsmall ((SCone.emb_sigma_of_top_notMem _ htop).trans hW))

end Tm

end Funktor.Open.P58
