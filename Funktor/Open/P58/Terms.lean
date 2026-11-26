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
import Funktor.Open.P58.Small
import Funktor.Open.P58.Generic

/-!
# Terms for countable scattered spaces and a decision procedure for embeddability

A term denotes a space: the empty space, a point, the cone over a space, countably many copies of a
space, or the sum of two spaces. For terms `t`, `s` we define by structural recursion two Boolean
functions:

* `Tm.fe t s`: the space of `t` embeds in finitely many copies of the space of `s`;
* `Tm.fo t s`: countably many copies of the space of `t` embed in finitely many copies of the space
  of `s`,

and prove that they decide these relations (`Tm.fe_iff`, `Tm.fo_iff`).
-/

namespace Funktor.Open.P58

open Set Filter Topology

section cones

variable {A B C : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

theorem Cone.finEmb_iff : FinEmb (Cone A) B ↔ Cone A ≼ B :=
  ⟨fun ⟨_, h⟩ ↦ (Cone.emb_sigma h).choose_spec, FinEmb.of_emb⟩

theorem Cone.emb_sum_iff : Cone A ≼ B ⊕ C ↔ (Cone A ≼ B) ∨ (Cone A ≼ C) :=
  ⟨Cone.emb_sum, fun h ↦ h.elim (fun h ↦ h.trans emb_inl) (fun h ↦ h.trans emb_inr)⟩

theorem Cone.emb_omega_iff : (Cone A ≼ Σ _ : ℕ, B) ↔ Cone A ≼ B :=
  ⟨fun h ↦ (Cone.emb_sigma h).choose_spec, fun h ↦ h.trans emb_sigma_nat_self⟩

theorem Cone.emb_cone_iff : Cone A ≼ Cone B ↔ (Cone A ≼ B) ∨ FinEmb A B := by
  constructor
  · intro h
    rcases Cone.emb_scone h with ⟨_, h⟩ | ⟨K, h⟩
    · exact .inl h
    · exact .inr ⟨K, h⟩
  · rintro (h | ⟨K, h⟩)
    · exact h.trans (emb_sigma_nat_self.trans (emb_sigma_scone (X := fun _ ↦ B)))
    · exact SCone.emb_cone_of_blocks (X := fun _ ↦ A) (fun _ ↦ K) fun _ ↦ h

theorem omegaCone_finEmb_iff : FinEmb (Σ _ : ℕ, Cone A) B ↔ ((Σ _ : ℕ, Cone A) ≼ B) :=
  ⟨fun ⟨_, h⟩ ↦ (Cone.omega_emb_finite_sigma h).choose_spec, FinEmb.of_emb⟩

theorem omegaCone_emb_sum_iff :
    ((Σ _ : ℕ, Cone A) ≼ B ⊕ C) ↔ ((Σ _ : ℕ, Cone A) ≼ B) ∨ ((Σ _ : ℕ, Cone A) ≼ C) :=
  ⟨Cone.omega_emb_sum, fun h ↦ h.elim (fun h ↦ h.trans emb_inl) (fun h ↦ h.trans emb_inr)⟩

theorem omegaCone_emb_omega_iff : ((Σ _ : ℕ, Cone A) ≼ Σ _ : ℕ, B) ↔ Cone A ≼ B :=
  ⟨fun h ↦ (Cone.emb_sigma (emb_sigma_nat_self.trans h)).choose_spec,
    fun h ↦ Emb.sigma fun _ ↦ h⟩

theorem omegaCone_emb_cone_iff : ((Σ _ : ℕ, Cone A) ≼ Cone B) ↔ Cone A ≼ B := by
  constructor
  · intro h
    by_contra hn
    exact Cone.not_omega_emb_cone hn h
  · exact fun h ↦ (Emb.sigma fun _ ↦ h).trans (emb_sigma_scone (X := fun _ ↦ B))

end cones

/-- Terms denoting countable scattered spaces of finite rank. -/
inductive Tm : Type
  | zero : Tm
  | pt : Tm
  | cone (t : Tm) : Tm
  | om (t : Tm) : Tm
  | sum (t s : Tm) : Tm
  deriving DecidableEq, Repr

namespace Tm

/-- The space denoted by a term. -/
def space : Tm → Type
  | zero => PEmpty.{1}
  | pt => Pt
  | cone t => Cone t.space
  | om t => Σ _ : ℕ, t.space
  | sum t s => t.space ⊕ s.space

instance instTop : (t : Tm) → TopologicalSpace t.space
  | zero => inferInstanceAs (TopologicalSpace PEmpty.{1})
  | pt => inferInstanceAs (TopologicalSpace Pt)
  | cone t => letI := instTop t; inferInstanceAs (TopologicalSpace (Cone t.space))
  | om t => letI := instTop t; inferInstanceAs (TopologicalSpace (Σ _ : ℕ, t.space))
  | sum t s =>
    letI := instTop t
    letI := instTop s
    inferInstanceAs (TopologicalSpace (t.space ⊕ s.space))

/-- The denoted space is nonempty. -/
def nonempty : Tm → Bool
  | zero => false
  | pt => true
  | cone _ => true
  | om t => t.nonempty
  | sum t s => t.nonempty || s.nonempty

/-- The denoted space is infinite. -/
def infinite : Tm → Bool
  | zero => false
  | pt => false
  | cone t => t.nonempty
  | om t => t.nonempty
  | sum t s => t.infinite || s.infinite

/-- `coneIn fa aE s`: the cone over `a` embeds in `s`, where `fa` decides whether `a` embeds in
finitely many copies of a term and `aE` says that `a` is empty. -/
def coneIn (fa : Tm → Bool) (aE : Bool) : Tm → Bool
  | zero => false
  | pt => aE
  | cone s => coneIn fa aE s || fa s
  | om s => coneIn fa aE s
  | sum s₁ s₂ => coneIn fa aE s₁ || coneIn fa aE s₂

/-- `omConeIn fc s`: countably many copies of a cone embed in `s`, where `fc` decides whether
the cone embeds in a term. -/
def omConeIn (fc : Tm → Bool) : Tm → Bool
  | zero => false
  | pt => false
  | cone s => fc s
  | om s => fc s
  | sum s₁ s₂ => omConeIn fc s₁ || omConeIn fc s₂

/-- The pair of decision functions for a term on the left. -/
def dec : Tm → (Tm → Bool) × (Tm → Bool)
  | zero => (fun _ ↦ true, fun _ ↦ true)
  | pt => (nonempty, infinite)
  | cone a => (coneIn (dec a).1 (!a.nonempty), omConeIn (coneIn (dec a).1 (!a.nonempty)))
  | om a => ((dec a).2, (dec a).2)
  | sum a b => (fun s ↦ (dec a).1 s && (dec b).1 s, fun s ↦ (dec a).2 s && (dec b).2 s)

/-- `fe t s`: the space of `t` embeds in finitely many copies of the space of `s`. -/
def fe (t s : Tm) : Bool := (dec t).1 s

/-- `fo t s`: countably many copies of the space of `t` embed in finitely many copies of the space
of `s`. -/
def fo (t s : Tm) : Bool := (dec t).2 s

theorem nonempty_iff : ∀ t : Tm, t.nonempty = true ↔ Nonempty t.space
  | zero => by
    simp only [nonempty, Bool.false_eq_true, false_iff, not_nonempty_iff]
    exact inferInstanceAs (IsEmpty PEmpty.{1})
  | pt => by
    simp only [nonempty, true_iff]
    exact ⟨PUnit.unit⟩
  | cone t => by
    simp only [nonempty, true_iff]
    exact ⟨(SCone.top : Cone t.space)⟩
  | om t => by
    rw [nonempty, nonempty_iff t]
    exact ⟨fun ⟨x⟩ ↦ ⟨(⟨0, x⟩ : Σ _ : ℕ, t.space)⟩, fun ⟨p⟩ ↦ ⟨p.2⟩⟩
  | sum t s => by
    rw [nonempty, Bool.or_eq_true, nonempty_iff t, nonempty_iff s]
    constructor
    · rintro (⟨⟨x⟩⟩ | ⟨⟨y⟩⟩)
      · exact ⟨(Sum.inl x : t.space ⊕ s.space)⟩
      · exact ⟨(Sum.inr y : t.space ⊕ s.space)⟩
    · rintro ⟨x | y⟩
      · exact .inl ⟨x⟩
      · exact .inr ⟨y⟩

theorem isEmpty_iff (t : Tm) : (!t.nonempty) = true ↔ IsEmpty t.space := by
  rw [Bool.not_eq_true', ← not_iff_not, Bool.not_eq_false, nonempty_iff, not_isEmpty_iff]

theorem subsingleton_cone {Z : Type} [IsEmpty Z] : Subsingleton (Cone Z) := by
  refine ⟨fun a b ↦ ?_⟩
  induction a using SCone.rec with
  | hmk p => exact isEmptyElim p.2
  | htop =>
    induction b using SCone.rec with
    | hmk p => exact isEmptyElim p.2
    | htop => rfl

theorem finite_of_infinite_false : ∀ t : Tm, t.infinite = false → Finite t.space
  | zero, _ => inferInstanceAs (Finite PEmpty.{1})
  | pt, _ => inferInstanceAs (Finite Pt)
  | cone t, h => by
    have h' : (!t.nonempty) = true := by simpa [infinite] using h
    have := (isEmpty_iff t).mp h'
    have : Subsingleton (Cone t.space) := subsingleton_cone
    exact (Finite.of_subsingleton : Finite (Cone t.space))
  | om t, h => by
    have h' : (!t.nonempty) = true := by simpa [infinite] using h
    have := (isEmpty_iff t).mp h'
    have : IsEmpty (Σ _ : ℕ, t.space) := ⟨fun p ↦ isEmptyElim p.2⟩
    exact (Finite.of_subsingleton : Finite (Σ _ : ℕ, t.space))
  | sum t s, h => by
    rw [infinite, Bool.or_eq_false_iff] at h
    have := finite_of_infinite_false t h.1
    have := finite_of_infinite_false s h.2
    exact inferInstanceAs (Finite (t.space ⊕ s.space))

theorem Nn_emb_of_infinite : ∀ t : Tm, t.infinite = true → Nn ≼ t.space
  | zero, h => by simp [infinite] at h
  | pt, h => by simp [infinite] at h
  | cone t, h => by
    obtain ⟨x⟩ := (nonempty_iff t).mp h
    exact (Emb.sigma (X := fun _ ↦ Pt) (Y := fun _ ↦ t.space)
      fun _ ↦ ⟨fun _ ↦ x, IsEmbedding.of_subsingleton _⟩).trans
      (emb_sigma_scone (X := fun _ ↦ t.space))
  | om t, h => by
    obtain ⟨x⟩ := (nonempty_iff t).mp h
    exact Emb.sigma (X := fun _ ↦ Pt) (Y := fun _ ↦ t.space)
      fun _ ↦ ⟨fun _ ↦ x, IsEmbedding.of_subsingleton _⟩
  | sum t s, h => by
    rw [infinite, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (Nn_emb_of_infinite t h).trans (emb_inl (X := t.space) (Y := s.space))
    · exact (Nn_emb_of_infinite s h).trans (emb_inr (X := t.space) (Y := s.space))

theorem coneIn_iff {a : Tm} {fa : Tm → Bool} {aE : Bool}
    (hfa : ∀ s : Tm, fa s = true ↔ FinEmb a.space s.space) (haE : aE = true ↔ IsEmpty a.space) :
    ∀ s : Tm, coneIn fa aE s = true ↔ Cone a.space ≼ s.space
  | zero => by
    simp only [coneIn, Bool.false_eq_true, false_iff]
    rintro ⟨f, -⟩
    exact (f SCone.top : PEmpty.{1}).elim
  | pt => by
    rw [coneIn, haE]
    constructor
    · intro h
      have : Subsingleton (Cone a.space) := subsingleton_cone
      exact ⟨fun _ ↦ PUnit.unit, IsEmbedding.of_subsingleton _⟩
    · intro h
      by_contra hne
      rw [not_isEmpty_iff] at hne
      exact Cone.not_emb_finite (Y := Pt) h
  | cone s => by
    rw [coneIn, Bool.or_eq_true, coneIn_iff hfa haE s, hfa s]
    exact Cone.emb_cone_iff.symm
  | om s => by
    rw [coneIn, coneIn_iff hfa haE s]
    exact Cone.emb_omega_iff.symm
  | sum s₁ s₂ => by
    rw [coneIn, Bool.or_eq_true, coneIn_iff hfa haE s₁, coneIn_iff hfa haE s₂]
    exact Cone.emb_sum_iff.symm

theorem omConeIn_iff {a : Tm} {fc : Tm → Bool}
    (hfc : ∀ s : Tm, fc s = true ↔ Cone a.space ≼ s.space) :
    ∀ s : Tm, omConeIn fc s = true ↔ ((Σ _ : ℕ, Cone a.space) ≼ s.space)
  | zero => by
    simp only [omConeIn, Bool.false_eq_true, false_iff]
    rintro ⟨f, -⟩
    exact (f ⟨0, SCone.top⟩ : PEmpty.{1}).elim
  | pt => by
    simp only [omConeIn, Bool.false_eq_true, false_iff]
    exact not_emb_finite_of_infinite (Y := Pt)
  | cone s => by
    rw [omConeIn, hfc s]
    exact omegaCone_emb_cone_iff.symm
  | om s => by
    rw [omConeIn, hfc s]
    exact omegaCone_emb_omega_iff.symm
  | sum s₁ s₂ => by
    rw [omConeIn, Bool.or_eq_true, omConeIn_iff hfc s₁, omConeIn_iff hfc s₂]
    exact omegaCone_emb_sum_iff.symm

theorem dec_iff : ∀ t s : Tm, ((dec t).1 s = true ↔ FinEmb t.space s.space) ∧
    ((dec t).2 s = true ↔ FinEmb (Σ _ : ℕ, t.space) s.space)
  | zero, s => by
    have h0 : Subsingleton zero.space := inferInstanceAs (Subsingleton PEmpty.{1})
    have h1 : Subsingleton (Σ _ : ℕ, zero.space) :=
      ⟨fun p _ ↦ (p.2 : PEmpty.{1}).elim⟩
    exact ⟨iff_of_true rfl ⟨0, fun x ↦ (x : PEmpty.{1}).elim, IsEmbedding.of_subsingleton _⟩,
      iff_of_true rfl ⟨0, fun p ↦ (p.2 : PEmpty.{1}).elim, IsEmbedding.of_subsingleton _⟩⟩
  | pt, s => by
    have h0 : Subsingleton pt.space := inferInstanceAs (Subsingleton Pt)
    constructor
    · change s.nonempty = true ↔ _
      rw [nonempty_iff]
      constructor
      · rintro ⟨x⟩
        exact FinEmb.of_emb ⟨fun _ ↦ x, IsEmbedding.of_subsingleton _⟩
      · rintro ⟨k, f, -⟩
        exact ⟨(f PUnit.unit).2⟩
    · change s.infinite = true ↔ _
      constructor
      · exact fun h ↦ FinEmb.of_emb (Nn_emb_of_infinite s h)
      · rintro ⟨k, h⟩
        by_contra hs
        rw [Bool.not_eq_true] at hs
        have := finite_of_infinite_false s hs
        exact not_emb_finite_of_infinite (X := Nn) h
  | cone a, s => by
    have hc := coneIn_iff (fun s' ↦ (dec_iff a s').1) (isEmpty_iff a)
    constructor
    · change coneIn (dec a).1 (!a.nonempty) s = true ↔ _
      rw [hc s]
      exact Cone.finEmb_iff.symm
    · change omConeIn (coneIn (dec a).1 (!a.nonempty)) s = true ↔ _
      rw [omConeIn_iff hc s]
      exact omegaCone_finEmb_iff.symm
  | om a, s => by
    have h := (dec_iff a s).2
    exact ⟨h, h.trans ⟨fun h' ↦ FinEmb.emb_trans sigma_nat_sigma_nat h',
      fun h' ↦ FinEmb.emb_trans emb_sigma_nat_self h'⟩⟩
  | sum a b, s => by
    obtain ⟨ha1, ha2⟩ := dec_iff a s
    obtain ⟨hb1, hb2⟩ := dec_iff b s
    constructor
    · change ((dec a).1 s && (dec b).1 s) = true ↔ _
      rw [Bool.and_eq_true, ha1, hb1]
      exact ⟨fun h ↦ h.1.sum h.2,
        fun h ↦ ⟨FinEmb.emb_trans emb_inl h, FinEmb.emb_trans emb_inr h⟩⟩
    · change ((dec a).2 s && (dec b).2 s) = true ↔ _
      rw [Bool.and_eq_true, ha2, hb2]
      exact ⟨fun h ↦ FinEmb.emb_trans sigma_nat_sum_emb (h.1.sum h.2),
        fun h ↦ ⟨FinEmb.emb_trans (Emb.sigma fun _ ↦ emb_inl) h,
          FinEmb.emb_trans (Emb.sigma fun _ ↦ emb_inr) h⟩⟩

/-- `fe` decides embeddability in finitely many copies. -/
theorem fe_iff (t s : Tm) : fe t s = true ↔ FinEmb t.space s.space := (dec_iff t s).1

/-- `fo` decides embeddability of countably many copies in finitely many copies. -/
theorem fo_iff (t s : Tm) : fo t s = true ↔ FinEmb (Σ _ : ℕ, t.space) s.space := (dec_iff t s).2

end Tm

end Funktor.Open.P58
