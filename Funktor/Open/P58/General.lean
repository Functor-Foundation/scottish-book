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
import Funktor.Open.P58.Main
import Funktor.Open.P58.Checker

/-!
# Scottish Book Problem 58 (Ruziewicz), part (a): examples from a computable certificate

`Tm.example_of_check`: if terms `z₁`, `z₂` and a list of terms `Ys` pass the Boolean test
`Tm.check`, then there are sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C` with
`N = Ys.length`. The sets are the images in the line of the spaces of the terms

* `A`: countably many copies of the cones over `z₁` and over `z₂`;
* `B`: countably many copies of the cone over `z₁` and a point over the cone over `z₂`;
* `Aⱼ`: `A` together with a point over `z₁ ⊕ z₂ ⊕ Y₁ ⊕ ⋯ ⊕ Y_{j-1}`; `C` is the last of them.
-/

namespace Funktor.Open.P58

open ScottishBook58 Set Topology

namespace Tm

/-- The space of every term embeds in the line. -/
theorem emb_real : ∀ t : Tm, t.space ≼ ℝ
  | zero => by
    have h0 : Subsingleton zero.space := inferInstanceAs (Subsingleton PEmpty.{1})
    exact ⟨fun x ↦ (x : PEmpty.{1}).elim, IsEmbedding.of_subsingleton _⟩
  | pt => Pt_emb_real
  | cone t => SCone.emb_real (X := fun _ ↦ t.space) fun _ ↦ emb_real t
  | om t => sigma_emb_real (X := fun _ ↦ t.space) fun _ ↦ emb_real t
  | sum t s => sum_emb_real (emb_real t) (emb_real s)

/-- A set of reals homeomorphic to the space of the term. -/
noncomputable def set (t : Tm) : Set ℝ := range (emb_real t).choose

theorem precedes_of_cov {s t : Tm} (h : Cov s.space t.space) : Precedes s.set t.set := by
  have hf := (emb_real s).choose_spec
  have hg := (emb_real t).choose_spec
  refine ⟨⟨(embeds_range_iff hf hg).mpr h.1, fun h' ↦ h.2.1 ((embeds_range_iff hg hf).mp h')⟩, ?_⟩
  rintro ⟨E, ⟨hAE, hEA⟩, ⟨hEB, hBE⟩⟩
  have hAE' : s.set ≼ E := hAE
  have hEB' : E ≼ t.set := hEB
  rcases h.2.2 E ((Emb.of_homeomorph hf.toHomeomorph).trans hAE')
    (hEB'.trans (emb_of_range hg)) with h' | h'
  · have h'' : E ≼ s.set := h'.trans (Emb.of_homeomorph hf.toHomeomorph)
    exact hEA h''
  · have h'' : t.set ≼ E := (emb_of_range hg).trans h'
    exact hBE h''

/-- The blocks of the `j`-th point of the long chain. -/
def wAt : Tm → List Tm → ℕ → Tm
  | W, _, 0 => W
  | W, [], _ + 1 => W
  | W, Y :: Ys, j + 1 => wAt (sum W Y) Ys j

/-- The conditions for the long chain starting from a point over `W`. -/
def chainOk (z₁ z₂ : Tm) : Tm → List Tm → Bool
  | W, [] => fe W (cone z₂) && fe (cone z₂) W
  | W, Y :: Ys => stepOk z₁ z₂ W Y && chainOk z₁ z₂ (sum W Y) Ys

/-- The complete test. -/
def check (z₁ z₂ : Tm) (Ys : List Tm) : Bool :=
  firstOk z₁ z₂ && (chainOk z₁ z₂ (sum z₁ z₂) Ys && shortOk z₁ z₂)

/-- The term of the flag with a point over `W`. -/
def withPoint (z₁ z₂ W : Tm) : Tm := sum (flag z₁ z₂) (cone W)

theorem chain_cov {z₁ z₂ : Tm} : ∀ (Ys : List Tm) (W : Tm), chainOk z₁ z₂ W Ys = true →
    (∀ j, j < Ys.length → Cov (withPoint z₁ z₂ (wAt W Ys j)).space
      (withPoint z₁ z₂ (wAt W Ys (j + 1))).space) ∧
    fe (wAt W Ys Ys.length) (cone z₂) = true ∧ fe (cone z₂) (wAt W Ys Ys.length) = true
  | [], W, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    exact ⟨fun j hj ↦ absurd hj (Nat.not_lt_zero j), h.1, h.2⟩
  | Y :: Ys, W, h => by
    simp only [chainOk, Bool.and_eq_true] at h
    obtain ⟨hstep, hrest⟩ := h
    obtain ⟨ih1, ih2, ih3⟩ := chain_cov Ys (sum W Y) hrest
    refine ⟨fun j hj ↦ ?_, ih2, ih3⟩
    cases j with
    | zero =>
      cases Ys with
      | nil => exact cov_step hstep
      | cons Y' Ys' => exact cov_step hstep
    | succ j => exact ih1 j (Nat.lt_of_succ_lt_succ hj)

/-- The long and the short chain from covering relations: the first step is given, the others
are checked by computation. -/
theorem example_of_chain (z₁ z₂ W : Tm) (Ys : List Tm)
    (hfirst : Cov (flag z₁ z₂).space (withPoint z₁ z₂ W).space)
    (hchain : chainOk z₁ z₂ W Ys = true) (hshort : shortOk z₁ z₂ = true) :
    ∃ (A B C : Set ℝ) (As : Fin (Ys.length + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧
      ∀ i : Fin (Ys.length + 1), Precedes (As i.castSucc) (As i.succ) := by
  obtain ⟨hcov, htop1, htop2⟩ := chain_cov Ys W hchain
  obtain ⟨hAB, hBC⟩ := cov_short hshort
  -- the terms of the long chain
  let seq : ℕ → Tm := fun i ↦ match i with
    | 0 => flag z₁ z₂
    | j + 1 => withPoint z₁ z₂ (wAt W Ys j)
  have hseq : ∀ i, i < Ys.length + 1 → Cov (seq i).space (seq (i + 1)).space := by
    intro i hi
    cases i with
    | zero =>
      have h0 : wAt W Ys 0 = W := by cases Ys <;> rfl
      change Cov (flag z₁ z₂).space (withPoint z₁ z₂ (wAt W Ys 0)).space
      rw [h0]
      exact hfirst
    | succ j => exact hcov j (Nat.lt_of_succ_lt_succ hi)
  -- the top of the long chain is bi-embeddable with the top of the short chain
  have hBC' : Cov (sum (om (cone z₁)) (cone (cone z₂))).space (seq (Ys.length + 1)).space := by
    obtain ⟨k₁, hk₁⟩ := (fe_iff _ _).mp htop1
    obtain ⟨k₂, hk₂⟩ := (fe_iff _ _).mp htop2
    exact hBC.congr_right
      (Emb.sum (Emb.refl _) (SCone.emb_cone_of_blocks
        (X := fun _ ↦ Cone z₂.space) (fun _ ↦ k₂) fun _ ↦ hk₂))
      (Emb.sum (Emb.refl _) (SCone.emb_cone_of_blocks
        (X := fun _ ↦ (wAt W Ys Ys.length).space) (fun _ ↦ k₁) fun _ ↦ hk₁))
  refine ⟨(flag z₁ z₂).set, (sum (om (cone z₁)) (cone (cone z₂))).set,
    (seq (Ys.length + 1)).set, fun i ↦ (seq i).set, precedes_of_cov hAB, precedes_of_cov hBC',
    rfl, rfl, fun i ↦ ?_⟩
  exact precedes_of_cov (hseq i i.2)

/-- **Examples from a certificate.** Terms passing the test give sets of reals `A p B p C` and
`A p A₁ p ⋯ p A_N p C` with `N` the length of the list. -/
theorem example_of_check (z₁ z₂ : Tm) (Ys : List Tm) (h : check z₁ z₂ Ys = true) :
    ∃ (A B C : Set ℝ) (As : Fin (Ys.length + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧
      ∀ i : Fin (Ys.length + 1), Precedes (As i.castSucc) (As i.succ) := by
  simp only [check, Bool.and_eq_true] at h
  exact example_of_chain z₁ z₂ (sum z₁ z₂) Ys (cov_first h.1) h.2.1 h.2.2

/-- The test with a general first step: the first point of the long chain is a point over `W`. -/
def checkGen (z₁ z₂ W : Tm) (Ys : List Tm) : Bool :=
  firstGenOk z₁ z₂ W && (chainOk z₁ z₂ W Ys && shortOk z₁ z₂)

/-- Examples from a certificate with a general first step. -/
theorem example_of_checkGen (z₁ z₂ W : Tm) (Ys : List Tm) (h : checkGen z₁ z₂ W Ys = true) :
    ∃ (A B C : Set ℝ) (As : Fin (Ys.length + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧
      ∀ i : Fin (Ys.length + 1), Precedes (As i.castSucc) (As i.succ) := by
  simp only [checkGen, Bool.and_eq_true] at h
  exact example_of_chain z₁ z₂ W Ys (cov_first_gen h.1) h.2.1 h.2.2

end Tm

end Funktor.Open.P58
