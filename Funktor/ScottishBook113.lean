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
import FormalConjectures.ScottishBook.«113»

/-!
# Scottish Book Problem 113: automorphisms of the composition semigroup `C(ℝ, ℝ)`

Proof of `ScottishBook113.scottish_book_113`. The constant maps are exactly the left zeros of
composition (`k ∘ g = k` for all `g`), and a bijection `F` preserving composition maps left zeros
to left zeros in both directions. So `F (const x) = const (h x)` for a bijection `h` of `ℝ`.
Composing `F f` with `F (const x)` gives `F f (h x) = h (f x)`, that is `F f = h ∘ f ∘ h⁻¹`.
Continuity of `F` gives continuity of `h` (`h x` is `F (const x)` evaluated at `0`), and a
continuous bijection of `ℝ` is strictly monotone, so its inverse is continuous as well.

`variants.no_continuity` drops the continuity of `F`: `F.symm g` fixes `x` exactly when `g` fixes
`h x`, so the preimages under `h` of `Iic a` and `Ici a` are fixed-point sets of the continuous
maps `F.symm (min · a)` and `F.symm (max · a)`, hence closed. `variants.literal` (the printed
question, `h` increasing, is false) uses conjugation by `x ↦ -x`.
-/

namespace Funktor.ScottishBook113

open ContinuousMap Set

/-- The inverse of a continuous bijection of `ℝ` is continuous. -/
lemma continuous_symm_of_bijective {h : ℝ → ℝ} (hc : Continuous h) (hb : Function.Bijective h) :
    Continuous (Equiv.ofBijective h hb).symm := by
  set e := Equiv.ofBijective h hb
  have he : ∀ y, h (e.symm y) = y := e.apply_symm_apply
  rcases hc.strictMono_of_inj hb.1 with hm | ha
  · refine Monotone.continuous_of_surjective (fun y₁ y₂ hy ↦ ?_) e.symm.surjective
    rw [← hm.le_iff_le, he, he]
    exact hy
  · have hmono : Monotone fun y ↦ -(e.symm y) := fun y₁ y₂ hy ↦ by
      rw [neg_le_neg_iff, ← ha.le_iff_ge, he, he]
      exact hy
    have hs : Function.Surjective fun y ↦ -(e.symm y) := fun x ↦
      ⟨h (-x), by
        show -(e.symm (e (-x))) = x
        rw [e.symm_apply_apply, neg_neg]⟩
    exact (hmono.continuous_of_surjective hs).neg.congr fun y ↦ neg_neg _

/-- A continuous bijection of `ℝ` as a homeomorphism. -/
noncomputable def homeoOfBijective {h : ℝ → ℝ} (hc : Continuous h) (hb : Function.Bijective h) :
    ℝ ≃ₜ ℝ where
  toEquiv := Equiv.ofBijective h hb
  continuous_toFun := hc
  continuous_invFun := continuous_symm_of_bijective hc hb

/-- A left zero of composition is a constant map. -/
lemma eq_const_of_comp_eq {k : C(ℝ, ℝ)} (hk : ∀ g : C(ℝ, ℝ), k.comp g = k) :
    k = const ℝ (k 0) := by
  ext y
  have := DFunLike.congr_fun (hk (const ℝ 0)) y
  simpa using this.symm

section

variable (F : C(ℝ, ℝ) ≃ C(ℝ, ℝ)) (hcomp : ∀ f g : C(ℝ, ℝ), F (f.comp g) = (F f).comp (F g))
include hcomp

lemma F_const (x : ℝ) : F (const ℝ x) = const ℝ (F (const ℝ x) 0) := by
  refine eq_const_of_comp_eq fun g ↦ ?_
  rw [← F.apply_symm_apply g, ← hcomp, const_comp]

lemma F_apply (f : C(ℝ, ℝ)) (x : ℝ) : F f (F (const ℝ x) 0) = F (const ℝ (f x)) 0 := by
  have := DFunLike.congr_fun (hcomp f (const ℝ x)) 0
  rw [comp_const] at this
  rw [this, comp_apply]

lemma bijective_eval : Function.Bijective fun x ↦ F (const ℝ x) 0 := by
  constructor
  · intro x y hxy
    have h1 : F (const ℝ x) = F (const ℝ y) := by
      rw [F_const F hcomp x, F_const F hcomp y]
      exact congrArg _ hxy
    simpa using DFunLike.congr_fun (F.injective h1) 0
  · intro y
    set k := F.symm (const ℝ y)
    have hk : ∀ g : C(ℝ, ℝ), k.comp g = k := by
      intro g
      apply F.injective
      rw [hcomp, F.apply_symm_apply, const_comp]
    refine ⟨k 0, ?_⟩
    have : F (const ℝ (k 0)) = const ℝ y := by
      rw [← eq_const_of_comp_eq hk, F.apply_symm_apply]
    simp only [this, const_apply]

end

theorem scottish_book_113 : type_of% ScottishBook113.scottish_book_113 := by
  intro F hF hcomp
  have hc : Continuous fun x ↦ F (const ℝ x) 0 :=
    (continuous_eval_const 0).comp (hF.comp continuous_const')
  let H := homeoOfBijective hc (bijective_eval F hcomp)
  refine ⟨H, fun f ↦ ?_⟩
  ext y
  have hy : F (const ℝ (H.symm y)) 0 = y := H.apply_symm_apply y
  simp only [comp_apply, ContinuousMap.coe_coe]
  conv_lhs => rw [← hy]
  rw [F_apply F hcomp]
  rfl

/-- Conjugation by a homeomorphism, as a bijection of `C(ℝ, ℝ)`. -/
def conj (h : ℝ ≃ₜ ℝ) : C(ℝ, ℝ) ≃ C(ℝ, ℝ) where
  toFun f := ((h : C(ℝ, ℝ)).comp f).comp (h.symm : C(ℝ, ℝ))
  invFun f := ((h.symm : C(ℝ, ℝ)).comp f).comp (h : C(ℝ, ℝ))
  left_inv f := by ext x; simp
  right_inv f := by ext x; simp

lemma continuous_conj (h : ℝ ≃ₜ ℝ) : Continuous (conj h) :=
  (continuous_precomp _).comp (continuous_postcomp _)

lemma conj_comp (h : ℝ ≃ₜ ℝ) (f g : C(ℝ, ℝ)) :
    conj h (f.comp g) = (conj h f).comp (conj h g) := by
  ext x; simp [conj]

/-- Non-vacuity: a continuous composition automorphism different from the identity. -/
example : ∃ F : C(ℝ, ℝ) ≃ C(ℝ, ℝ), Continuous F ∧
    (∀ f g : C(ℝ, ℝ), F (f.comp g) = (F f).comp (F g)) ∧ F ≠ Equiv.refl _ := by
  refine ⟨conj (Homeomorph.neg ℝ), continuous_conj _, conj_comp _, fun h ↦ ?_⟩
  have := DFunLike.congr_fun (congrArg (fun F ↦ F (const ℝ 1)) h) 0
  norm_num [conj] at this

/-- The printed question, with `h` increasing, is false: conjugation by `x ↦ -x`. -/
theorem scottish_book_113_literal :
    type_of% ScottishBook113.scottish_book_113.variants.literal := by
  intro H
  obtain ⟨h, hm, hh⟩ := H (conj (Homeomorph.neg ℝ)) (continuous_conj _) (conj_comp _)
  have key : ∀ x, h x = -x := fun x ↦ by
    simpa [conj] using (DFunLike.congr_fun (hh (const ℝ x)) 0).symm
  have := hm (show (0 : ℝ) < 1 by norm_num)
  rw [key, key] at this
  norm_num at this

/-- Scottish Book 113 without the continuity of `F`. -/
theorem scottish_book_113_no_continuity :
    type_of% ScottishBook113.scottish_book_113.variants.no_continuity := by
  intro F hcomp
  have hb := bijective_eval F hcomp
  -- `F.symm g` fixes `x` iff `g` fixes `F (const x) 0`
  have hfix (g : C(ℝ, ℝ)) (x : ℝ) :
      F.symm g x = x ↔ g (F (const ℝ x) 0) = F (const ℝ x) 0 := by
    have := F_apply F hcomp (F.symm g) x
    rw [F.apply_symm_apply] at this
    rw [this]
    exact (hb.1.eq_iff (a := F.symm g x) (b := x)).symm
  have hc : Continuous fun x ↦ F (const ℝ x) 0 := by
    rw [OrderTopology.continuous_iff]
    intro a
    constructor
    · have : (fun x ↦ F (const ℝ x) 0) ⁻¹' Ioi a =
          {x | F.symm ⟨fun t ↦ min t a, by fun_prop⟩ x = x}ᶜ := by
        ext x
        simp [hfix]
      rw [this]
      exact (isClosed_eq (F.symm _).continuous continuous_id).isOpen_compl
    · have : (fun x ↦ F (const ℝ x) 0) ⁻¹' Iio a =
          {x | F.symm ⟨fun t ↦ max t a, by fun_prop⟩ x = x}ᶜ := by
        ext x
        simp [hfix]
      rw [this]
      exact (isClosed_eq (F.symm _).continuous continuous_id).isOpen_compl
  let H := homeoOfBijective hc hb
  refine ⟨H, fun f ↦ ?_⟩
  ext y
  have hy : F (const ℝ (H.symm y)) 0 = y := H.apply_symm_apply y
  simp only [comp_apply, ContinuousMap.coe_coe]
  conv_lhs => rw [← hy]
  rw [F_apply F hcomp]
  rfl

end Funktor.ScottishBook113
