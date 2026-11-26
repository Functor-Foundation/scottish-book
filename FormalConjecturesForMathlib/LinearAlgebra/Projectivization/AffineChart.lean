/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.Set.Card

/-!
# Projective equivalence of subsets of a vector space

We embed a vector space `V` over a field `K` into the projective space `ℙ K (V × K)` by
`v ↦ [v : 1]` (`Projectivization.affineEmbedding`), and call two subsets `s t : Set V`
*projectively equivalent* if some element of the general linear group of `V × K` (that is, a
projective transformation of `ℙ K (V × K)`) maps the image of `s` onto the image of `t`.
This is the classical notion of projective equivalence of figures in affine space: the
transformation is required to send every point of `s` to a finite point, and the image of
`s` to be exactly `t`.

## Main definitions

* `Projectivization.affineEmbedding K v`: the point `[v : 1]` of `ℙ K (V × K)`.
* `Set.ProjectivelyEquivalent K s t`: `s` and `t` are projectively equivalent.

## Main results

* `Set.ProjectivelyEquivalent.refl`, `.symm`, `.trans`: it is an equivalence relation.
* `Set.ProjectivelyEquivalent.image_affineEquiv`: affinely equivalent sets are projectively
  equivalent.
* `Set.ProjectivelyEquivalent.encard_eq`: projectively equivalent sets have the same
  cardinality.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization Pointwise

variable (K : Type*) {V : Type*} [Field K] [AddCommGroup V] [Module K V]

namespace Projectivization

/-- The standard affine chart: the point `[v : 1]` of `ℙ K (V × K)`. -/
def affineEmbedding (v : V) : ℙ K (V × K) :=
  mk K (v, 1) (by simp)

variable {K}

theorem affineEmbedding_injective : Function.Injective (affineEmbedding K (V := V)) := by
  intro v w h
  rw [affineEmbedding, affineEmbedding, mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h2 : a * 1 = 1 := congrArg Prod.snd ha
  have h1 : a • w = v := congrArg Prod.fst ha
  rw [mul_one] at h2
  rwa [h2, one_smul, eq_comm] at h1

end Projectivization

open Projectivization

/-- Two subsets of `V` are *projectively equivalent* if a projective transformation of
`ℙ K (V × K)` maps the image of `s` under the affine chart onto the image of `t`. -/
def Set.ProjectivelyEquivalent (s t : Set V) : Prop :=
  ∃ g : LinearMap.GeneralLinearGroup K (V × K),
    g • (affineEmbedding K '' s) = affineEmbedding K '' t

namespace Set.ProjectivelyEquivalent

variable {K}

@[refl]
theorem refl (s : Set V) : Set.ProjectivelyEquivalent K s s :=
  ⟨1, one_smul _ _⟩

@[symm]
theorem symm {s t : Set V} (h : Set.ProjectivelyEquivalent K s t) :
    Set.ProjectivelyEquivalent K t s := by
  obtain ⟨g, hg⟩ := h
  exact ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩

@[trans]
theorem trans {s t u : Set V} (h₁ : Set.ProjectivelyEquivalent K s t)
    (h₂ : Set.ProjectivelyEquivalent K t u) : Set.ProjectivelyEquivalent K s u := by
  obtain ⟨g, hg⟩ := h₁
  obtain ⟨g', hg'⟩ := h₂
  exact ⟨g' * g, by rw [mul_smul, hg, hg']⟩

theorem equivalence : Equivalence (Set.ProjectivelyEquivalent (V := V) K) :=
  ⟨refl, symm, trans⟩

/-- Projectively equivalent sets have the same cardinality. -/
theorem encard_eq {s t : Set V} (h : Set.ProjectivelyEquivalent K s t) :
    s.encard = t.encard := by
  obtain ⟨g, hg⟩ := h
  have e1 := (MulAction.injective g).encard_image (affineEmbedding K '' s)
  rw [Set.image_smul, hg] at e1
  rw [← (affineEmbedding_injective (K := K)).encard_image s,
    ← (affineEmbedding_injective (K := K)).encard_image t,
    e1]

/-- The projective transformation `[v : t] ↦ [L v + t • c : t]` of `ℙ K (V × K)`. -/
def affineGL (L : V ≃ₗ[K] V) (c : V) : LinearMap.GeneralLinearGroup K (V × K) :=
  LinearMap.GeneralLinearGroup.ofLinearEquiv
    { toFun := fun p ↦ (L p.1 + p.2 • c, p.2)
      invFun := fun p ↦ (L.symm (p.1 - p.2 • c), p.2)
      map_add' := fun p q ↦ by
        simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul, Prod.mk_add_mk]
        abel_nf
      map_smul' := fun a p ↦ by
        simp [smul_add, mul_smul]
      left_inv := fun p ↦ by simp
      right_inv := fun p ↦ by simp }

theorem affineGL_smul_affineEmbedding (L : V ≃ₗ[K] V) (c v : V) :
    affineGL L c • affineEmbedding K v = affineEmbedding K (L v + c) := by
  rw [Projectivization.generalLinearGroup_smul_def, affineEmbedding, map_mk]
  simp [affineGL, affineEmbedding]

/-- Affinely equivalent sets are projectively equivalent. -/
theorem image_affineEquiv (f : V ≃ᵃ[K] V) (s : Set V) :
    Set.ProjectivelyEquivalent K s (f '' s) := by
  refine ⟨affineGL f.linear (f 0), ?_⟩
  rw [← Set.image_smul, Set.image_image, Set.image_image]
  refine Set.image_congr fun v _ ↦ ?_
  rw [affineGL_smul_affineEmbedding]
  congr 1
  have := f.toAffineMap.linearMap_vsub v 0
  simp only [vsub_eq_sub, sub_zero] at this
  rw [show f.linear v = f.toAffineMap.linear v from rfl, this]
  exact sub_add_cancel (f v) (f 0)

/-- Sanity check: a point is not projectively equivalent to a two-point set. -/
theorem not_singleton_pair {v w : V} (hvw : v ≠ w) :
    ¬ Set.ProjectivelyEquivalent K {v} {v, w} := by
  intro h
  have := h.encard_eq
  rw [Set.encard_singleton, Set.encard_pair hvw] at this
  exact absurd this (by decide)

end Set.ProjectivelyEquivalent
