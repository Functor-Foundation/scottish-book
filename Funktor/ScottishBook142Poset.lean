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
import Funktor.ScottishBook142
import FormalConjecturesForMathlib.Order.UpperLower.Aut

/-!
# Scottish Book Problem 142, Birkhoff's commentary: automorphism groups of posets

Proof of `ScottishBook142.scottish_book_142.variants.poset`: every group is the automorphism group
of a poset `P` and of the distributive lattice `LowerSet P`.

1. From a relation `X ⊆ Z²` to a poset (our construction): `Q X` has a point `a z` for each
   `z : Z` and, for each pair `p = (z, w) ∈ X`, a source marker `c p` above `a z` and an edge `d p`
   above `c p`, `a z` and `a w`. Points are the minimal elements, edges the maximal non-minimal
   ones, source markers the rest, so an order automorphism permutes each kind; the points under
   an edge are its two ends, and the point under its source marker is the first end. Hence order
   automorphisms of `Q X` are exactly the maps induced by `autRel X` (`autRelEquiv`).
2. From a poset to its lattice of down-sets: an order automorphism of `LowerSet P` preserves
   suprema, hence the completely join-irreducible elements, which are the principal down-sets
   `Iic p`; so it is induced by an order automorphism of `P` (`LowerSet.mapMulEquiv`, library
   module `FormalConjecturesForMathlib.Order.UpperLower.Aut`).
With the relation of `Funktor.ScottishBook142` this proves the variant.
-/

open ScottishBook142

universe u

namespace Funktor.ScottishBook142Poset

variable {Z : Type u} (X : Set (Z × Z))

/-- Points, source markers and edges. -/
inductive Q : Type u
  | a : Z → Q
  | c : X → Q
  | d : X → Q

variable {X}

/-- The order. -/
def le : Q X → Q X → Prop
  | .a z, .a w => z = w
  | .a z, .c p => z = p.1.1
  | .a z, .d p => z = p.1.1 ∨ z = p.1.2
  | .c p, .c q => p = q
  | .c p, .d q => p = q
  | .d p, .d q => p = q
  | _, _ => False

instance : PartialOrder (Q X) where
  le := le
  le_refl x := by cases x <;> simp [le]
  le_trans x y z := by
    cases x <;> cases y <;> cases z <;> simp only [le, imp_false, IsEmpty.forall_iff] <;> grind
  le_antisymm x y := by
    cases x <;> cases y <;> simp only [le] <;> grind

@[simp] lemma a_le_a {z w : Z} : (Q.a z : Q X) ≤ .a w ↔ z = w := Iff.rfl
@[simp] lemma a_le_c {z : Z} {p : X} : (Q.a z : Q X) ≤ .c p ↔ z = p.1.1 := Iff.rfl
@[simp] lemma a_le_d {z : Z} {p : X} : (Q.a z : Q X) ≤ .d p ↔ z = p.1.1 ∨ z = p.1.2 := Iff.rfl
@[simp] lemma c_le_c {p q : X} : (Q.c p : Q X) ≤ .c q ↔ p = q := Iff.rfl
@[simp] lemma c_le_d {p q : X} : (Q.c p : Q X) ≤ .d q ↔ p = q := Iff.rfl
@[simp] lemma d_le_d {p q : X} : (Q.d p : Q X) ≤ .d q ↔ p = q := Iff.rfl
@[simp] lemma not_c_le_a {p : X} {z : Z} : ¬ (Q.c p : Q X) ≤ .a z := id
@[simp] lemma not_d_le_a {p : X} {z : Z} : ¬ (Q.d p : Q X) ≤ .a z := id
@[simp] lemma not_d_le_c {p q : X} : ¬ (Q.d p : Q X) ≤ .c q := id

lemma isMin_iff_eq_a (x : Q X) : IsMin x ↔ ∃ z, x = .a z := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases x with
    | a z => exact ⟨z, rfl⟩
    | c p => exact absurd (h (show Q.a p.1.1 ≤ .c p from rfl)) (by simp)
    | d p => exact absurd (h (show Q.a p.1.1 ≤ .d p from Or.inl rfl)) (by simp)
  · rintro ⟨z, rfl⟩ y hy
    cases y <;> simp_all

lemma isMax_not_isMin_iff_eq_d (x : Q X) : IsMax x ∧ ¬ IsMin x ↔ ∃ p, x = .d p := by
  rw [isMin_iff_eq_a]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, ?_⟩
  · cases x with
    | a z => exact absurd ⟨z, rfl⟩ h'
    | c p => exact absurd (h (show Q.c p ≤ .d p from rfl)) (by simp)
    | d p => exact ⟨p, rfl⟩
  · rintro ⟨p, rfl⟩
    refine ⟨fun y hy ↦ ?_, by simp⟩
    cases y <;> simp_all

lemma isMid_iff_eq_c (x : Q X) : ¬ IsMax x ∧ ¬ IsMin x ↔ ∃ p, x = .c p := by
  rw [isMin_iff_eq_a]
  refine ⟨fun ⟨h, h'⟩ ↦ ?_, ?_⟩
  · cases x with
    | a z => exact absurd ⟨z, rfl⟩ h'
    | c p => exact ⟨p, rfl⟩
    | d p => exact absurd (fun y hy ↦ by cases y <;> simp_all) h
  · rintro ⟨p, rfl⟩
    exact ⟨fun h ↦ by simpa using h (show Q.c p ≤ .d p from rfl), by simp⟩

/-- The pair map on `X` induced by an automorphism of `X`. -/
def mapX (f : autRel X) (p : X) : X :=
  ⟨((f : Equiv.Perm Z) p.1.1, (f : Equiv.Perm Z) p.1.2), (f.2 p.1).mpr p.2⟩

/-- The map of `Q X` induced by an automorphism of `X`. -/
def qmap (f : autRel X) : Q X → Q X
  | .a z => .a ((f : Equiv.Perm Z) z)
  | .c p => .c (mapX f p)
  | .d p => .d (mapX f p)

lemma mapX_mul (f g : autRel X) (p : X) : mapX (f * g) p = mapX f (mapX g p) := rfl

lemma mapX_one (p : X) : mapX (1 : autRel X) p = p := rfl

lemma qmap_mul (f g : autRel X) (x : Q X) : qmap (f * g) x = qmap f (qmap g x) := by
  cases x <;> rfl

lemma qmap_one (x : Q X) : qmap (1 : autRel X) x = x := by
  cases x <;> rfl

lemma mapX_inj (f : autRel X) {p q : X} : mapX f p = mapX f q ↔ p = q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simp only [mapX, Subtype.mk.injEq, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  exact Subtype.ext (Prod.ext h.1 h.2)

lemma qmap_le (f : autRel X) (x y : Q X) : qmap f x ≤ qmap f y ↔ x ≤ y := by
  cases x <;> cases y <;> simp only [qmap, a_le_a, a_le_c, a_le_d, c_le_c, c_le_d, d_le_d,
    not_c_le_a, not_d_le_a, not_d_le_c, EmbeddingLike.apply_eq_iff_eq, mapX_inj] <;> simp [mapX]

/-- The order isomorphism induced by an automorphism of `X`. -/
def qiso (f : autRel X) : Q X ≃o Q X where
  toFun := qmap f
  invFun := qmap f⁻¹
  left_inv x := by rw [← qmap_mul, inv_mul_cancel, qmap_one]
  right_inv x := by rw [← qmap_mul, mul_inv_cancel, qmap_one]
  map_rel_iff' := qmap_le f _ _

/-- `autRel X` acts on `Q X` by order automorphisms. -/
def qhom : autRel X →* (Q X ≃o Q X) where
  toFun := qiso
  map_one' := RelIso.ext qmap_one
  map_mul' f g := RelIso.ext (qmap_mul f g)

lemma qhom_injective : Function.Injective (qhom (X := X)) := by
  refine (injective_iff_map_eq_one _).mpr fun f hf ↦ Subtype.ext (Equiv.ext fun z ↦ ?_)
  have := congrArg (fun φ : Q X ≃o Q X ↦ φ (.a z)) hf
  simpa [qhom, qiso, qmap] using this

section Surj

variable (φ : Q X ≃o Q X)

lemma maps_a (z : Z) : ∃ w, φ (.a z) = .a w :=
  (isMin_iff_eq_a _).mp (φ.isMin_apply.mpr ((isMin_iff_eq_a _).mpr ⟨z, rfl⟩))

lemma maps_d (p : X) : ∃ q, φ (.d p) = .d q :=
  (isMax_not_isMin_iff_eq_d _).mp <| by
    rw [φ.isMax_apply, φ.isMin_apply]
    exact (isMax_not_isMin_iff_eq_d _).mpr ⟨p, rfl⟩

lemma maps_c (p : X) : ∃ q, φ (.c p) = .c q :=
  (isMid_iff_eq_c _).mp <| by
    rw [φ.isMax_apply, φ.isMin_apply]
    exact (isMid_iff_eq_c _).mpr ⟨p, rfl⟩

lemma qhom_surjective : Function.Surjective (qhom (X := X)) := by
  intro φ
  choose fa hfa using maps_a φ
  choose ga hga using maps_a φ.symm
  choose fd hfd using maps_d φ
  choose fc hfc using maps_c φ
  have hfg : ∀ z, fa (ga z) = z := fun z ↦ by
    have := congrArg φ (hga z)
    rwa [φ.apply_symm_apply, hfa, Q.a.injEq, eq_comm] at this
  have hfinj : Function.Injective fa := fun z w h ↦ by
    have := congrArg φ.symm ((hfa z).trans ((congrArg Q.a h).trans (hfa w).symm))
    simpa using this
  let f : Equiv.Perm Z := Equiv.ofBijective fa ⟨hfinj, fun z ↦ ⟨ga z, hfg z⟩⟩
  -- the key: `a (fa w) ≤ φ x ↔ a w ≤ x`
  have hkey : ∀ w x, (Q.a (fa w) : Q X) ≤ φ x ↔ Q.a w ≤ x := fun w x ↦ by
    rw [← hfa, φ.le_iff_le]
  have hcd : ∀ p, fc p = fd p := fun p ↦ by
    simpa [hfc, hfd] using φ.le_iff_le.mpr (show Q.c p ≤ .d p from rfl)
  have hd : ∀ p : X, (fd p).1 = (fa p.1.1, fa p.1.2) := fun p ↦ by
    have h1 : (fd p).1.1 = fa p.1.1 := by
      have := (hkey p.1.1 (.c p)).mpr rfl
      rw [hfc, hcd] at this
      exact this.symm
    have h2 := fun w ↦ (hkey w (.d p))
    simp only [hfd, a_le_d] at h2
    obtain ⟨w, hw⟩ : ∃ w, fa w = (fd p).1.2 := ⟨ga _, hfg _⟩
    have h3 := (h2 w).mp (Or.inr hw)
    have h4 := (h2 p.1.2).mpr (Or.inr rfl)
    refine Prod.ext h1 ?_
    rcases h3 with rfl | rfl
    · rcases h4 with h4 | h4
      · rw [← hw, ← h1, h4]
      · exact h4.symm
    · exact hw.symm
  have hf : f ∈ autRel X := by
    intro p
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hmax : IsMax (φ.symm (.d ⟨_, hp⟩)) ∧ ¬ IsMin (φ.symm (.d ⟨_, hp⟩)) := by
        rw [φ.symm.isMax_apply, φ.symm.isMin_apply]
        exact (isMax_not_isMin_iff_eq_d _).mpr ⟨_, rfl⟩
      obtain ⟨p', hp'⟩ := (isMax_not_isMin_iff_eq_d _).mp hmax
      have := congrArg φ hp'
      rw [φ.apply_symm_apply, hfd, Q.d.injEq] at this
      have h := congrArg Subtype.val this
      rw [hd] at h
      simp only [Prod.mk.injEq] at h
      have e1 : p'.1.1 = p.1 := hfinj h.1.symm
      have e2 : p'.1.2 = p.2 := hfinj h.2.symm
      have : p'.1 = p := Prod.ext e1 e2
      exact this ▸ p'.2
    · have := (fd ⟨p, hp⟩).2
      rw [hd] at this
      exact this
  refine ⟨⟨f, hf⟩, RelIso.ext fun x ↦ ?_⟩
  cases x with
  | a z => exact (hfa z).symm
  | c p =>
    change Q.c (mapX ⟨f, hf⟩ p) = φ (.c p)
    rw [hfc, hcd]
    exact congrArg Q.c (Subtype.ext (hd p).symm)
  | d p =>
    change Q.d (mapX ⟨f, hf⟩ p) = φ (.d p)
    rw [hfd]
    exact congrArg Q.d (Subtype.ext (hd p).symm)

end Surj

/-- Every automorphism group of a binary relation is the automorphism group of a poset. -/
noncomputable def autRelEquiv : autRel X ≃* (Q X ≃o Q X) :=
  MulEquiv.ofBijective qhom ⟨qhom_injective, qhom_surjective⟩

theorem scottish_book_142_poset : type_of% ScottishBook142.scottish_book_142.variants.poset := by
  intro G _
  let e : G ≃* autRel (ScottishBook142.X G) :=
    MulEquiv.ofBijective ScottishBook142.hom
      ⟨ScottishBook142.hom_injective, ScottishBook142.hom_surjective⟩
  exact ⟨Q (ScottishBook142.X G), inferInstance, ⟨e.trans autRelEquiv⟩,
    ⟨(e.trans autRelEquiv).trans LowerSet.mapMulEquiv⟩⟩

end Funktor.ScottishBook142Poset
