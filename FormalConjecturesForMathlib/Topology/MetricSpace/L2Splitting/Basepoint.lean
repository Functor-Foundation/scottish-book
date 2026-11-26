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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Approx

/-!
# Changing the base point of an `ℓ²`-splitting

An `ℓ²`-splitting `s` of `X` at `o` identifies `X` with the product of its two fibres through `o`.
The *parallel* splitting `s.rebase o'` at another point `o'` has as fibres through `o'` the sets
of points whose second, respectively first, `s`-coordinate is that of `o'` (A. Lytchak,
*A question of Ulam and a theorem of de Rham*, arXiv:2610.00200, 2026, Subsection 6.1, remark on
parallel fibres). Rebasing is an order isomorphism between the Boolean algebras of splittings of
a bounded space at `o` and at `o'`, and the first fibres of `s` and of `s.rebase o'` are isometric.
Splittings are also transported along isometries.

For a compact space we record the *type multiset* `typeMultiset X o ε`: the multiset of isometry
classes (points of the Gromov-Hausdorff space) of the first fibres of the atoms of squared
diameter at least `ε`. It does not depend on the base point and is invariant under isometries.

## Main definitions

* `Metric.L2Splitting.rebase`: the parallel splitting at another base point.
* `Metric.L2Splitting.map`: the splitting transported along an isometry.
* `Metric.L2Splitting.fibreType`: the isometry class of the first fibre.
* `Metric.L2Splitting.typeMultiset`: the multiset of isometry classes of the large atoms.

## Main statements

* `Metric.L2Splitting.rebaseOrderIso`, `Metric.L2Splitting.mapOrderIso`: order isomorphisms.
* `Metric.L2Splitting.typeMultiset_eq_of_orderIso`: an order isomorphism preserving fibre types
  preserves the type multisets.
* `Metric.L2Splitting.typeMultiset_rebase`: the type multiset does not depend on the base point.
* `Metric.L2Splitting.typeMultiset_map`: the type multiset is invariant under isometries.
-/

@[expose] public section

open Set

namespace Metric

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Isometric sets have the same diameter. -/
lemma diam_eq_of_isometryEquiv {s : Set X} {t : Set Y} (φ : s ≃ᵢ t) : diam s = diam t := by
  rw [← Subtype.range_coe (s := s), ← Subtype.range_coe (s := t), isometry_subtype_coe.diam_range,
    isometry_subtype_coe.diam_range, ← φ.diam_image univ, image_univ, φ.surjective.range_eq]

namespace L2Splitting

variable {o : X}

lemma point_eq_iff (s : L2Splitting X o) {x y z : X} :
    s.point x y = z ↔ s.fst z = s.fst x ∧ s.snd z = s.snd y := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, h2⟩
    exact s.ext_point (by simp [h1]) (by simp [h2])

lemma dist_point_sq (s : L2Splitting X o) (x y x' y' : X) :
    dist (s.point x y) (s.point x' y') ^ 2 =
      dist (s.fst x) (s.fst x') ^ 2 + dist (s.snd y) (s.snd y') ^ 2 := by
  rw [s.dist_sq]
  simp

/-! ### Rebasing -/

/-- The splitting at `o'` parallel to `s`: the first projection keeps the first coordinate and
replaces the second by that of `o'`. -/
noncomputable def rebase (s : L2Splitting X o) (o' : X) : L2Splitting X o' where
  fst x := s.point x o'
  snd x := s.point o' x
  dist_sq x y := by
    rw [s.dist_point_sq, s.dist_point_sq, s.dist_sq x y]
    simp
  fst_fst x := by rw [s.point_eq_iff]; simp
  snd_snd x := by rw [s.point_eq_iff]; simp
  fst_snd x := by rw [s.point_eq_iff]; simp
  snd_fst x := by rw [s.point_eq_iff]; simp
  exists_fst_snd x y := ⟨s.point x y, by rw [s.point_eq_iff]; simp, by rw [s.point_eq_iff]; simp⟩

@[simp] lemma rebase_fst (s : L2Splitting X o) (o' x : X) : (s.rebase o').fst x = s.point x o' :=
  rfl

@[simp] lemma rebase_snd (s : L2Splitting X o) (o' x : X) : (s.rebase o').snd x = s.point o' x :=
  rfl

lemma dist_rebase_fst (s : L2Splitting X o) (o' x y : X) :
    dist ((s.rebase o').fst x) ((s.rebase o').fst y) = dist (s.fst x) (s.fst y) := by
  have h := s.dist_point_sq x o' y o'
  rw [dist_self, zero_pow two_ne_zero, add_zero] at h
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- Rebasing twice returns the original splitting. -/
@[simp] lemma rebase_rebase (s : L2Splitting X o) (o' : X) : (s.rebase o').rebase o = s := by
  ext x
  simp only [rebase_fst]
  rw [L2Splitting.point_eq_iff]
  simp only [rebase_fst, rebase_snd]
  constructor
  · rw [s.point_eq_iff]; simp [s.fst_fst]
  · rw [s.point_eq_iff]; simp [s.snd_fst]

/-- The first fibres of `s.rebase o'` and of `s` are isometric through `s.fst`. -/
noncomputable def rebaseFibre (s : L2Splitting X o) (o' : X) :
    range (s.rebase o').fst ≃ᵢ range s.fst where
  toFun z := ⟨s.fst z, mem_range_self _⟩
  invFun w := ⟨(s.rebase o').fst w, mem_range_self _⟩
  left_inv := by
    rintro ⟨_, y, rfl⟩
    ext
    simp only [rebase_fst]
    rw [s.point_eq_iff]
    simp [s.fst_fst]
  right_inv := by
    rintro ⟨_, y, rfl⟩
    ext
    simp [s.fst_fst]
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    obtain ⟨_, x, rfl⟩ := z
    obtain ⟨_, y, rfl⟩ := w
    simp only [Subtype.dist_eq]
    rw [dist_rebase_fst]
    simp

section Bounded

variable [BoundedSpace X]

lemma fst_point_comm (s t : L2Splitting X o) (u v : X) :
    t.fst (s.point u v) = s.point (t.fst u) (t.fst v) := by
  symm
  rw [s.point_eq_iff, fst_comp_fst_comm' s t, ← fst_comp_snd_comm t s, ← fst_comp_snd_comm t s]
  simp [fst_comp_fst_comm' s t]

lemma snd_point_comm (s t : L2Splitting X o) (u v : X) :
    t.snd (s.point u v) = s.point (t.snd u) (t.snd v) :=
  fst_point_comm s tᶜ u v

lemma rebase_mono {s t : L2Splitting X o} (h : s ≤ t) (o' : X) : s.rebase o' ≤ t.rebase o' := by
  have hst : ∀ y, t.snd (s.fst y) = o := fun y ↦ (t.fst_eq_self_iff).mp (le_def.mp h y)
  rw [le_def]
  intro x
  simp only [rebase_fst]
  rw [t.point_eq_iff]
  refine ⟨rfl, ?_⟩
  rw [snd_point_comm, s.point_eq_iff]
  refine ⟨?_, rfl⟩
  rw [fst_comp_snd_comm s t, fst_comp_snd_comm s t, hst, hst]

/-- Rebasing is an order isomorphism of the Boolean algebras of splittings. -/
noncomputable def rebaseOrderIso (o o' : X) : L2Splitting X o ≃o L2Splitting X o' where
  toFun s := s.rebase o'
  invFun s := s.rebase o
  left_inv s := s.rebase_rebase o'
  right_inv s := s.rebase_rebase o
  map_rel_iff' := by
    intro s t
    refine ⟨fun h ↦ ?_, fun h ↦ rebase_mono h o'⟩
    simpa using rebase_mono h o

@[simp] lemma rebaseOrderIso_apply (o o' : X) (s : L2Splitting X o) :
    rebaseOrderIso o o' s = s.rebase o' := rfl

end Bounded

/-! ### Transport along isometries -/

/-- The splitting transported along an isometry `e` with `e o = o'`. -/
def map (s : L2Splitting X o) (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') : L2Splitting Y o' where
  fst y := e (s.fst (e.symm y))
  snd y := e (s.snd (e.symm y))
  dist_sq x y := by
    rw [e.dist_eq, e.dist_eq, ← s.dist_sq, e.symm.dist_eq]
  fst_fst x := by simp [s.fst_fst]
  snd_snd x := by simp [s.snd_snd]
  fst_snd x := by simp [s.fst_snd, h]
  snd_fst x := by simp [s.snd_fst, h]
  exists_fst_snd x y := ⟨e (s.point (e.symm x) (e.symm y)), by simp, by simp⟩

@[simp] lemma map_fst (s : L2Splitting X o) (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') (y : Y) :
    (s.map e h).fst y = e (s.fst (e.symm y)) := rfl

lemma symm_apply_of_apply_eq (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') : e.symm o' = o := by
  rw [← h, e.symm_apply_apply]

@[simp] lemma map_map_symm (s : L2Splitting X o) (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') :
    (s.map e h).map e.symm (symm_apply_of_apply_eq e h) = s := by
  ext x
  simp

lemma map_mono {s t : L2Splitting X o} (h : s ≤ t) (e : X ≃ᵢ Y) {o' : Y} (h' : e o = o') :
    s.map e h' ≤ t.map e h' := by
  rw [le_def]
  intro y
  simp [le_def.mp h]

/-- Transport along an isometry is an order isomorphism of the Boolean algebras of splittings. -/
def mapOrderIso (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') : L2Splitting X o ≃o L2Splitting Y o' where
  toFun s := s.map e h
  invFun s := s.map e.symm (symm_apply_of_apply_eq e h)
  left_inv s := s.map_map_symm e h
  right_inv s := by
    have := s.map_map_symm e.symm (symm_apply_of_apply_eq e h)
    simpa using this
  map_rel_iff' := by
    intro s t
    refine ⟨fun hst ↦ ?_, fun hst ↦ map_mono hst e h⟩
    simpa using map_mono hst e.symm (symm_apply_of_apply_eq e h)

@[simp] lemma mapOrderIso_apply (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') (s : L2Splitting X o) :
    mapOrderIso e h s = s.map e h := rfl

/-- The first fibres of `s.map e h` and of `s` are isometric through `e.symm`. -/
def mapFibre (s : L2Splitting X o) (e : X ≃ᵢ Y) {o' : Y} (h : e o = o') :
    range (s.map e h).fst ≃ᵢ range s.fst where
  toFun z := ⟨e.symm z, by obtain ⟨_, y, rfl⟩ := z; simp⟩
  invFun w := ⟨e w, by obtain ⟨_, x, rfl⟩ := w; exact ⟨e x, by simp⟩⟩
  left_inv z := by ext; simp
  right_inv w := by ext; simp
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    simp only [Subtype.dist_eq]
    exact e.symm.dist_eq _ _

/-! ### Type multisets -/

section Compact

variable [CompactSpace X] [CompactSpace Y]

/-- The isometry class of the first fibre, as a point of the Gromov-Hausdorff space. -/
noncomputable def fibreType (r : L2Splitting X o) : GromovHausdorff.GHSpace :=
  GromovHausdorff.toGHSpace (range r.fst)

/-- The multiset of isometry classes of the first fibres of the atoms of squared diameter at
least `ε`. -/
noncomputable def typeMultiset (X : Type*) [MetricSpace X] [CompactSpace X] (o : X) (ε : ℝ) :
    Multiset GromovHausdorff.GHSpace :=
  (largeAtoms ε : Finset (L2Splitting X o)).val.map fibreType

variable {o' : Y}

omit [CompactSpace X] [CompactSpace Y] in
/-- Splittings with isometric first fibres have the same squared diameter and fibre type. -/
lemma diamSq_eq_of_fibre {r : L2Splitting X o} {r' : L2Splitting Y o'}
    (φ : range r.fst ≃ᵢ range r'.fst) : r.diamSq = r'.diamSq := by
  rw [diamSq, diamSq, diam_eq_of_isometryEquiv φ]

lemma fibreType_eq_of_fibre {r : L2Splitting X o} {r' : L2Splitting Y o'}
    (φ : range r.fst ≃ᵢ range r'.fst) : r.fibreType = r'.fibreType :=
  GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨φ⟩

/-- An order isomorphism between the Boolean algebras of splittings which preserves squared
diameters and fibre types preserves the type multisets. -/
theorem typeMultiset_eq_of_orderIso (f : L2Splitting X o ≃o L2Splitting Y o')
    (hD : ∀ a, (f a).diamSq = a.diamSq) (hT : ∀ a, (f a).fibreType = a.fibreType) (ε : ℝ) :
    typeMultiset Y o' ε = typeMultiset X o ε := by
  classical
  have hmap : (largeAtoms ε : Finset (L2Splitting Y o')) =
      (largeAtoms ε : Finset (L2Splitting X o)).map f.toEquiv.toEmbedding := by
    by_cases hε : 0 < ε
    · ext b
      rw [Finset.mem_map, mem_largeAtoms hε]
      constructor
      · rintro ⟨hb, hbε⟩
        refine ⟨f.symm b, ?_, by simp⟩
        rw [mem_largeAtoms hε, ← f.isAtom_iff, ← hD]
        simpa using ⟨hb, hbε⟩
      · rintro ⟨a, ha, rfl⟩
        rw [mem_largeAtoms hε] at ha
        change IsAtom (f a) ∧ ε ≤ (f a).diamSq
        rw [f.isAtom_iff, hD]
        exact ha
    · simp [largeAtoms, hε]
  rw [typeMultiset, typeMultiset, hmap, Finset.map_val, Multiset.map_map]
  congr 1
  funext a
  exact hT a

/-- The type multiset does not depend on the base point. -/
theorem typeMultiset_rebase (o o' : X) (ε : ℝ) : typeMultiset X o' ε = typeMultiset X o ε :=
  typeMultiset_eq_of_orderIso (rebaseOrderIso o o')
    (fun s ↦ diamSq_eq_of_fibre (s.rebaseFibre o'))
    (fun s ↦ fibreType_eq_of_fibre (s.rebaseFibre o')) ε

/-- The type multiset is invariant under isometries. -/
theorem typeMultiset_map (e : X ≃ᵢ Y) (o : X) (ε : ℝ) :
    typeMultiset Y (e o) ε = typeMultiset X o ε :=
  typeMultiset_eq_of_orderIso (mapOrderIso e rfl)
    (fun s ↦ diamSq_eq_of_fibre (s.mapFibre e rfl))
    (fun s ↦ fibreType_eq_of_fibre (s.mapFibre e rfl)) ε

end Compact

end L2Splitting

end Metric
