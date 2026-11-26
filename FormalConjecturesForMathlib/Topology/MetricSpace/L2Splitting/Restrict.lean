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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Basepoint

/-!
# Splittings below a splitting and splittings of its fibre

Let `p` be an `ℓ²`-splitting of a bounded metric space `X` at `o` and let `F = range p.fst` be its
first fibre, pointed at `o`. The splittings of `X` below `p` are exactly the splittings of `F`,
extended by the identity on the second factor of `p`: `Metric.L2Splitting.restrictOrderIso`
is an order isomorphism between `Set.Iic p` and the splittings of `F`, and the restriction of `r`
has the same first fibre as `r`.

For a compact space this gives the additivity of the type multiset (the multiset of isometry
classes of the fibres of the atoms of squared diameter at least `ε`): every atom lies below `p`
or below `pᶜ`, so the type multiset of `X` is the sum of those of the two fibres of `p`. For a
product `A × B` with the `ℓ²` metric the type multiset at `(a, b)` is the sum of those of `A`
at `a` and of `B` at `b`. This is the finite form of the uniqueness of the de Rham decomposition
used in the proof of Theorem A of A. Lytchak, *A question of Ulam and a theorem of de Rham*
(arXiv:2610.00200, 2026), Section 7.

## Main definitions

* `Metric.L2Splitting.restrict`: the restriction of a splitting `r ≤ p` to the fibre of `p`.
* `Metric.L2Splitting.extend`: the extension of a splitting of the fibre of `p` to `X`.
* `Metric.L2Splitting.restrictOrderIso`: `Set.Iic p ≃o L2Splitting (range p.fst) _`.

## Main statements

* `Metric.L2Splitting.isAtom_extend_iff`, `Metric.L2Splitting.diamSq_extend`,
  `Metric.L2Splitting.fibreType_extend`: extending a splitting of the fibre of `p` preserves being
  an atom, the squared diameter and the fibre type.
* `Metric.L2Splitting.filter_largeAtoms_le_eq_map`: the large atoms below `p` are the extensions
  of the large atoms of the fibre of `p`; hence `Metric.L2Splitting.typeMultiset_fibre`.
* `Metric.L2Splitting.typeMultiset_eq_add`: additivity of the type multiset along a splitting.
* `Metric.L2Splitting.typeMultiset_prod`: the type multiset of `A × B` with the `ℓ²` metric is the
  sum of the type multisets of `A` and `B`.
-/

@[expose] public section

open Set

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] {o : X}

/-- The base point of the first fibre. -/
def fibreBase (p : L2Splitting X o) : range p.fst := ⟨o, o, p.fst_base⟩

@[simp] lemma coe_fibreBase (p : L2Splitting X o) : (p.fibreBase : X) = o := rfl

lemma fst_of_mem {p : L2Splitting X o} {x : X} (hx : x ∈ range p.fst) : p.fst x = x := by
  obtain ⟨y, rfl⟩ := hx
  exact p.fst_fst y

/-- The projection to the first fibre as a map to the subtype. -/
def toFibre (p : L2Splitting X o) (x : X) : range p.fst := ⟨p.fst x, mem_range_self x⟩

@[simp] lemma coe_toFibre (p : L2Splitting X o) (x : X) : (p.toFibre x : X) = p.fst x := rfl

@[simp] lemma toFibre_coe (p : L2Splitting X o) (w : range p.fst) : p.toFibre w = w :=
  Subtype.ext (fst_of_mem w.2)

lemma toFibre_point (p : L2Splitting X o) (w : range p.fst) (x : X) :
    p.toFibre (p.point w x) = w :=
  Subtype.ext (by simp [fst_of_mem w.2])

/-- The extension of a splitting of the first fibre of `p` to the whole space: it acts on the
first coordinate and keeps the second coordinate of `p`. -/
noncomputable def extend (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    L2Splitting X o where
  fst x := s.fst (p.toFibre x)
  snd x := p.point (s.snd (p.toFibre x)) x
  dist_sq x y := by
    have h := s.dist_sq (p.toFibre x) (p.toFibre y)
    simp only [Subtype.dist_eq, coe_toFibre] at h
    rw [p.dist_sq x y, p.dist_point_sq, fst_of_mem (s.snd _).2, fst_of_mem (s.snd _).2, h]
    ring
  fst_fst x := by simp [s.fst_fst]
  snd_snd x := by
    simp only [toFibre_point, s.snd_snd]
    rw [p.point_eq_iff]
    simp
  fst_snd x := by simp [toFibre_point, s.fst_snd]
  snd_fst x := by
    simp only [toFibre_coe, s.snd_fst, coe_fibreBase]
    rw [p.point_eq_iff]
    simp [(p.fst_eq_self_iff).mp (fst_of_mem (s.fst _).2)]
  exists_fst_snd x y := by
    refine ⟨p.point (s.point (p.toFibre x) (p.toFibre y)) y, ?_, ?_⟩
    · simp [toFibre_point]
    · simp only [toFibre_point, snd_point]
      rw [p.point_eq_iff]
      simp

@[simp] lemma extend_fst (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase)
    (x : X) : (p.extend s).fst x = s.fst (p.toFibre x) := rfl

lemma extend_le (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    p.extend s ≤ p := by
  rw [le_def]
  intro x
  exact fst_of_mem (s.fst _).2

section Bounded

variable [BoundedSpace X]

/-- The restriction of a splitting below `p` to the first fibre of `p`. -/
noncomputable def restrict {p r : L2Splitting X o} (h : r ≤ p) :
    L2Splitting (range p.fst) p.fibreBase where
  fst z := ⟨r.fst z, r.fst z, le_def.mp h z⟩
  snd z := ⟨r.snd z, r.snd z, by rw [fst_comp_snd_comm p r, fst_of_mem z.2]⟩
  dist_sq x y := by
    simp only [Subtype.dist_eq]
    exact r.dist_sq x y
  fst_fst x := Subtype.ext (r.fst_fst x)
  snd_snd x := Subtype.ext (r.snd_snd x)
  fst_snd x := Subtype.ext (r.fst_snd x)
  snd_fst x := Subtype.ext (r.snd_fst x)
  exists_fst_snd x y := by
    refine ⟨⟨r.point x y, r.point x y, ?_⟩, Subtype.ext (by simp), Subtype.ext (by simp)⟩
    rw [fst_point_comm r p, fst_of_mem x.2, fst_of_mem y.2]

@[simp] lemma coe_restrict_fst {p r : L2Splitting X o} (h : r ≤ p) (z : range p.fst) :
    ((restrict h).fst z : X) = r.fst z := rfl

lemma extend_restrict {p r : L2Splitting X o} (h : r ≤ p) : p.extend (restrict h) = r := by
  ext x
  simp [(le_iff.mp h x)]

lemma restrict_extend (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    restrict (p.extend_le s) = s := by
  ext z
  simp

lemma restrict_le_restrict_iff {p r r' : L2Splitting X o} (h : r ≤ p) (h' : r' ≤ p) :
    restrict h ≤ restrict h' ↔ r ≤ r' := by
  rw [le_def, le_def]
  constructor
  · intro H x
    have := congrArg Subtype.val (H (p.toFibre x))
    simp only [coe_restrict_fst, coe_toFibre] at this
    rwa [le_iff.mp h x] at this
  · intro H z
    exact Subtype.ext (H z)

/-- The splittings of `X` below `p` are the splittings of the first fibre of `p`. -/
noncomputable def restrictOrderIso (p : L2Splitting X o) :
    Set.Iic p ≃o L2Splitting (range p.fst) p.fibreBase where
  toFun r := restrict r.2
  invFun s := ⟨p.extend s, p.extend_le s⟩
  left_inv r := Subtype.ext (extend_restrict r.2)
  right_inv s := restrict_extend p s
  map_rel_iff' {r r'} := restrict_le_restrict_iff r.2 r'.2

/-- The first fibre of the restriction is the first fibre of `r`. -/
noncomputable def restrictFibre {p r : L2Splitting X o} (h : r ≤ p) :
    range (restrict h).fst ≃ᵢ range r.fst where
  toFun z := ⟨(z : range p.fst), by obtain ⟨_, y, rfl⟩ := z; exact ⟨y, rfl⟩⟩
  invFun w := ⟨(restrict h).fst (p.toFibre w), mem_range_self _⟩
  left_inv := by
    rintro ⟨_, y, rfl⟩
    ext
    simp [le_def.mp h, r.fst_fst]
  right_inv := by
    rintro ⟨_, x, rfl⟩
    ext
    simp [le_def.mp h x, r.fst_fst]
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by simp [Subtype.dist_eq]

end Bounded

/-! ### Additivity of the type multiset -/

section Compact

variable [CompactSpace X]

lemma isAtom_restrict_iff {p r : L2Splitting X o} (h : r ≤ p) : IsAtom (restrict h) ↔ IsAtom r :=
  ((restrictOrderIso p).isAtom_iff ⟨r, h⟩).trans ⟨IsAtom.of_isAtom_coe_Iic, fun ha ↦ ha.Iic h⟩

lemma diamSq_restrict {p r : L2Splitting X o} (h : r ≤ p) : (restrict h).diamSq = r.diamSq :=
  diamSq_eq_of_fibre (restrictFibre h)

lemma fibreType_restrict {p r : L2Splitting X o} (h : r ≤ p) :
    (restrict h).fibreType = r.fibreType :=
  fibreType_eq_of_fibre (restrictFibre h)

lemma extend_injective (p : L2Splitting X o) : Function.Injective p.extend := by
  intro s t hst
  rw [← restrict_extend p s, ← restrict_extend p t]
  congr 1

/-- The extension of a splitting of the fibre of `p` is an atom if and only if the splitting is. -/
lemma isAtom_extend_iff (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    IsAtom (p.extend s) ↔ IsAtom s := by
  simpa only [restrict_extend] using (isAtom_restrict_iff (p.extend_le s)).symm

/-- The extension of a splitting of the fibre of `p` has the same squared diameter. -/
lemma diamSq_extend (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    (p.extend s).diamSq = s.diamSq := by
  simpa only [restrict_extend] using (diamSq_restrict (p.extend_le s)).symm

/-- The extension of a splitting of the fibre of `p` has the same fibre type. -/
lemma fibreType_extend (p : L2Splitting X o) (s : L2Splitting (range p.fst) p.fibreBase) :
    (p.extend s).fibreType = s.fibreType := by
  simpa only [restrict_extend] using (fibreType_restrict (p.extend_le s)).symm

open scoped Classical in
/-- The large atoms of `X` below `p` are the extensions of the large atoms of the fibre of `p`. -/
lemma filter_largeAtoms_le_eq_map (p : L2Splitting X o) (ε : ℝ) :
    (largeAtoms ε : Finset (L2Splitting X o)).filter (· ≤ p) =
      (largeAtoms ε : Finset (L2Splitting (range p.fst) p.fibreBase)).map
        ⟨p.extend, p.extend_injective⟩ := by
  by_cases hε : 0 < ε
  · ext a
    rw [Finset.mem_filter, Finset.mem_map, mem_largeAtoms hε]
    constructor
    · rintro ⟨⟨ha, haε⟩, hap⟩
      refine ⟨restrict hap, ?_, extend_restrict hap⟩
      rw [mem_largeAtoms hε, isAtom_restrict_iff, diamSq_restrict]
      exact ⟨ha, haε⟩
    · rintro ⟨s, hs, rfl⟩
      rw [mem_largeAtoms hε] at hs
      exact ⟨⟨(isAtom_extend_iff p s).2 hs.1, (diamSq_extend p s).symm ▸ hs.2⟩, p.extend_le s⟩
  · simp [largeAtoms, hε]

open scoped Classical in
/-- The large atoms of the fibre of `p` are the large atoms of `X` below `p`. -/
lemma typeMultiset_fibre (p : L2Splitting X o) (ε : ℝ) :
    typeMultiset (range p.fst) p.fibreBase ε =
      ((largeAtoms ε : Finset (L2Splitting X o)).filter (· ≤ p)).val.map fibreType := by
  rw [filter_largeAtoms_le_eq_map, Finset.map_val, Multiset.map_map, typeMultiset]
  congr 1
  funext s
  exact (fibreType_extend p s).symm

/-- An atom lies below `p` or below `pᶜ`, but not both. -/
lemma le_compl_iff_not_le_of_isAtom {a p : L2Splitting X o} (ha : IsAtom a) :
    a ≤ pᶜ ↔ ¬ a ≤ p := by
  rw [le_compl_iff_disjoint_right, _root_.disjoint_iff]
  rcases (ha.le_iff.mp (inf_le_left : a ⊓ p ≤ a)) with h | h
  · refine ⟨fun _ hap ↦ ha.1 ?_, fun _ ↦ h⟩
    rwa [inf_eq_left.mpr hap] at h
  · refine ⟨fun h' ↦ (ha.1 (h ▸ h')).elim, fun hn ↦ (hn (inf_eq_left.mp h)).elim⟩

/-- The type multiset is additive along a splitting `p`: it is the sum of the type multisets of
the two fibres of `p`. -/
theorem typeMultiset_eq_add (p : L2Splitting X o) (ε : ℝ) :
    typeMultiset X o ε =
      typeMultiset (range p.fst) p.fibreBase ε + typeMultiset (range pᶜ.fst) pᶜ.fibreBase ε := by
  classical
  rw [typeMultiset_fibre, typeMultiset_fibre, typeMultiset, ← Multiset.map_add,
    Finset.filter_val, Finset.filter_val]
  congr 1
  conv_lhs => rw [← Multiset.filter_add_not (· ≤ p) (largeAtoms ε : Finset (L2Splitting X o)).val]
  congr 1
  refine Multiset.filter_congr fun a ha ↦ ?_
  exact (le_compl_iff_not_le_of_isAtom (isAtom_of_mem_largeAtoms ha)).symm

end Compact

/-! ### Products -/

section Prod

open WithLp

variable {A B : Type*} [MetricSpace A] [MetricSpace B]

instance [CompactSpace A] [CompactSpace B] : CompactSpace (WithLp 2 (A × B)) :=
  (WithLp.homeomorphProd 2 A B).symm.compactSpace

/-- The splitting of the `ℓ²`-product `A × B` at `(a, b)` into the two factors. -/
noncomputable def prod (a : A) (b : B) : L2Splitting (WithLp 2 (A × B)) (toLp 2 (a, b)) :=
  ofIsometryEquiv (IsometryEquiv.refl _) a b

@[simp] lemma prod_fst (a : A) (b : B) (x : WithLp 2 (A × B)) :
    (prod a b).fst x = toLp 2 (x.fst, b) := rfl

@[simp] lemma prod_snd (a : A) (b : B) (x : WithLp 2 (A × B)) :
    (prod a b).snd x = toLp 2 (a, x.snd) := rfl

lemma dist_toLp_left (a a' : A) (b : B) :
    dist (toLp 2 (a, b)) (toLp 2 (a', b)) = dist a a' := by
  have h := dist_withLp_two_sq (toLp 2 (a, b)) (toLp 2 (a', b))
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
    WithLp.toLp_fst, WithLp.toLp_snd] at h
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

lemma dist_toLp_right (a : A) (b b' : B) :
    dist (toLp 2 (a, b)) (toLp 2 (a, b')) = dist b b' := by
  have h := dist_withLp_two_sq (toLp 2 (a, b)) (toLp 2 (a, b'))
  simp only [dist_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
    WithLp.toLp_fst, WithLp.toLp_snd] at h
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp h

/-- The first fibre of `prod a b` is `A`. -/
noncomputable def prodFibreFst (a : A) (b : B) : A ≃ᵢ range (prod a b).fst where
  toFun x := ⟨toLp 2 (x, b), toLp 2 (x, b), by simp⟩
  invFun z := (z : WithLp 2 (A × B)).fst
  left_inv x := by simp
  right_inv := by
    rintro ⟨_, y, rfl⟩
    ext
    simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq]
    exact dist_toLp_left x y b

/-- The second fibre of `prod a b` is `B`. -/
noncomputable def prodFibreSnd (a : A) (b : B) : B ≃ᵢ range (prod a b)ᶜ.fst where
  toFun y := ⟨toLp 2 (a, y), toLp 2 (a, y), by simp⟩
  invFun z := (z : WithLp 2 (A × B)).snd
  left_inv y := by simp
  right_inv := by
    rintro ⟨_, y, rfl⟩
    ext
    simp
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    simp only [Subtype.dist_eq]
    exact dist_toLp_right a x y

/-- The type multiset of an `ℓ²`-product of compact spaces is the sum of the type multisets of
the factors. -/
theorem typeMultiset_prod [CompactSpace A] [CompactSpace B] (a : A) (b : B) (ε : ℝ) :
    typeMultiset (WithLp 2 (A × B)) (toLp 2 (a, b)) ε =
      typeMultiset A a ε + typeMultiset B b ε := by
  rw [typeMultiset_eq_add (prod a b), ← typeMultiset_map (prodFibreFst a b) a,
    ← typeMultiset_map (prodFibreSnd a b) b]
  congr 2

end Prod

end Metric.L2Splitting
