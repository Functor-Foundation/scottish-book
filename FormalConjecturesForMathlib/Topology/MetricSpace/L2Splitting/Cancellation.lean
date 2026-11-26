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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Restrict

/-!
# Cancellation of squares for compact metric spaces

We prove that compact metric spaces `A`, `B` with isometric `ℓ²`-squares are isometric (the
compact case of Theorem A of A. Lytchak, *A question of Ulam and a theorem of de Rham*,
arXiv:2610.00200, 2026, for `n = 2`; Scottish Book Problem 77 (b) for compact spaces).

If `A × A` and `B × B` with the `ℓ²` metric are isometric compact spaces, then `A` and `B` have
the same type multiset (the multiset of isometry classes of the fibres of the atoms of squared
diameter at least `ε`, for every `ε`): the type multiset of a square is twice that of the factor,
and it is invariant under isometries and changes of the base point.

This is the finite form of the step "the decompositions of `A^n` and `B^n` into indecomposable
factors coincide, hence so do those of `A` and `B`" in the proof of Theorem A of A. Lytchak,
*A question of Ulam and a theorem of de Rham* (arXiv:2610.00200, 2026), Section 7.

## Main statements

* `Metric.L2Splitting.typeMultiset_eq_of_isometryEquiv_sq`: `A × A ≅ B × B` implies equal type
  multisets of `A` and `B`.
* `Metric.withLpProdCongr`: the `ℓ²`-product of two isometries.

## Main definitions

* `Metric.L2Splitting.supFibre`: the first fibre of the join of two disjoint splittings is the
  `ℓ²`-product of their first fibres.
* `Metric.L2Splitting.supFibreCongr`: isometries of the first fibres of two pairs of disjoint
  splittings give an isometry of the first fibres of their joins.
* `Metric.L2Splitting.nonempty_isometryEquiv_sup`: finite pairwise disjoint families with equal
  multisets of fibre types have isometric joins, by induction, peeling one member at a time with
  `Finset.exists_map_val_erase_eq_of_map_val_insert_eq` (matching one member of each multiset)
  and `Finset.disjoint_sup_erase_of_pairwiseDisjoint` (a member is disjoint from the others).
* `Metric.L2Splitting.nonempty_isometryEquiv_approx`: equal type multisets give isometric fibres
  of the joins of the large atoms.
* `Metric.L2Splitting.toGHSpace_eq_of_typeMultiset_eq`: nonempty compact spaces with equal type
  multisets are at Gromov-Hausdorff distance zero, as both are approximated by the fibres of
  `approx ε` (`Metric.L2Splitting.eventually_dist_toGHSpace_range_approx_lt`).
* `Metric.L2Splitting.nonempty_isometryEquiv_of_sq`: compact metric spaces with isometric
  `ℓ²`-squares are isometric (Lytchak, Theorem A for `n = 2`, compact case).
-/

@[expose] public section

open Set WithLp

namespace Metric.L2Splitting

/-- Cancellation of the factor `2` in a multiset equation. -/
lemma _root_.Multiset.eq_of_add_self_eq_add_self {α : Type*} {s t : Multiset α}
    (h : s + s = t + t) : s = t := by
  classical
  ext c
  have := congrArg (Multiset.count c) h
  simp only [Multiset.count_add] at this
  omega

/-- In a finite pairwise disjoint family, a member is disjoint from the join of the others. -/
lemma _root_.Finset.disjoint_sup_erase_of_pairwiseDisjoint {α : Type*} [DistribLattice α]
    [OrderBot α] [DecidableEq α] {s : Finset α} (hs : (s : Set α).PairwiseDisjoint id) {c : α}
    (hc : c ∈ s) : Disjoint c ((s.erase c).sup id) :=
  Finset.disjoint_sup_right.2 fun _ hb ↦
    hs hc (Finset.mem_of_mem_erase hb) (Finset.ne_of_mem_erase hb).symm

/-- If the images of `insert c F` under `f` and of `G` under `g` agree as multisets, then some
`c' ∈ G` has `g c' = f c`, and the images of `F` and of `G.erase c'` agree. -/
lemma _root_.Finset.exists_map_val_erase_eq_of_map_val_insert_eq {α β γ : Type*} [DecidableEq α]
    [DecidableEq β] {f : α → γ} {g : β → γ} {c : α} {F : Finset α} {G : Finset β} (hcF : c ∉ F)
    (h : (insert c F).val.map f = G.val.map g) :
    ∃ c' ∈ G, g c' = f c ∧ F.val.map f = (G.erase c').val.map g := by
  obtain ⟨c', hc'G, hcc'⟩ := Multiset.mem_map.mp (show f c ∈ G.val.map g by rw [← h]; simp)
  refine ⟨c', hc'G, hcc', ?_⟩
  rw [Finset.insert_val_of_notMem hcF, ← Finset.insert_erase hc'G,
    Finset.insert_val_of_notMem (Finset.notMem_erase c' G), Multiset.map_cons,
    Multiset.map_cons, hcc', Multiset.cons_inj_right] at h
  exact h

variable {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]

/-- If `A × A` and `B × B` with the `ℓ²` metric are isometric, then `A` and `B` have the same
type multisets. -/
theorem typeMultiset_eq_of_isometryEquiv_sq (e : WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B))
    (a : A) (b : B) (ε : ℝ) : typeMultiset A a ε = typeMultiset B b ε := by
  apply Multiset.eq_of_add_self_eq_add_self
  rw [← typeMultiset_prod, ← typeMultiset_prod, ← typeMultiset_map e,
    typeMultiset_rebase (e (toLp 2 (a, a))) (toLp 2 (b, b))]

/-! ### Fibres of joins of disjoint splittings -/

/-- The `ℓ²`-product of two isometries. -/
noncomputable def _root_.Metric.withLpProdCongr {A' B' : Type*} [MetricSpace A'] [MetricSpace B']
    (e₁ : A ≃ᵢ A') (e₂ : B ≃ᵢ B') : WithLp 2 (A × B) ≃ᵢ WithLp 2 (A' × B') where
  toFun x := toLp 2 (e₁ x.fst, e₂ x.snd)
  invFun x := toLp 2 (e₁.symm x.fst, e₂.symm x.snd)
  left_inv x := by simp; rfl
  right_inv x := by simp; rfl
  isometry_toFun := Isometry.of_dist_eq fun x y ↦ by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_withLp_two_sq,
      dist_withLp_two_sq]
    simp [e₁.dist_eq, e₂.dist_eq]

section Bounded

variable {X : Type*} [MetricSpace X] {o : X} [BoundedSpace X]

lemma eq_of_fst_eq_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) {z w : X}
    (hz : z ∈ range (s ⊔ t).fst) (hw : w ∈ range (s ⊔ t).fst)
    (h1 : s.fst z = s.fst w) (h2 : t.fst z = t.fst w) : z = w := by
  have := dist_sq_sup_fst_of_disjoint h z w
  rw [fst_of_mem hz, fst_of_mem hw, h1, h2, dist_self, dist_self] at this
  simpa using this

lemma fst_sup_fst_left (s t : L2Splitting X o) (z : X) : s.fst ((s ⊔ t).fst z) = s.fst z :=
  le_iff.mp le_sup_left z

lemma fst_sup_fst_right (s t : L2Splitting X o) (z : X) : t.fst ((s ⊔ t).fst z) = t.fst z :=
  le_iff.mp le_sup_right z

lemma fst_point_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) {u v : X}
    (hu : u ∈ range s.fst) (hv : v ∈ range t.fst) : t.fst (s.point u v) = v := by
  have htu : t.fst u = o := by
    rw [← fst_of_mem hu, fst_comp_fst_comm' t s, disjoint_iff.mp h]
  have hsv : s.fst v = o := by
    rw [← fst_of_mem hv]
    exact disjoint_iff.mp h v
  rw [fst_point_comm s t, htu, fst_of_mem hv, s.point_eq_iff, hsv, s.fst_base]
  exact ⟨rfl, rfl⟩

/-- The first fibre of the join of two disjoint splittings is the `ℓ²`-product of their first
fibres. -/
noncomputable def supFibre {s t : L2Splitting X o} (h : Disjoint s t) :
    range (s ⊔ t).fst ≃ᵢ WithLp 2 (range s.fst × range t.fst) where
  toFun z := toLp 2 (s.toFibre z, t.toFibre z)
  invFun w := ⟨(s ⊔ t).fst (s.point w.fst w.snd), mem_range_self _⟩
  left_inv z := by
    refine Subtype.ext (eq_of_fst_eq_of_disjoint h (mem_range_self _) z.2 ?_ ?_)
    · simp [fst_sup_fst_left, s.fst_fst]
    · simp only [toLp_fst, toLp_snd, fst_sup_fst_right, coe_toFibre]
      exact fst_point_of_disjoint h (mem_range_self _) (mem_range_self _)
  right_inv := by
    rintro ⟨⟨u, v⟩⟩
    simp only [toLp_fst, toLp_snd]
    congr 1
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · simp [fst_sup_fst_left, fst_of_mem u.2]
    · simp only [coe_toFibre, fst_sup_fst_right]
      exact fst_point_of_disjoint h u.2 v.2
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    rw [← pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero, dist_withLp_two_sq,
      Subtype.dist_eq z w]
    simp only [toLp_fst, toLp_snd, Subtype.dist_eq, coe_toFibre]
    rw [← dist_sq_sup_fst_of_disjoint h, fst_of_mem z.2, fst_of_mem w.2]

end Bounded

section BoundedCongr

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [BoundedSpace X] [BoundedSpace Y]
  {o : X} {o' : Y}

/-- Isometries between the first fibres of two pairs of disjoint splittings give an isometry
between the first fibres of their joins. -/
noncomputable def supFibreCongr {s t : L2Splitting X o} {s' t' : L2Splitting Y o'}
    (h : Disjoint s t) (h' : Disjoint s' t') (e₁ : range s.fst ≃ᵢ range s'.fst)
    (e₂ : range t.fst ≃ᵢ range t'.fst) : range (s ⊔ t).fst ≃ᵢ range (s' ⊔ t').fst :=
  (supFibre h).trans ((withLpProdCongr e₁ e₂).trans (supFibre h').symm)

end BoundedCongr

/-! ### Matching the large atoms -/

section Match

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y] [CompactSpace X] [CompactSpace Y]
  {o : X} {o' : Y}

/-- The first fibres of the bottom splittings are points. -/
noncomputable def botFibre :
    range (⊥ : L2Splitting X o).fst ≃ᵢ range (⊥ : L2Splitting Y o').fst where
  toFun _ := ⟨o', o', bot_fst o'⟩
  invFun _ := ⟨o, o, bot_fst o⟩
  left_inv := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (bot_fst y).symm
  right_inv := by
    rintro ⟨_, y, rfl⟩
    exact Subtype.ext (bot_fst y).symm
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    obtain ⟨_, y, rfl⟩ := z
    obtain ⟨_, y', rfl⟩ := w
    simp

/-- Two finite families of pairwise disjoint splittings with the same multiset of fibre types
have isometric joins. -/
theorem nonempty_isometryEquiv_sup (F : Finset (L2Splitting X o)) :
    ∀ G : Finset (L2Splitting Y o'), (F : Set (L2Splitting X o)).PairwiseDisjoint id →
      (G : Set (L2Splitting Y o')).PairwiseDisjoint id →
      F.val.map fibreType = G.val.map fibreType →
      Nonempty (range (F.sup id).fst ≃ᵢ range (G.sup id).fst) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    intro G _ _ hFG
    have hG : G = ∅ := by
      rw [← Finset.val_eq_zero]
      simpa [eq_comm] using hFG
    subst hG
    exact ⟨botFibre⟩
  | insert c F hcF ih =>
    intro G hF hG hFG
    obtain ⟨c', hc'G, hcc', hFG'⟩ := Finset.exists_map_val_erase_eq_of_map_val_insert_eq hcF hFG
    obtain ⟨φ⟩ := ih (G.erase c') (hF.subset (by simp)) (hG.subset (by simp)) hFG'
    obtain ⟨ψ⟩ := GromovHausdorff.toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp hcc'.symm
    have hd := Finset.disjoint_sup_erase_of_pairwiseDisjoint hF (Finset.mem_insert_self c F)
    rw [Finset.erase_insert hcF] at hd
    rw [← Finset.insert_erase hc'G, Finset.sup_insert, Finset.sup_insert, id_eq, id_eq]
    exact ⟨supFibreCongr hd (Finset.disjoint_sup_erase_of_pairwiseDisjoint hG hc'G) ψ φ⟩

/-- Spaces with the same type multiset at level `ε` have isometric fibres of their large atoms. -/
theorem nonempty_isometryEquiv_approx (ε : ℝ)
    (h : typeMultiset X o ε = typeMultiset Y o' ε) :
    Nonempty (range (approx ε : L2Splitting X o).fst ≃ᵢ range (approx ε : L2Splitting Y o').fst) :=
  nonempty_isometryEquiv_sup _ _ (pairwiseDisjoint_largeAtoms ε) (pairwiseDisjoint_largeAtoms ε) h

end Match

/-! ### Theorem A for compact spaces and `n = 2` -/

section TheoremA

open GromovHausdorff Filter Topology

variable {A B : Type*} [MetricSpace A] [MetricSpace B] [CompactSpace A] [CompactSpace B]

lemma dist_toGHSpace_range_approx_lt [Nonempty A] {a : A} {ε η : ℝ} (hη : 0 < η)
    (h : (approx ε : L2Splitting A a)ᶜ.diamSq < η ^ 2) :
    dist (toGHSpace A) (toGHSpace (range (approx ε : L2Splitting A a).fst)) < η := by
  refine (ghDist_range_fst_le _).trans_lt ?_
  rw [diam_range_fst_eq_sqrt]
  calc √(approx ε : L2Splitting A a)ᶜ.diamSq < √(η ^ 2) := Real.sqrt_lt_sqrt (diamSq_nonneg _) h
    _ = η := Real.sqrt_sq hη.le

/-- For `ε → 0⁺` the fibre of `approx ε` is eventually `η`-close to `A` in the Gromov-Hausdorff
distance. -/
lemma eventually_dist_toGHSpace_range_approx_lt [Nonempty A] (a : A) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ ε in 𝓝[>] 0,
      dist (toGHSpace A) (toGHSpace (range (approx ε : L2Splitting A a).fst)) < η :=
  ((tendsto_diamSq_compl_approx (X := A) (o := a)).eventually (gt_mem_nhds (pow_pos hη 2))).mono
    fun _ h ↦ dist_toGHSpace_range_approx_lt hη h

/-- Nonempty compact metric spaces with the same type multisets (with respect to some base points)
are at Gromov-Hausdorff distance zero: for small `ε` both are close to the fibres of `approx ε`,
which are isometric by `nonempty_isometryEquiv_approx`. -/
theorem toGHSpace_eq_of_typeMultiset_eq [Nonempty A] [Nonempty B] {a : A} {b : B}
    (h : ∀ ε, typeMultiset A a ε = typeMultiset B b ε) : toGHSpace A = toGHSpace B := by
  refine eq_of_forall_dist_le fun δ hδ ↦ ?_
  obtain ⟨ε, hA, hB⟩ := ((eventually_dist_toGHSpace_range_approx_lt a (half_pos hδ)).and
    (eventually_dist_toGHSpace_range_approx_lt b (half_pos hδ))).exists
  obtain ⟨φ⟩ := nonempty_isometryEquiv_approx ε (h ε)
  rw [toGHSpace_eq_toGHSpace_iff_isometryEquiv.mpr ⟨φ⟩] at hA
  linarith [dist_triangle_right (toGHSpace A) (toGHSpace B)
    (toGHSpace (range (approx ε : L2Splitting B b).fst))]

/-- **Cancellation of squares for compact metric spaces** (A. Lytchak, *A question of Ulam and a
theorem of de Rham*, arXiv:2610.00200, 2026, Theorem A for `n = 2` and compact spaces): if
`A × A` and `B × B` with the `ℓ²` metric are isometric, then `A` and `B` are isometric.

For `ε > 0` the joins of the atoms of squared diameter at least `ε` in the Boolean algebras of
splittings of `A` and `B` have isometric fibres (equal type multisets), and these fibres converge
to `A` and `B` in the Gromov-Hausdorff distance as `ε → 0`. -/
theorem nonempty_isometryEquiv_of_sq (e : WithLp 2 (A × A) ≃ᵢ WithLp 2 (B × B)) :
    Nonempty (A ≃ᵢ B) := by
  rcases isEmpty_or_nonempty A with hA | ⟨⟨a⟩⟩
  · have hB : IsEmpty B := ⟨fun b ↦ hA.false (e.symm (toLp 2 (b, b))).fst⟩
    exact ⟨{ Equiv.equivOfIsEmpty A B with isometry_toFun := fun x ↦ isEmptyElim x }⟩
  have : Nonempty A := ⟨a⟩
  have hB : Nonempty B := ⟨(e (toLp 2 (a, a))).fst⟩
  exact toGHSpace_eq_toGHSpace_iff_isometryEquiv.mp
    (toGHSpace_eq_of_typeMultiset_eq (typeMultiset_eq_of_isometryEquiv_sq e a hB.some))

end TheoremA

end Metric.L2Splitting
