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

public import FormalConjecturesForMathlib.Combinatorics.GreedyInvolution
public import FormalConjecturesForMathlib.Topology.Algebra.Group.PolishOpenMapping
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Group topologies on the infinite symmetric group `Perm ℕ`

## Main results

* `Equiv.Perm.isOpen_centralizer_swap`, `Equiv.Perm.isOpen_stabilizer`: in a Hausdorff Baire
  topology on `Perm ℕ` with separately continuous multiplication, centralizers of transpositions and
  point stabilizers are open subgroups.
* `Equiv.Perm.continuous_coeFn_of_baireSpace`: such a topology is finer than the topology of
  pointwise convergence. This is a Baire-category form of Gaughan's theorem that the pointwise
  topology is the minimum Hausdorff group topology on `Perm ℕ` (coarser than every other one, not
  only minimal); Gaughan's theorem needs no Baire hypothesis but assumes a group topology. We cite
  it second-hand: Gaughan's paper was not consulted.
* `Equiv.Perm.discreteTopology_of_locallyCompactSpace`: a locally compact Hausdorff topology on
  `Perm ℕ` with continuous multiplication (continuity of the inverse not assumed) is discrete.
  It combines `Equiv.Perm.continuous_inv_apply_of_baireSpace`,
  `Equiv.Perm.exists_forall_mem_conj_mem_eq_one_of_isCompact` and
  `discreteTopology_of_singleton_one_mem_nhds`.
* `Equiv.Perm.WithPointwiseTopology`: `Perm ℕ` with the topology of pointwise convergence (induced
  from `ℕ → ℕ`), a Polish topological group.
* `Equiv.Perm.eq_induced_coeFn_of_polishSpace` (Kallman): the topology of pointwise convergence is
  the only Polish group topology on `Perm ℕ`.

## Proof

The sets `{g | g * swap a c = swap p q * g}` are closed and cover the group (`g (a c) g⁻¹` is the
transposition `(g a, g c)`), so by the Baire category theorem one of them has nonempty interior,
and the centralizer of `(a c)` is an open subgroup. A permutation commuting with `(a c)` and
`(a d)`, for pairwise distinct `a, c, d`, fixes `a`. The pointwise topology is Polish since
`g ↦ (g, g⁻¹)` embeds `Perm ℕ` onto a closed subset of `(ℕ → ℕ) × (ℕ → ℕ)`. Kallman's theorem
follows with the open mapping theorem for Polish groups (`MulEquiv.continuous_symm_of_polishSpace`).

For the locally compact case, a compact neighbourhood `K` of `1` has finite orbits
`{m i | m ∈ K}` and `{m⁻¹ i | m ∈ K}`, since evaluations are continuous into discrete `ℕ`. The
relation `z ≠ y ∧ ∃ m ∈ K, m z = y` is then locally finite, and an involution `g` avoiding it
(`Equiv.Perm.exists_involutive_forall_not_rel_nat`) satisfies `K ∩ g K g⁻¹ = {1}`. Neither Ellis's
theorem nor van Dantzig's theorem is used.

## References

* E. D. Gaughan, *Topological group structures of infinite symmetric groups*, Proc. Nat. Acad.
  Sci. U.S.A. 58 (1967), 907–910.
* R. R. Kallman, *A uniqueness result for the infinite symmetric group*, Studies in Analysis,
  Adv. Math. Suppl. Stud. 4 (1979), 321–322.
-/

@[expose] public section

open Topology in
/-- A group with separately continuous multiplication in which `{1}` is a neighbourhood of `1` is
discrete. -/
theorem discreteTopology_of_singleton_one_mem_nhds {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (h : ({1} : Set G) ∈ 𝓝 (1 : G)) : DiscreteTopology G :=
  discreteTopology_of_isOpen_singleton_one <| isOpen_iff_mem_nhds.2 (by rintro x rfl; exact h)

namespace Equiv.Perm

open Topology

/-- A permutation commuting with the transposition `(a c)` sends `a` into `{a, c}`. -/
lemma apply_eq_or_eq_of_mul_swap_eq {α : Type*} [DecidableEq α] {g : Perm α} {a c : α}
    (hac : a ≠ c) (h : g * swap a c = swap a c * g) : g a = a ∨ g a = c := by
  by_contra hne
  push Not at hne
  have h1 := congrArg (fun k : Perm α ↦ k a) h
  simp only [Perm.mul_apply, swap_apply_left] at h1
  rw [swap_apply_of_ne_of_ne hne.1 hne.2] at h1
  exact hac (g.injective h1).symm

section Baire

variable [TopologicalSpace (Perm ℕ)] [SeparatelyContinuousMul (Perm ℕ)] [T2Space (Perm ℕ)]
  [BaireSpace (Perm ℕ)]

/-- In a Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication, the
centralizer of a transposition is open. -/
theorem isOpen_centralizer_swap (a c : ℕ) :
    IsOpen ((Subgroup.centralizer {swap a c} : Subgroup (Perm ℕ)) : Set (Perm ℕ)) := by
  set τ := swap a c
  let S : ℕ × ℕ → Set (Perm ℕ) := fun p ↦ {g | g * τ = swap p.1 p.2 * g}
  have hclosed : ∀ p, IsClosed (S p) := fun p ↦
    isClosed_eq (continuous_mul_const τ) (continuous_const_mul (swap p.1 p.2))
  have hcover : ⋃ p, S p = _root_.Set.univ :=
    Set.eq_univ_of_forall fun g ↦ Set.mem_iUnion.mpr ⟨(g a, g c), mul_swap_eq_swap_mul g a c⟩
  obtain ⟨p, u, hu⟩ := nonempty_interior_of_iUnion_of_closed hclosed hcover
  have hcomm : ∀ y, u * y ∈ interior (S p) → y * τ = τ * y := by
    intro y hy
    have h1 : u * y ∈ S p := interior_subset hy
    have h2 : u ∈ S p := interior_subset hu
    simp only [S, Set.mem_ofPred_eq] at h1 h2
    apply mul_left_cancel (a := u)
    rw [← mul_assoc, h1, ← mul_assoc, ← h2, mul_assoc]
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have hW : IsOpen {y | u * y ∈ interior (S p)} :=
    isOpen_interior.preimage (continuous_const_mul u)
  refine Filter.mem_of_superset (hW.mem_nhds (by simpa using hu)) fun y hy ↦ ?_
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
  exact hcomm y hy

/-- In a Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication, point
stabilizers are open. -/
theorem isOpen_stabilizer (a : ℕ) :
    IsOpen ((MulAction.stabilizer (Perm ℕ) a : Subgroup (Perm ℕ)) : Set (Perm ℕ)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  refine Filter.mem_of_superset (Filter.inter_mem
    ((isOpen_centralizer_swap a (a + 1)).mem_nhds (Subgroup.one_mem _))
    ((isOpen_centralizer_swap a (a + 2)).mem_nhds (Subgroup.one_mem _))) ?_
  rintro g ⟨h1, h2⟩
  rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff] at h1 h2
  rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, Perm.smul_def]
  rcases apply_eq_or_eq_of_mul_swap_eq (c := a + 1) (by omega : a ≠ a + 1) h1 with h | h
  · exact h
  rcases apply_eq_or_eq_of_mul_swap_eq (c := a + 2) (by omega : a ≠ a + 2) h2 with h' | h'
  · exact h'
  omega

/-- A Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication is finer than
the topology of pointwise convergence. -/
theorem continuous_coeFn_of_baireSpace : Continuous fun g : Perm ℕ ↦ (g : ℕ → ℕ) := by
  refine continuous_pi fun a ↦ continuous_discrete_rng.2 fun b ↦ ?_
  have : (fun g : Perm ℕ ↦ g a) ⁻¹' {b} =
      (fun g ↦ swap a b * g) ⁻¹' (MulAction.stabilizer (Perm ℕ) a : Set (Perm ℕ)) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, SetLike.mem_coe,
      MulAction.mem_stabilizer_iff, Perm.smul_def, Perm.mul_apply, swap_apply_eq_iff,
      swap_apply_left]
  rw [this]
  exact (isOpen_stabilizer a).preimage (continuous_const_mul _)

/-- In a Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication, the
evaluation of the inverse at a point is continuous. -/
theorem continuous_inv_apply_of_baireSpace (i : ℕ) : Continuous fun g : Perm ℕ ↦ g⁻¹ i := by
  refine continuous_discrete_rng.2 fun j ↦ ?_
  have : (fun g : Perm ℕ ↦ g⁻¹ i) ⁻¹' {j} = (fun g : Perm ℕ ↦ g j) ⁻¹' {i} := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    constructor <;> rintro rfl <;> simp
  rw [this]
  exact (isOpen_discrete _).preimage ((continuous_apply j).comp continuous_coeFn_of_baireSpace)

/-- In a Hausdorff Baire topology on `Perm ℕ` with separately continuous multiplication, for every
compact set `K` there is a permutation `g` such that `1` is the only `m ∈ K` with
`g⁻¹ * m * g ∈ K`. -/
theorem exists_forall_mem_conj_mem_eq_one_of_isCompact {K : Set (Perm ℕ)} (hKc : IsCompact K) :
    ∃ g : Perm ℕ, ∀ m ∈ K, g⁻¹ * m * g ∈ K → m = 1 := by
  let R : ℕ → ℕ → Prop := fun z y ↦ y ≠ z ∧ ∃ m ∈ K, m z = y
  have hF : ∀ x, {y | R x y}.Finite := fun x ↦
    ((hKc.image ((continuous_apply x).comp continuous_coeFn_of_baireSpace)).finite_of_discrete)
      |>.subset fun _ ⟨_, m, hm, e⟩ ↦ ⟨m, hm, e⟩
  have hB : ∀ y, {x | R x y}.Finite := fun y ↦
    ((hKc.image (continuous_inv_apply_of_baireSpace y)).finite_of_discrete).subset
      fun _ ⟨_, m, hm, e⟩ ↦ ⟨m, hm, by simp [← e]⟩
  obtain ⟨g, -, hg⟩ := exists_involutive_forall_not_rel_nat hF hB fun _ h ↦ h.1 rfl
  refine ⟨g, fun m hm hm' ↦ ?_⟩
  ext x
  by_contra hx
  rw [Perm.one_apply] at hx
  have h := hg (g⁻¹ x) (g⁻¹ (m x))
    ⟨fun e ↦ hx (g⁻¹.injective e), g⁻¹ * m * g, hm', by simp [Perm.mul_apply]⟩
  simp at h
  exact h ⟨hx, m, hm, rfl⟩

end Baire

section LocallyCompact

variable [TopologicalSpace (Perm ℕ)] [ContinuousMul (Perm ℕ)] [T2Space (Perm ℕ)]
  [LocallyCompactSpace (Perm ℕ)]

/-- A locally compact Hausdorff topology on `Perm ℕ` with continuous multiplication is discrete.
Continuity of the inverse is not assumed. -/
theorem discreteTopology_of_locallyCompactSpace : DiscreteTopology (Perm ℕ) := by
  obtain ⟨K, hKc, hK1⟩ := exists_compact_mem_nhds (1 : Perm ℕ)
  obtain ⟨g, hg⟩ := exists_forall_mem_conj_mem_eq_one_of_isCompact hKc
  have hconj : Continuous fun m : Perm ℕ ↦ g⁻¹ * m * g :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hU : K ∩ (fun m : Perm ℕ ↦ g⁻¹ * m * g) ⁻¹' K ∈ 𝓝 (1 : Perm ℕ) := by
    refine Filter.inter_mem hK1 (hconj.continuousAt.preimage_mem_nhds ?_)
    simpa using hK1
  exact discreteTopology_of_singleton_one_mem_nhds <|
    Filter.mem_of_superset hU fun m hm ↦ hg m hm.1 hm.2

end LocallyCompact

/-- Evaluation of a continuously varying function `ℕ → ℕ` at a continuously varying point. -/
lemma _root_.Continuous.apply_nat {X : Type*} [TopologicalSpace X] {F : X → ℕ → ℕ} {A : X → ℕ}
    (hF : Continuous F) (hA : Continuous A) : Continuous fun x ↦ F x (A x) := by
  refine continuous_discrete_rng.2 fun b ↦ ?_
  have : (fun x ↦ F x (A x)) ⁻¹' {b} = ⋃ c, A ⁻¹' {c} ∩ (fun x ↦ F x c) ⁻¹' {b} := by
    ext x; simp
  rw [this]
  exact isOpen_iUnion fun c ↦ ((isOpen_discrete _).preimage hA).inter
    ((isOpen_discrete _).preimage ((continuous_apply c).comp hF))

/-- `Perm ℕ` with the topology of pointwise convergence, induced from `ℕ → ℕ`. -/
def WithPointwiseTopology : Type := Perm ℕ

namespace WithPointwiseTopology

instance : Group WithPointwiseTopology := inferInstanceAs (Group (Perm ℕ))

/-- The identity `Perm ℕ ≃* WithPointwiseTopology`. -/
def ofPerm : Perm ℕ ≃* WithPointwiseTopology := MulEquiv.refl _

/-- The underlying function `ℕ → ℕ`. -/
def toFun (g : WithPointwiseTopology) : ℕ → ℕ := (ofPerm.symm g : Perm ℕ)

instance : TopologicalSpace WithPointwiseTopology := TopologicalSpace.induced toFun inferInstance

lemma continuous_toFun : Continuous toFun := continuous_induced_dom

lemma continuous_toFun_inv : Continuous fun g : WithPointwiseTopology ↦ toFun g⁻¹ := by
  refine continuous_pi fun a ↦ continuous_discrete_rng.2 fun b ↦ ?_
  have : (fun g : WithPointwiseTopology ↦ toFun g⁻¹ a) ⁻¹' {b} =
      (fun g : WithPointwiseTopology ↦ toFun g b) ⁻¹' {a} := by
    ext g
    exact Perm.inv_eq_iff_eq.trans eq_comm
  rw [this]
  exact (isOpen_discrete _).preimage ((continuous_apply b).comp continuous_toFun)

instance : IsTopologicalGroup WithPointwiseTopology where
  continuous_mul := continuous_induced_rng.2 <| continuous_pi fun a ↦
    (continuous_toFun.comp continuous_fst).apply_nat
      ((continuous_apply a).comp (continuous_toFun.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 continuous_toFun_inv

/-- The embedding `g ↦ (g, g⁻¹)`. -/
def pair (g : WithPointwiseTopology) : (ℕ → ℕ) × (ℕ → ℕ) := (toFun g, toFun g⁻¹)

lemma pair_injective : Function.Injective pair := fun _ _ e ↦
  Equiv.ext fun a ↦ congrFun (congrArg Prod.fst e) a

lemma range_pair : _root_.Set.range pair = {p | ∀ a, p.1 (p.2 a) = a ∧ p.2 (p.1 a) = a} := by
  ext p
  constructor
  · rintro ⟨g, rfl⟩ a
    exact ⟨(ofPerm.symm g).apply_symm_apply a, (ofPerm.symm g).symm_apply_apply a⟩
  · intro hp
    exact ⟨ofPerm ⟨p.1, p.2, fun a ↦ (hp a).2, fun a ↦ (hp a).1⟩, rfl⟩

lemma isClosed_range_pair : IsClosed (_root_.Set.range pair) := by
  rw [range_pair, Set.ofPred_forall]
  refine isClosed_iInter fun a ↦ (isClosed_eq ?_ continuous_const).inter
    (isClosed_eq ?_ continuous_const)
  · exact continuous_fst.apply_nat ((continuous_apply a).comp continuous_snd)
  · exact continuous_snd.apply_nat ((continuous_apply a).comp continuous_fst)

lemma induced_pair : TopologicalSpace.induced pair inferInstance =
    (inferInstance : TopologicalSpace WithPointwiseTopology) := by
  refine le_antisymm ?_ ?_
  · exact (induced_mono inf_le_left).trans_eq induced_compose
  · exact continuous_iff_le_induced.1 (continuous_toFun.prodMk continuous_toFun_inv)

instance : PolishSpace WithPointwiseTopology := by
  have : PolishSpace (_root_.Set.range pair) := isClosed_range_pair.polishSpace
  let E : WithPointwiseTopology ≃ _root_.Set.range pair := Equiv.ofInjective pair pair_injective
  have h := E.polishSpace_induced
  have heq : TopologicalSpace.induced E inferInstance =
      (inferInstance : TopologicalSpace WithPointwiseTopology) := by
    rw [← induced_pair, instTopologicalSpaceSubtype, induced_compose]
    rfl
  rwa [heq] at h

end WithPointwiseTopology

/-- The topology of pointwise convergence on `Perm ℕ` is a group topology. -/
theorem isTopologicalGroup_induced_coeFn :
    @IsTopologicalGroup (Perm ℕ)
      (TopologicalSpace.induced (fun g : Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance) _ :=
  (inferInstance : IsTopologicalGroup WithPointwiseTopology)

/-- The topology of pointwise convergence on `Perm ℕ` is Polish. -/
theorem polishSpace_induced_coeFn :
    @PolishSpace (Perm ℕ) (TopologicalSpace.induced (fun g : Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance) :=
  (inferInstance : PolishSpace WithPointwiseTopology)

/-- **Kallman's theorem.** The topology of pointwise convergence is the only Polish group topology
on `Perm ℕ`. -/
theorem eq_induced_coeFn_of_polishSpace (t : TopologicalSpace (Perm ℕ))
    [@IsTopologicalGroup _ t _] [@PolishSpace _ t] :
    t = TopologicalSpace.induced (fun g : Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance := by
  have hcoe : Continuous fun g : Perm ℕ ↦ (g : ℕ → ℕ) := continuous_coeFn_of_baireSpace
  have hcont : Continuous WithPointwiseTopology.ofPerm := continuous_induced_rng.2 hcoe
  have hsymm : Continuous WithPointwiseTopology.ofPerm.symm :=
    WithPointwiseTopology.ofPerm.continuous_symm_of_polishSpace hcont
  have h2 : @Continuous (Perm ℕ) (Perm ℕ)
      (TopologicalSpace.induced (fun g : Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance) t id := hsymm
  exact le_antisymm (continuous_iff_le_induced.1 hcoe) (continuous_id_iff_le.1 h2)

end Equiv.Perm
