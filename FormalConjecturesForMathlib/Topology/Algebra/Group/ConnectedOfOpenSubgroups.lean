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

public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Separation.Profinite

/-!
# Locally compact groups without proper open subgroups are connected

* `Subgroup.connectedComponentOfOne_normal`: the identity component is a normal subgroup.
* `Subgroup.preimage_mk_singleton_connectedComponentOfOne`: its cosets are the connected
  components.
* `Subgroup.totallyDisconnectedSpace_quotient_connectedComponentOfOne`: the quotient by the
  identity component is totally disconnected.
* `IsTopologicalGroup.exists_openSubgroup_subset_of_isCompact_of_isOpen`: a compact open set
  containing `1` contains the open subgroup `{h | W h ⊆ W, W h⁻¹ ⊆ W}`.
* `IsTopologicalGroup.exists_openSubgroup_subset_of_mem_nhds_one`: van Dantzig's theorem, every
  neighbourhood of `1` in a locally compact, Hausdorff, totally disconnected group contains an
  open subgroup.
* `IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup`: a locally compact group in which
  every open subgroup is the whole group is connected. The quotient by the identity component is a
  locally compact, totally disconnected group, so by van Dantzig's theorem it has an open subgroup
  avoiding a given point, whose preimage is a proper open subgroup. Used for Problem 160 of the
  Scottish Book (`ε`-generated locally compact groups).

All statements have additive versions.
-/

@[expose] public section

open Topology Pointwise

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity component of a topological group is a normal subgroup. -/
@[to_additive /-- The identity component of an additive topological group is a normal
subgroup. -/]
instance connectedComponentOfOne_normal : (connectedComponentOfOne G).Normal where
  conj_mem n hn g := by
    have h := ((continuous_mul_const g⁻¹).comp
      (continuous_const_mul g)).image_connectedComponent_subset (1 : G) ⟨n, hn, rfl⟩
    exact (by simpa using h : g * n * g⁻¹ ∈ connectedComponent (1 : G))

/-- The fibres of the projection onto the quotient by the identity component are the connected
components. -/
@[to_additive /-- The fibres of the projection onto the quotient by the identity component are the
connected components. -/]
theorem preimage_mk_singleton_connectedComponentOfOne (a : G) :
    (QuotientGroup.mk : G → G ⧸ connectedComponentOfOne G) ⁻¹' {(a : G ⧸ _)} =
      connectedComponent a := by
  ext x
  rw [← mul_one a, ← smul_connectedComponent, mul_one, Set.mem_smul_set_iff_inv_smul_mem,
    smul_eq_mul, Set.mem_preimage, Set.mem_singleton_iff, eq_comm, QuotientGroup.eq]
  rfl

/-- The quotient of a topological group by its identity component is totally disconnected. -/
@[to_additive /-- The quotient of an additive topological group by its identity component is
totally disconnected. -/]
instance totallyDisconnectedSpace_quotient_connectedComponentOfOne :
    TotallyDisconnectedSpace (G ⧸ connectedComponentOfOne G) := by
  rw [totallyDisconnectedSpace_iff_connectedComponent_singleton]
  intro y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective y
  have hπ := (QuotientGroup.isQuotientMap_mk (connectedComponentOfOne G)).isCoinducing
  have hfib : ∀ y : G ⧸ connectedComponentOfOne G, IsConnected (QuotientGroup.mk ⁻¹' {y}) := by
    intro y
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
    rw [preimage_mk_singleton_connectedComponentOfOne]
    exact isConnected_connectedComponent
  rw [← hπ.image_connectedComponent hfib a, ← preimage_mk_singleton_connectedComponentOfOne,
    Set.image_preimage_eq _ QuotientGroup.mk_surjective]

end Subgroup

/- ### Open subgroups inside compact open neighbourhoods -/

namespace IsTopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A compact open set `W` containing `1` in a topological group contains an open subgroup,
namely `{h | ∀ w ∈ W, w * h ∈ W ∧ w * h⁻¹ ∈ W}`. -/
@[to_additive /-- A compact open set `W` containing `0` in an additive topological group contains
an open subgroup, namely `{h | ∀ w ∈ W, w + h ∈ W ∧ w + -h ∈ W}`. -/]
theorem exists_openSubgroup_subset_of_isCompact_of_isOpen {W : Set G} (hWk : IsCompact W)
    (hWo : IsOpen W) (h1W : (1 : G) ∈ W) : ∃ H : OpenSubgroup G, (H : Set G) ⊆ W := by
  obtain ⟨V, hV, hWV⟩ := compact_open_separated_mul_right hWk hWo le_rfl
  let S : Subgroup G :=
    { carrier := {h | ∀ w ∈ W, w * h ∈ W ∧ w * h⁻¹ ∈ W}
      one_mem' := fun w hw ↦ by simpa using hw
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ w hw ↦
        ⟨by rw [← mul_assoc]; exact (hh₂ _ (hh₁ w hw).1).1,
         by rw [mul_inv_rev, ← mul_assoc]; exact (hh₁ _ (hh₂ w hw).2).2⟩
      inv_mem' := fun {h} hh w hw ↦ by rw [inv_inv]; exact (hh w hw).symm }
  have hVS : V ∩ V⁻¹ ⊆ S := fun v hv w hw ↦
    ⟨hWV (Set.mul_mem_mul hw hv.1), hWV (Set.mul_mem_mul hw hv.2)⟩
  refine ⟨⟨S, S.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (Filter.inter_mem hV (inv_mem_nhds_one _ hV)) hVS)⟩, fun h hh ↦ ?_⟩
  simpa using (hh 1 h1W).1

/-- **van Dantzig's theorem**: every neighbourhood of `1` in a locally compact, Hausdorff, totally
disconnected group contains an open subgroup. -/
@[to_additive /-- **van Dantzig's theorem**: every neighbourhood of `0` in a locally compact,
Hausdorff, totally disconnected additive group contains an open subgroup. -/]
theorem exists_openSubgroup_subset_of_mem_nhds_one [LocallyCompactSpace G] [T2Space G]
    [TotallyDisconnectedSpace G] {U : Set G} (hU : U ∈ 𝓝 (1 : G)) :
    ∃ H : OpenSubgroup G, (H : Set G) ⊆ U := by
  obtain ⟨K, hK, hKn⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨W, hWc, h1W, hWU⟩ := loc_compact_Haus_tot_disc_of_zero_dim.exists_subset_of_mem_open
    (mem_interior_iff_mem_nhds.2 (Filter.inter_mem hKn hU)) isOpen_interior
  have hWKU : W ⊆ K ∩ U := hWU.trans interior_subset
  obtain ⟨H, hH⟩ := exists_openSubgroup_subset_of_isCompact_of_isOpen
    (hK.of_isClosed_subset hWc.1 (hWKU.trans Set.inter_subset_left)) hWc.2 h1W
  exact ⟨H, hH.trans (hWKU.trans Set.inter_subset_right)⟩

end IsTopologicalGroup

/- ### Locally compact groups without proper open subgroups -/

/-- A locally compact group without proper open subgroups is connected. -/
@[to_additive /-- A locally compact additive group without proper open subgroups is connected. -/]
theorem IsTopologicalGroup.connectedSpace_of_forall_isOpen_subgroup {G : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    (h : ∀ H : Subgroup G, IsOpen (H : Set G) → H = ⊤) : ConnectedSpace G := by
  set C := Subgroup.connectedComponentOfOne G
  have : IsClosed (C : Set G) := isClosed_connectedComponent
  rw [connectedSpace_iff_connectedComponent]
  refine ⟨1, Set.eq_univ_of_forall fun g ↦ ?_⟩
  by_contra hg
  have hπg : (g : G ⧸ C) ≠ 1 := fun h' ↦ hg ((QuotientGroup.eq_one_iff (N := C) g).1 h')
  -- an open subgroup of `G ⧸ C` avoiding `g`, whose preimage is a proper open subgroup of `G`
  obtain ⟨S, hS⟩ := exists_openSubgroup_subset_of_mem_nhds_one (isOpen_compl_singleton.mem_nhds
    (Set.mem_compl_singleton_iff.2 hπg.symm))
  have hgS : g ∈ (S : Subgroup (G ⧸ C)).comap (QuotientGroup.mk' C) :=
    h ((S : Subgroup (G ⧸ C)).comap (QuotientGroup.mk' C))
      (S.isOpen.preimage QuotientGroup.continuous_mk) ▸ Subgroup.mem_top g
  exact hS hgS rfl
