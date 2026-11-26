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
import Mathlib

/-!
# Cones over a sequence of spaces (towards Scottish Book Problem 58)

`SCone X` consists of a point `top` and the points `mk ⟨n, x⟩` (`n : ℕ`, `x : X n`): the blocks
`X n` are open and carry their own topology, and a neighbourhood of `top` contains all but finitely
many blocks. `Cone X` is the case of a constant sequence. Dimension types of countable scattered
sets of reals are built from points by this construction and by countable sums.

Main tool: `SCone.isEmbedding_lift`, an embedding of the disjoint sums of the blocks that sends
far blocks to far blocks (in both directions) induces an embedding of the cones.
-/

namespace Funktor.Open.P58

open Set Filter Topology

universe u

/-- A point `top` together with a sequence of spaces converging to it. -/
def SCone (X : ℕ → Type u) : Type u := Option (Σ n, X n)

namespace SCone

variable {X Y : ℕ → Type u}

/-- The limit point of the cone. -/
def top : SCone X := (none : Option (Σ n, X n))

/-- The point `p.2` of the block with index `p.1`. -/
def mk (p : Σ n, X n) : SCone X := (some p : Option (Σ n, X n))

@[elab_as_elim]
theorem rec {motive : SCone X → Prop} (htop : motive top) (hmk : ∀ p, motive (mk p)) :
    ∀ c, motive c
  | none => htop
  | some p => hmk p

theorem mk_ne_top (p : Σ n, X n) : mk p ≠ top := Option.some_ne_none _

theorem mk_injective : Function.Injective (mk : (Σ n, X n) → SCone X) := Option.some_injective _

/-- The blocks with index at least `N`, together with `top`. -/
def tail (N : ℕ) : Set (SCone X) := {c | c = top ∨ ∃ p : Σ n, X n, N ≤ p.1 ∧ c = mk p}

theorem top_mem_tail (N : ℕ) : (top : SCone X) ∈ tail N := Or.inl rfl

theorem mk_mem_tail {N : ℕ} {p : Σ n, X n} : mk p ∈ tail N ↔ N ≤ p.1 := by
  constructor
  · rintro (h | ⟨q, hq, h⟩)
    · exact absurd h (mk_ne_top p)
    · rw [mk_injective h]
      exact hq
  · exact fun h ↦ Or.inr ⟨p, h, rfl⟩

/-- The map of cones induced by a map of the disjoint sums of the blocks. -/
def lift (G : (Σ n, X n) → Σ m, Y m) : SCone X → SCone Y := Option.map G

theorem lift_top (G : (Σ n, X n) → Σ m, Y m) : lift G top = top := rfl

theorem lift_mk (G : (Σ n, X n) → Σ m, Y m) (p : Σ n, X n) : lift G (mk p) = mk (G p) := rfl

variable [∀ n, TopologicalSpace (X n)] [∀ n, TopologicalSpace (Y n)]

instance : TopologicalSpace (SCone X) where
  IsOpen U := IsOpen (mk ⁻¹' U) ∧ (top ∈ U → ∃ N, ∀ p : Σ n, X n, N ≤ p.1 → mk p ∈ U)
  isOpen_univ := ⟨isOpen_univ, fun _ ↦ ⟨0, fun _ _ ↦ trivial⟩⟩
  isOpen_inter U V hU hV := ⟨hU.1.inter hV.1, fun h ↦ by
    obtain ⟨N, hN⟩ := hU.2 h.1
    obtain ⟨M, hM⟩ := hV.2 h.2
    exact ⟨max N M, fun p hp ↦ ⟨hN p (le_of_max_le_left hp), hM p (le_of_max_le_right hp)⟩⟩⟩
  isOpen_sUnion S hS := by
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_biUnion fun U hU ↦ (hS U hU).1
    · rintro ⟨U, hU, h⟩
      obtain ⟨N, hN⟩ := (hS U hU).2 h
      exact ⟨N, fun p hp ↦ ⟨U, hU, hN p hp⟩⟩

theorem isOpen_iff {U : Set (SCone X)} :
    IsOpen U ↔ IsOpen (mk ⁻¹' U) ∧ (top ∈ U → ∃ N, ∀ p : Σ n, X n, N ≤ p.1 → mk p ∈ U) :=
  Iff.rfl

theorem continuous_mk : Continuous (mk : (Σ n, X n) → SCone X) :=
  continuous_def.mpr fun _ hU ↦ hU.1

theorem isOpen_tail (N : ℕ) : IsOpen (tail N : Set (SCone X)) := by
  refine ⟨?_, fun _ ↦ ⟨N, fun p hp ↦ mk_mem_tail.mpr hp⟩⟩
  have h : mk ⁻¹' (tail N : Set (SCone X)) = Sigma.fst ⁻¹' {n : ℕ | N ≤ n} := by
    ext p
    exact mk_mem_tail
  rw [h]
  exact (isOpen_discrete {n : ℕ | N ≤ n}).preimage (continuous_sigma fun n ↦ continuous_const)

theorem mem_nhds_top {U : Set (SCone X)} : U ∈ 𝓝 (top : SCone X) ↔ ∃ N, tail N ⊆ U := by
  constructor
  · intro hU
    obtain ⟨V, hVU, hV, htop⟩ := mem_nhds_iff.mp hU
    obtain ⟨N, hN⟩ := hV.2 htop
    refine ⟨N, ?_⟩
    rintro c (rfl | ⟨p, hp, rfl⟩)
    · exact hVU htop
    · exact hVU (hN p hp)
  · rintro ⟨N, hN⟩
    exact mem_of_superset ((isOpen_tail N).mem_nhds (top_mem_tail N)) hN

theorem isOpenEmbedding_mk : IsOpenEmbedding (mk : (Σ n, X n) → SCone X) := by
  refine .of_continuous_injective_isOpenMap continuous_mk mk_injective fun V hV ↦ ⟨?_, ?_⟩
  · rw [preimage_image_eq V mk_injective]
    exact hV
  · rintro ⟨q, -, h⟩
    exact absurd h (mk_ne_top _)

theorem nhds_mk (p : Σ n, X n) : 𝓝 (mk p) = map mk (𝓝 p) :=
  (isOpenEmbedding_mk.map_nhds_eq p).symm

/-- An embedding of the sums of the blocks which sends far blocks to far blocks, in both
directions, induces an embedding of the cones. -/
theorem isEmbedding_lift (G : (Σ n, X n) → Σ m, Y m) (hG : IsEmbedding G)
    (hC : ∀ N, ∃ M, ∀ p : Σ n, X n, M ≤ p.1 → N ≤ (G p).1)
    (hI : ∀ M, ∃ N, ∀ p : Σ n, X n, N ≤ (G p).1 → M ≤ p.1) : IsEmbedding (lift G) := by
  refine ⟨isInducing_iff_nhds.mpr ?_, Option.map_injective hG.injective⟩
  intro c
  induction c using SCone.rec with
  | htop =>
    ext U
    rw [mem_nhds_top, lift_top, mem_comap]
    constructor
    · rintro ⟨N, hN⟩
      obtain ⟨N', hN'⟩ := hI N
      refine ⟨tail N', (isOpen_tail N').mem_nhds (top_mem_tail N'), ?_⟩
      intro c hc
      induction c using SCone.rec with
      | htop => exact hN (top_mem_tail N)
      | hmk p => exact hN (mk_mem_tail.mpr (hN' p (mk_mem_tail.mp hc)))
    · rintro ⟨V, hV, hVU⟩
      obtain ⟨N', hN'⟩ := mem_nhds_top.mp hV
      obtain ⟨M, hM⟩ := hC N'
      refine ⟨M, ?_⟩
      rintro c (rfl | ⟨p, hp, rfl⟩)
      · exact hVU (hN' (top_mem_tail N'))
      · exact hVU (hN' (mk_mem_tail.mpr (hM p hp)))
  | hmk p =>
    rw [lift_mk, nhds_mk, nhds_mk, hG.isInducing.nhds_eq_comap]
    ext U
    rw [mem_map, mem_comap, mem_comap]
    constructor
    · rintro ⟨W, hW, hWU⟩
      refine ⟨mk '' W, ?_, ?_⟩
      · rw [mem_map, preimage_image_eq W mk_injective]
        exact hW
      · intro c hc
        induction c using SCone.rec with
        | htop =>
          obtain ⟨w, -, hw⟩ := hc
          exact absurd hw (mk_ne_top w)
        | hmk q =>
          obtain ⟨w, hw, hwq⟩ := hc
          have hq : G q = w := (mk_injective hwq).symm
          refine hWU ?_
          change G q ∈ W
          rw [hq]
          exact hw
    · rintro ⟨V, hV, hVU⟩
      exact ⟨mk ⁻¹' V, hV, fun q hq ↦ hVU (show lift G (mk q) ∈ V from hq)⟩

end SCone

/-- A map out of a disjoint sum is an embedding if it is an embedding on each summand and the
summand can be read off continuously from the image. -/
theorem isEmbedding_sigma_of_index {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {T : Type*}
    [TopologicalSpace T] (G : (Σ n, X n) → T) (hG : ∀ n, IsEmbedding fun x : X n ↦ G ⟨n, x⟩)
    (c : T → ℕ) (hc : Continuous c) (hcG : ∀ p : Σ n, X n, c (G p) = p.1) : IsEmbedding G := by
  have hcont : Continuous G := continuous_sigma fun n ↦ (hG n).continuous
  refine ⟨isInducing_iff_nhds.mpr ?_, ?_⟩
  · rintro ⟨n, x⟩
    refine le_antisymm (hcont.tendsto _).le_comap ?_
    intro U hU
    rw [Sigma.nhds_mk, mem_map, (hG n).isInducing.nhds_eq_comap, mem_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    rw [mem_comap]
    refine ⟨V ∩ c ⁻¹' {n}, inter_mem hV ?_, ?_⟩
    · exact ((isOpen_discrete ({n} : Set ℕ)).preimage hc).mem_nhds (hcG ⟨n, x⟩)
    · rintro ⟨n', x'⟩ ⟨h1, h2⟩
      have hn : n' = n := (hcG ⟨n', x'⟩).symm.trans h2
      subst hn
      exact hVU h1
  · rintro ⟨n, x⟩ ⟨n', x'⟩ h
    have hn : n = n' := by
      have h1 := hcG ⟨n, x⟩
      have h2 := hcG ⟨n', x'⟩
      rw [h] at h1
      exact h1.symm.trans h2
    subst hn
    rw [(hG n).injective h]

/-- The cone over countably many copies of one space. -/
abbrev Cone (X : Type u) : Type u := SCone fun _ : ℕ ↦ X

end Funktor.Open.P58
