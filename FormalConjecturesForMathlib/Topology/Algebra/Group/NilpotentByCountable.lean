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

public import FormalConjecturesForMathlib.Topology.Algebra.Group.BaireProduct

/-!
# Pointwise products of homomorphisms into nilpotent-by-countable groups

Let `K` be a group with a nilpotent normal subgroup `N` of countable index (for instance a
semidirect product of a nilpotent group and a countable group), and let `U₁, …, Uₙ` be
homomorphisms from a first-countable Baire topological group `G` to `K`. If `K` carries a group
topology and the pointwise product `x ↦ U₁ x * ⋯ * Uₙ x` is continuous on a comeagre set, then it
is continuous. Nothing is assumed about `N` as a subset of `K` (it need not be closed), and `K`
need not be separable, metrisable or nilpotent.

The proof has two parts.

* Algebra. Let `S = ⋂ᵢ Uᵢ⁻¹(N)`, a subgroup of `G`. On every left coset `c * S` the product is
  `s ↦ ∏ᵢ (Uᵢ c * Uᵢ s)`, a pointwise product of constants and of homomorphisms `S → N`. Such a
  product is a polynomial map of degree at most the nilpotency class of `N`: this is the
  Lazard–Leibman theorem for the filtration `K ≥ N = γ₀(N) ≥ γ₁(N) ≥ ⋯` (`Group.normalFiltration`;
  the lower central series is indexed from `0` as in Mathlib), which is a filtration of `K`
  because `N` is normal (`MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_const_mul`).
* Topology. The fibres of `g ↦ (Uᵢ g mod N)ᵢ` are the left cosets of `S` and there are countably
  many of them, so `S` is not meagre (`MonoidHom.not_isMeagre_iInf_comap`, through
  `exists_not_isMeagre_preimage_singleton`: in a Baire space some fibre of a map to a countable
  type is not meagre, and `IsMeagre.preimage_mul_left`: left translates of meagre sets are
  meagre). A map which is
  polynomial of bounded degree along the cosets of a non-meagre subgroup and continuous on a
  comeagre set is continuous
  (`Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual`): the proof
  that works for polynomial maps goes through, taking the differences and the translations in the
  subgroup only: the coset-constant case
  (`Group.continuous_of_coset_const_of_continuousOn_residual`), the step from continuous
  differences (`Group.continuous_of_continuous_diff_of_continuousOn_residual`) and the drop of
  degree for differences along cosets (`Group.isPolynomialMapOfDegreeLE_coset_diff`).

## Main statements

* `Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual`
* `MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_const_mul`
* `MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient`
* `MonoidHom.continuous_prod_ofFn_of_measurable_of_countable_quotient`,
  `MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_countable_quotient`,
  `MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_mk_le_continuum_of_countable_quotient`:
  the versions for Borel products and for products with the Baire property on complete metric
  groups that need not be separable.
-/

public section

open Filter Topology Set TopologicalSpace

open scoped commutatorElement

/-! ### The filtration of a group by the lower central series of a normal subgroup -/

namespace Subgroup

variable {H : Type*} [Group H]

/-- The terms of the lower central series of a normal subgroup are normal. -/
theorem normal_lowerCentralSeries (N : Subgroup H) [hN : N.Normal] (n : ℕ) :
    (N.lowerCentralSeries n).Normal := by
  induction n with
  | zero => exact hN
  | succ n ih =>
    rw [lowerCentralSeries_succ]
    infer_instance

end Subgroup

namespace Group

variable {G H : Type*} [Group G] [Group H]

/-- The filtration `F 0 = ⊤`, `F (n + 1) = γₙ(N)` of a group `H` by the lower central series of a
subgroup `N`. -/
def normalFiltration (N : Subgroup H) : ℕ → Subgroup H
  | 0 => ⊤
  | n + 1 => N.lowerCentralSeries n

theorem normalFiltration_antitone (N : Subgroup H) : Antitone (normalFiltration N) := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases n with
  | zero => exact le_top
  | succ n => exact N.lowerCentralSeries_antitone (Nat.le_succ n)

theorem normalFiltration_commutator_le (N : Subgroup H) [N.Normal] (i j : ℕ) :
    ⁅normalFiltration N i, normalFiltration N j⁆ ≤ normalFiltration N (i + j) := by
  cases i with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact le_top
    | succ j =>
      have := N.normal_lowerCentralSeries j
      exact Subgroup.commutator_le_right ⊤ (N.lowerCentralSeries j)
  | succ i =>
    cases j with
    | zero =>
      have := N.normal_lowerCentralSeries i
      exact Subgroup.commutator_le_left (N.lowerCentralSeries i) ⊤
    | succ j =>
      rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega]
      change ⁅N.lowerCentralSeries i, N.lowerCentralSeries j⁆ ≤ N.lowerCentralSeries (i + j + 1)
      rw [← Subgroup.top_subtype_lowerCentralSeries N i,
        ← Subgroup.top_subtype_lowerCentralSeries N j,
        ← Subgroup.top_subtype_lowerCentralSeries N (i + j + 1), ← Subgroup.map_commutator]
      exact Subgroup.map_mono (Subgroup.lowerCentralSeries_commutator_le i j)

theorem normalFiltration_eq_bot (N : Subgroup H) [IsNilpotent N] {k : ℕ}
    (hk : nilpotencyClass N < k) : normalFiltration N k = ⊥ := by
  cases k with
  | zero => omega
  | succ k =>
    change N.lowerCentralSeries k = ⊥
    rw [← Subgroup.top_subtype_lowerCentralSeries,
      Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega), Subgroup.map_bot]

/-- A constant map is polynomial with respect to any filtration starting at `⊤`. -/
theorem isFilteredPolynomialMap_const {F : ℕ → Subgroup H} (hF : F 0 = ⊤) (k : H) :
    IsFilteredPolynomialMap F 0 fun _ : G => k := by
  rw [IsFilteredPolynomialMap.iff_diff]
  refine ⟨fun x => by rw [hF]; exact Subgroup.mem_top _, fun h => ?_⟩
  have : Group.diff h (fun _ : G => k) = 1 := by
    funext x; simp [Group.diff]
  rw [this]
  exact IsFilteredPolynomialMap.one

end Group

namespace MonoidHom

open Group

variable {G K : Type*} [Group G] [Group K]

/-- A homomorphism with values in a subgroup `N` is polynomial with respect to the filtration of
the target by the lower central series of `N`. -/
theorem isFilteredPolynomialMap_normalFiltration (N : Subgroup K) (f : G →* K)
    (hf : ∀ x, f x ∈ N) : IsFilteredPolynomialMap (normalFiltration N) 0 f := by
  rw [IsFilteredPolynomialMap.iff_diff]
  refine ⟨fun x => Subgroup.mem_top _, fun h => ?_⟩
  rw [IsFilteredPolynomialMap.iff_diff]
  refine ⟨fun x => ?_, fun k => ?_⟩
  · have : Group.diff h (f : G → K) x = f h := by simp [Group.diff]
    rw [this]
    exact hf h
  · have : Group.diff k (Group.diff h (f : G → K)) = 1 := by
      funext x; simp only [Group.diff, map_mul, Pi.one_apply]; group
    rw [this]
    exact IsFilteredPolynomialMap.one

/-- Let `N` be a nilpotent normal subgroup of `K`. A pointwise product `x ↦ ∏ᵢ (kᵢ * Uᵢ x)` of
constants `kᵢ ∈ K` and homomorphisms `Uᵢ` with values in `N` is a polynomial map of degree at most
the nilpotency class of `N`. -/
theorem isPolynomialMapOfDegreeLE_prod_ofFn_const_mul (N : Subgroup K) [N.Normal] [IsNilpotent N]
    {n : ℕ} (U : Fin n → G →* K) (hU : ∀ i x, U i x ∈ N) (k : Fin n → K) :
    IsPolynomialMapOfDegreeLE (nilpotencyClass N)
      fun x => (List.ofFn fun i => k i * U i x).prod := by
  have hs : ∀ m, nilpotencyClass N < m → normalFiltration N m = ⊥ :=
    fun m hm => normalFiltration_eq_bot N hm
  have hmul : ∀ i, IsFilteredPolynomialMap (normalFiltration N) 0
      ((fun _ : G => k i) * (U i : G → K)) := fun i =>
    IsFilteredPolynomialMap.mul (normalFiltration_antitone N) (normalFiltration_commutator_le N) hs
      (isFilteredPolynomialMap_const rfl (k i)) ((U i).isFilteredPolynomialMap_normalFiltration N
        (hU i))
  have h := IsFilteredPolynomialMap.list_prod (normalFiltration_antitone N)
    (normalFiltration_commutator_le N) hs
    (List.ofFn fun i => (fun _ : G => k i) * (U i : G → K))
    (fun φ hφ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
      exact hmul i)
  have e : (fun x => (List.ofFn fun i => k i * U i x).prod) =
      (List.ofFn fun i => (fun _ : G => k i) * (U i : G → K)).prod := by
    funext x
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  rw [e]
  exact h.isPolynomialMapOfDegreeLE (hs _ (by omega))

end MonoidHom

/-! ### Continuity of maps that are polynomial along the cosets of a non-meagre subgroup -/

section Coset

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  [FirstCountableTopology G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

omit [IsTopologicalGroup G] [BaireSpace G] [FirstCountableTopology G] in
/-- A comeagre set meets every non-meagre subgroup. -/
private theorem exists_mem_subgroup_of_mem_residual {S : Subgroup G} (hS : ¬ IsMeagre (S : Set G))
    {C : Set G} (hC : C ∈ residual G) : ∃ g ∈ S, g ∈ C := by
  by_contra hcon
  refine hS (IsMeagre.mono (s := Cᶜ) (fun g hg hgC => hcon ⟨g, hg, hgC⟩) ?_)
  change Cᶜᶜ ∈ residual G
  rwa [compl_compl]

omit [BaireSpace G] [FirstCountableTopology G] [IsTopologicalGroup H] in
/-- Left translates of a comeagre set are comeagre. -/
private theorem setOf_mul_mem_residual {C : Set G} (hC : C ∈ residual G) (a : G) :
    {g | a * g ∈ C} ∈ residual G := by
  have h : C ∈ (residual G).map (Homeomorph.mulLeft a) := by
    rw [(Homeomorph.mulLeft a).residual_map_eq]; exact hC
  exact h

omit [BaireSpace G] [FirstCountableTopology G] [IsTopologicalGroup H] in
/-- Right translates of a comeagre set are comeagre. -/
private theorem setOf_mul_right_mem_residual {C : Set G} (hC : C ∈ residual G) (a : G) :
    {g | g * a ∈ C} ∈ residual G := by
  have h : C ∈ (residual G).map (Homeomorph.mulRight a) := by
    rw [(Homeomorph.mulRight a).residual_map_eq]; exact hC
  exact h

omit [BaireSpace G] [FirstCountableTopology G] [Group H] [IsTopologicalGroup H] in
/-- A convergent sequence and its limit are translated into a comeagre set `C` by one element `g`
of a non-meagre subgroup; if `φ` is continuous on `C`, then `φ (u k * g) → φ (p * g)`. -/
private theorem exists_mem_tendsto_mul_of_continuousOn_residual {S : Subgroup G}
    (hS : ¬ IsMeagre (S : Set G)) {φ : G → H} {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn φ C) {u : ℕ → G} {p : G} (hu : Tendsto u atTop (𝓝 p)) :
    ∃ g ∈ S, Tendsto (fun k => φ (u k * g)) atTop (𝓝 (φ (p * g))) := by
  have hall : {g | p * g ∈ C} ∩ ⋂ k, {g | u k * g ∈ C} ∈ residual G :=
    inter_mem (setOf_mul_mem_residual hC p)
      (countable_iInter_mem.mpr fun k => setOf_mul_mem_residual hC (u k))
  obtain ⟨g, hgS, hg1, hg2⟩ := exists_mem_subgroup_of_mem_residual hS hall
  exact ⟨g, hgS, (hcont (p * g) hg1).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hu.mul_const g, Eventually.of_forall fun k => Set.mem_iInter.mp hg2 k⟩)⟩

omit [BaireSpace G] [Group H] [IsTopologicalGroup H] in
/-- Let `S` be a non-meagre subgroup of a first-countable topological group `G` and let `φ` be
constant along the left cosets of `S`. If the restriction of `φ` to some comeagre set is
continuous, then `φ` is continuous. -/
theorem Group.continuous_of_coset_const_of_continuousOn_residual {S : Subgroup G}
    (hS : ¬ IsMeagre (S : Set G)) {φ : G → H} (hconst : ∀ c : G, ∀ g ∈ S, φ (c * g) = φ c)
    {C : Set G} (hC : C ∈ residual G) (hcont : ContinuousOn φ C) : Continuous φ := by
  refine continuous_iff_seqContinuous.2 fun u p hu => ?_
  obtain ⟨g, hgS, h1⟩ := exists_mem_tendsto_mul_of_continuousOn_residual hS hC hcont hu
  rw [hconst p g hgS] at h1
  exact h1.congr fun k => hconst (u k) g hgS

omit [BaireSpace G] in
/-- Let `S` be a non-meagre subgroup of a first-countable topological group `G`, and let
`φ : G → H` be a map into a topological group whose differences `x ↦ (φ x)⁻¹ * φ (x * h)` in all
directions `h ∈ S` are continuous. If the restriction of `φ` to some comeagre set is continuous,
then `φ` is continuous. -/
theorem Group.continuous_of_continuous_diff_of_continuousOn_residual {S : Subgroup G}
    (hS : ¬ IsMeagre (S : Set G)) {φ : G → H}
    (hD : ∀ h ∈ S, Continuous fun x => (φ x)⁻¹ * φ (x * h)) {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn φ C) : Continuous φ := by
  refine continuous_iff_seqContinuous.2 fun u p hu => ?_
  obtain ⟨g, hgS, h1⟩ := exists_mem_tendsto_mul_of_continuousOn_residual hS hC hcont hu
  have h2 := ((hD g⁻¹ (S.inv_mem hgS)).tendsto (p * g)).comp (hu.mul_const g)
  simpa [Function.comp_def] using h1.mul h2

omit [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] [FirstCountableTopology G]
  [TopologicalSpace H] [IsTopologicalGroup H] in
/-- If `s ↦ φ (c * s)` is polynomial of degree at most `d + 1` on a subgroup `S` for every `c`,
then for `h ∈ S` the difference `s ↦ (φ (c * s))⁻¹ * φ (c * s * h)` is polynomial of degree at
most `d` on `S` for every `c`. -/
theorem Group.isPolynomialMapOfDegreeLE_coset_diff {S : Subgroup G} {d : ℕ} {φ : G → H}
    (hφ : ∀ c : G, Group.IsPolynomialMapOfDegreeLE (d + 1) fun s : S => φ (c * s)) {h : G}
    (hh : h ∈ S) (c : G) :
    Group.IsPolynomialMapOfDegreeLE d fun s : S => (φ (c * s))⁻¹ * φ (c * s * h) := by
  have e : (fun s : S => (φ (c * s))⁻¹ * φ (c * s * h)) =
      fun s : S => (φ (c * s))⁻¹ * φ (c * ((s * ⟨h, hh⟩ : S) : G)) := by
    funext s
    simp [mul_assoc]
  rw [e]
  exact hφ c ⟨h, hh⟩

omit [BaireSpace G] in
/-- Let `S` be a non-meagre subgroup of a first-countable topological group `G`, and let
`φ : G → H` be a map into a topological group such that, for every `c`, the map `s ↦ φ (c * s)` on
`S` is polynomial of degree at most `d`. If the restriction of `φ` to some comeagre set is
continuous, then `φ` is continuous. For `S = ⊤` this is
`Group.IsPolynomialMapOfDegreeLE.continuous_of_continuousOn_residual`. -/
theorem Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual
    {S : Subgroup G} (hS : ¬ IsMeagre (S : Set G)) {d : ℕ} {φ : G → H}
    (hφ : ∀ c : G, Group.IsPolynomialMapOfDegreeLE d fun s : S => φ (c * s)) {C : Set G}
    (hC : C ∈ residual G) (hcont : ContinuousOn φ C) : Continuous φ := by
  induction d generalizing φ C with
  | zero =>
    exact Group.continuous_of_coset_const_of_continuousOn_residual hS
      (fun c g hg => by simpa using hφ c ⟨g, hg⟩ 1) hC hcont
  | succ d ih =>
    -- every difference in a direction of `S` is continuous
    refine Group.continuous_of_continuous_diff_of_continuousOn_residual hS
      (fun h hh => ?_) hC hcont
    exact ih (Group.isPolynomialMapOfDegreeLE_coset_diff hφ hh)
      (inter_mem hC (setOf_mul_right_mem_residual hC h))
      (((hcont.mono inter_subset_left).inv).mul
        (hcont.comp (continuous_mul_const h).continuousOn fun x hx => hx.2))

end Coset

/-! ### Meagre sets in Baire spaces and topological groups -/

/-- In a nonempty Baire space, some fibre of a map to a countable type is not meagre. -/
theorem exists_not_isMeagre_preimage_singleton {X ι : Type*} [TopologicalSpace X] [BaireSpace X]
    [Nonempty X] [Countable ι] (f : X → ι) : ∃ i, ¬ IsMeagre (f ⁻¹' {i}) := by
  by_contra! h
  refine not_isMeagre_of_isOpen (isOpen_univ (X := X)) univ_nonempty ?_
  simpa only [← preimage_iUnion, iUnion_of_singleton, preimage_univ] using isMeagre_iUnion h

/-- A left translate of a meagre subset of a topological group is meagre. -/
theorem IsMeagre.preimage_mul_left {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {s : Set G} (hs : IsMeagre s) (a : G) :
    IsMeagre ((fun g => a * g) ⁻¹' s) :=
  hs.preimage_of_isOpenMap (continuous_const_mul a) (isOpenMap_mul_left a)

/-! ### Products of homomorphisms into a nilpotent-by-countable group -/

section Countable

variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G]
  [Group K]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BaireSpace G] in
private theorem mem_iInf_comap_of_eq (N : Subgroup K) {n : ℕ} (U : Fin n → G →* K)
    {g g₀ : G}
    (h : (fun i => (U i g : K ⧸ N)) = fun i => (U i g₀ : K ⧸ N)) :
    g₀⁻¹ * g ∈ ⨅ i, N.comap (U i) := by
  rw [Subgroup.mem_iInf]
  intro i
  rw [Subgroup.mem_comap, map_mul, map_inv]
  exact QuotientGroup.eq.1 (congrFun h i).symm

/-- If `N` is a subgroup of countable index in `K`, then for homomorphisms `U₁, …, Uₙ : G → K`
from a Baire topological group the subgroup `⋂ᵢ Uᵢ⁻¹(N)` is not meagre. -/
theorem MonoidHom.not_isMeagre_iInf_comap (N : Subgroup K) [Countable (K ⧸ N)] {n : ℕ}
    (U : Fin n → G →* K) : ¬ IsMeagre ((⨅ i, N.comap (U i) : Subgroup G) : Set G) := by
  intro hS
  -- some fibre of `g ↦ (Uᵢ g mod N)ᵢ` is not meagre, but every fibre lies in a translate of `S`
  obtain ⟨q, hq⟩ := exists_not_isMeagre_preimage_singleton fun g (i : Fin n) => (U i g : K ⧸ N)
  rcases eq_empty_or_nonempty ((fun g (i : Fin n) => (U i g : K ⧸ N)) ⁻¹' {q})
    with he | ⟨g₀, hg₀⟩
  · exact hq (he ▸ IsMeagre.empty)
  refine hq ((hS.preimage_mul_left g₀⁻¹).mono fun g hg => mem_iInf_comap_of_eq N U ?_)
  rw [mem_preimage, mem_singleton_iff] at hg hg₀
  rw [hg, hg₀]

variable [FirstCountableTopology G] [TopologicalSpace K] [IsTopologicalGroup K]

/-- Let `N` be a nilpotent normal subgroup of countable index in a topological group `K`. A
pointwise product of finitely many homomorphisms from a first-countable Baire topological group to
`K` is continuous if its restriction to some comeagre set is continuous. Neither group is assumed
separable, and `N` need not be closed. -/
theorem MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient
    (N : Subgroup K) [N.Normal] [Group.IsNilpotent N] [Countable (K ⧸ N)] {n : ℕ}
    (U : Fin n → G →* K) {C : Set G} (hC : C ∈ residual G)
    (hcont : ContinuousOn (fun x => (List.ofFn fun i => U i x).prod) C) :
    Continuous fun x => (List.ofFn fun i => U i x).prod := by
  refine Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual
    (S := ⨅ i, N.comap (U i)) (d := Group.nilpotencyClass N)
    (MonoidHom.not_isMeagre_iInf_comap N U) (fun c => ?_) hC hcont
  have h := MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_const_mul N
    (fun i => (U i).comp (⨅ i, N.comap (U i) : Subgroup G).subtype)
    (fun i x => by
      have := Subgroup.mem_iInf.1 x.2 i
      simpa using this)
    (fun i => U i c)
  have e : (fun s : (⨅ i, N.comap (U i) : Subgroup G) =>
      (List.ofFn fun i => U i (c * s)).prod) =
      fun s : (⨅ i, N.comap (U i) : Subgroup G) => (List.ofFn fun i =>
        U i c * (U i).comp (⨅ i, N.comap (U i) : Subgroup G).subtype s).prod := by
    funext s
    simp
  rw [e]
  exact h

end Countable

section Complete

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]

/-- A Borel pointwise product of finitely many homomorphisms from a complete metric group to a
metric group with a nilpotent normal subgroup of countable index is continuous. Neither group is
assumed separable, and the homomorphisms themselves are not assumed measurable. -/
theorem MonoidHom.continuous_prod_ofFn_of_measurable_of_countable_quotient [MeasurableSpace G]
    [BorelSpace G] {K : Type*} [Group K] [MetricSpace K] [IsTopologicalGroup K]
    [MeasurableSpace K] [OpensMeasurableSpace K] (N : Subgroup K) [N.Normal]
    [Group.IsNilpotent N] [Countable (K ⧸ N)] {n : ℕ} (U : Fin n → G →* K)
    (hU : Measurable fun x => (List.ofFn fun i => U i x).prod) :
    Continuous fun x => (List.ofFn fun i => U i x).prod :=
  continuous_of_measurable_of_forall_separable_subgroup hU fun S hSc _ C hC hCc => by
    have : CompleteSpace S := hSc.completeSpace_coe
    exact MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient N
      (fun i => (U i).comp S.subtype) hC hCc

variable {K : Type*} [Group K] [PseudoMetricSpace K] [IsTopologicalGroup K]

/-- A pointwise product of finitely many homomorphisms from a complete metric group to a group
with a pseudometric topology and a nilpotent normal subgroup of countable index is continuous if
its restriction to every closed separable subgroup has the Baire property. Neither group is
assumed separable, and nothing is assumed about the homomorphisms themselves. -/
theorem MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_countable_quotient (N : Subgroup K)
    [N.Normal] [Group.IsNilpotent N] [Countable (K ⧸ N)] {n : ℕ} (U : Fin n → G →* K)
    (hU : ∀ S : Subgroup G, IsClosed (S : Set G) → IsSeparable (S : Set G) →
      ∀ O : Set K, IsOpen O →
        BaireMeasurableSet ((fun x : S => (List.ofFn fun i => U i x).prod) ⁻¹' O)) :
    Continuous fun x => (List.ofFn fun i => U i x).prod :=
  continuous_of_baireMeasurable_of_forall_separable_subgroup hU fun S hSc _ C hC hCc => by
    have : CompleteSpace S := hSc.completeSpace_coe
    exact MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient N
      (fun i => (U i).comp S.subtype) hC hCc

end Complete

section Continuum

open Cardinal

universe u

variable {G : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  {K : Type*} [Group K] [PseudoMetricSpace K] [IsTopologicalGroup K]

/-- A pointwise product of finitely many homomorphisms from a complete metric group with at most
continuum many elements to a group with a pseudometric topology and a nilpotent normal subgroup of
countable index is continuous if it has the Baire property. Neither group is assumed separable. -/
theorem MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_mk_le_continuum_of_countable_quotient
    (hG : #G ≤ 𝔠) (N : Subgroup K) [N.Normal] [Group.IsNilpotent N] [Countable (K ⧸ N)] {n : ℕ}
    (U : Fin n → G →* K)
    (hU : ∀ O : Set K, IsOpen O →
      BaireMeasurableSet ((fun x => (List.ofFn fun i => U i x).prod) ⁻¹' O)) :
    Continuous fun x => (List.ofFn fun i => U i x).prod := by
  obtain ⟨C, hC, hCc⟩ := exists_mem_residual_continuousOn_of_mk_le_continuum hG hU
  exact MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient N U hC hCc

end Continuum
