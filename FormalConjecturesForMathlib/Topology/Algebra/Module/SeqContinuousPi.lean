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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.Disjointed
public import Mathlib.Order.Filter.CountableInter
public import Mathlib.Topology.Sequences
public import FormalConjecturesForMathlib.Order.Filter.Ultrafilter.CountableInter

/-!
# Sequentially continuous linear functionals on `ι → ℝ`

We characterise the sequentially continuous linear functionals `f : (ι → ℝ) →ₗ[ℝ] ℝ`, where
`ι → ℝ` carries the product topology (so convergence of sequences is pointwise convergence).

Every finite combination `x ↦ ∑ t ∈ s, a t * x t` of evaluations is continuous. Conversely
(Mazur's theorem [Ma52], stated by Banach and Mazur as Problem 10 of the Scottish Book), if every
countably complete ultrafilter on `ι` is principal, every sequentially continuous linear
functional is such a finite combination. The hypothesis is also
necessary: the limit along a nonprincipal countably complete ultrafilter
(`Ultrafilter.eventualValueₗ`) is sequentially continuous but not a finite combination. In ZFC the
hypothesis holds whenever `#ι ≤ 𝔠`, in particular for countable `ι`; it fails when `#ι` is at
least a measurable cardinal. A related result is Mackey's theorem [Mac44] that `ι → ℝ` is
bornological exactly under this hypothesis (Mackey–Ulam).

## Proof

Let `g` be sequentially continuous and linear and put `m A = g (1_A)`.
* No sequence of pairwise disjoint sets has `m (Pₖ) ≠ 0` for all `k`: otherwise the partial sums
  of `∑ₖ 1_{Pₖ} / m (Pₖ)` converge pointwise, but their values under `g` tend to `∞`. Hence some
  `A` with `m A ≠ 0` cannot be split into two parts of nonzero `m`, and (with `Pₖ = {tₖ}`) only
  finitely many `g (eₜ)` are nonzero.
* If `g` vanishes on point masses, such an `A` yields the countably complete ultrafilter
  `{C | m (A ∩ C) = m A}` without singletons. So under the hypothesis `m = 0`, and then `g`
  vanishes on functions with values in `ℤ / (n + 1)` and on their pointwise limits, i.e. `g = 0`.
* In general subtract the finitely many point masses of `g`.

## Main results

* `seqContinuous_pi_iff`: sequential continuity on a product is sequential continuity for pointwise
  convergence.
* `LinearMap.finite_setOf_apply_single_ne_zero`: a sequentially continuous functional has finitely
  many nonzero values on the standard basis; via `LinearMap.not_forall_apply_single_ne_zero` (the
  values on `e_{tₖ}` for injective `tₖ` are not all nonzero), the case `Pₖ = {tₖ}` of
  `LinearMap.not_forall_apply_indicator_ne_zero`, using
  `Function.Injective.pairwise_disjoint_singleton`.
* `LinearMap.eq_zero_of_seqContinuous_of_forall_indicator`: `g = 0` once `g (1_A) = 0` for all `A`;
  via `LinearMap.apply_comp_eq_zero_of_forall_indicator` (then `g` vanishes on functions with
  countably many values) and `tendsto_intFloor_mul_div_add_one` (`⌊(n + 1) a⌋ / (n + 1) → a`).
* `LinearMap.exists_apply_indicator_ne_zero_unsplittable`: some `A` with `g (1_A) ≠ 0` cannot be
  split; via `Set.exists_pairwise_disjoint_of_forall_exists_sdiff` (a property preserved by
  splitting yields pairwise disjoint sets with that property) and
  `Set.pairwise_disjoint_of_succ_eq_sdiff` (pieces peeled off successively are disjoint).
* `LinearMap.unsplittableUltrafilter`: the countably complete ultrafilter
  `{C | g (1_{A ∩ C}) = g (1_A)}` of a set `A` that cannot be split into two parts of nonzero
  `g (1_·)`.
* `LinearMap.exists_finset_eq_sum_of_seqContinuous`: Mazur's theorem, under the hypothesis that
  every countably complete ultrafilter on `ι` is principal. The reduction to functionals vanishing
  on point masses subtracts the finitely many point masses: `LinearMap.sub_sum_smul_proj_apply`,
  `LinearMap.seqContinuous_sub_sum_smul_proj`, `LinearMap.sub_sum_smul_proj_apply_single`.
* `exists_singleton_mem_of_forall_seqContinuous`: the converse.
* `LinearMap.exists_finset_eq_sum_of_seqContinuous_of_injective`,
  `LinearMap.exists_finset_eq_sum_of_seqContinuous_of_countable`: the cases `#ι ≤ 𝔠` and countable.

## References

* S. Banach, S. Mazur, Problem 10 of the Scottish Book.
* [Ma52] S. Mazur, *On continuous mappings on Cartesian products*, Fund. Math. 39 (1952), 229–238.
* [Mac44] G. W. Mackey, *Equivalence of a problem in measure theory to a problem in the theory of
  vector lattices*, Bull. Amer. Math. Soc. 50 (1944), 719–722.
-/

@[expose] public section

open Filter Topology Finset Function

universe u

variable {ι X Y : Type*}

/-- On a product, sequential continuity is continuity along pointwise convergent sequences. -/
theorem seqContinuous_pi_iff [TopologicalSpace X] [TopologicalSpace Y] {F : (ι → X) → Y} :
    SeqContinuous F ↔ ∀ (x : ℕ → ι → X) (y : ι → X),
      (∀ t, Tendsto (fun n ↦ x n t) atTop (𝓝 (y t))) → Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) :=
  ⟨fun h _ _ hxy ↦ h (tendsto_pi_nhds.2 hxy), fun h _ _ hxy ↦ h _ _ (tendsto_pi_nhds.1 hxy)⟩

theorem SeqContinuous.tendsto_of_forall_tendsto_apply [TopologicalSpace X] [TopologicalSpace Y]
    {F : (ι → X) → Y} (hF : SeqContinuous F) {x : ℕ → ι → X} {y : ι → X}
    (h : ∀ t, Tendsto (fun n ↦ x n t) atTop (𝓝 (y t))) :
    Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F y)) :=
  seqContinuous_pi_iff.1 hF x y h

namespace Set

theorem sum_indicator_smul_apply_of_mem (P : ℕ → Set ι) (hP : Pairwise (Disjoint on P))
    (c : ℕ → ℝ) {u : ι} {k₀ : ℕ} (hu : u ∈ P k₀) {N : ℕ} (hN : k₀ < N) :
    (∑ k ∈ Finset.range N, c k • (P k).indicator (1 : ι → ℝ)) u = c k₀ := by
  rw [Finset.sum_apply, Finset.sum_eq_single k₀]
  · simp [Set.indicator_of_mem hu]
  · intro k _ hk
    have : u ∉ P k := fun h ↦ Set.disjoint_left.1 (hP hk) h hu
    simp [Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_range.2 hN) h

theorem sum_indicator_smul_apply_of_forall_notMem (P : ℕ → Set ι) (c : ℕ → ℝ) {u : ι}
    (hu : ∀ k, u ∉ P k) (N : ℕ) :
    (∑ k ∈ Finset.range N, c k • (P k).indicator (1 : ι → ℝ)) u = 0 := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun k _ ↦ by simp [Set.indicator_of_notMem (hu k)]

open Classical in
/-- The pointwise sum `∑ₖ cₖ 1_{Pₖ}` of a sequence of indicators of pairwise disjoint sets: the
value at `u` is `cₖ` for the first `k` with `u ∈ Pₖ`, and `0` if there is none. -/
noncomputable def disjointIndicatorSum (P : ℕ → Set ι) (c : ℕ → ℝ) (u : ι) : ℝ :=
  if h : ∃ k, u ∈ P k then c (Nat.find h) else 0

theorem disjointIndicatorSum_of_mem {P : ℕ → Set ι} (hP : Pairwise (Disjoint on P)) (c : ℕ → ℝ)
    {u : ι} {k : ℕ} (hu : u ∈ P k) : disjointIndicatorSum P c u = c k := by
  classical
  have h : ∃ k, u ∈ P k := ⟨k, hu⟩
  rw [disjointIndicatorSum, dif_pos h]
  congr 1
  by_contra hne
  exact Set.disjoint_left.1 (hP hne) (Nat.find_spec h) hu

theorem disjointIndicatorSum_of_forall_notMem (P : ℕ → Set ι) (c : ℕ → ℝ) {u : ι}
    (hu : ∀ k, u ∉ P k) : disjointIndicatorSum P c u = 0 := by
  rw [disjointIndicatorSum, dif_neg (by simpa using hu)]

/-- For pairwise disjoint `Pₖ`, the partial sums of `∑ₖ cₖ 1_{Pₖ}` converge pointwise. -/
theorem tendsto_sum_indicator_smul (P : ℕ → Set ι) (hP : Pairwise (Disjoint on P)) (c : ℕ → ℝ)
    (u : ι) :
    Tendsto (fun N ↦ (∑ k ∈ Finset.range N, c k • (P k).indicator (1 : ι → ℝ)) u) atTop
      (𝓝 (disjointIndicatorSum P c u)) := by
  by_cases h : ∃ k, u ∈ P k
  · obtain ⟨k₀, hk₀⟩ := h
    rw [disjointIndicatorSum_of_mem hP c hk₀]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop k₀] with N hN
    exact (sum_indicator_smul_apply_of_mem P hP c hk₀ hN).symm
  · simp only [not_exists] at h
    rw [disjointIndicatorSum_of_forall_notMem P c h]
    exact tendsto_const_nhds.congr' (Eventually.of_forall fun N ↦
      (sum_indicator_smul_apply_of_forall_notMem P c h N).symm)

/-- The singletons `{f i}` of an injective family are pairwise disjoint. -/
theorem _root_.Function.Injective.pairwise_disjoint_singleton {α β : Type*} {f : α → β}
    (hf : Injective f) : Pairwise (Disjoint on fun i ↦ ({f i} : Set β)) := fun _ _ hij ↦
  Set.disjoint_singleton.2 (hf.ne hij)

/- ### Peeling off pieces -/

/-- If each `Rₙ₊₁` is obtained from `Rₙ` by removing a piece `Pₙ ⊆ Rₙ`, the pieces `Pₙ` are pairwise
disjoint. -/
theorem pairwise_disjoint_of_succ_eq_sdiff {α : Type*} {R P : ℕ → Set α} (hPR : ∀ n, P n ⊆ R n)
    (hR : ∀ n, R (n + 1) = R n \ P n) : Pairwise (Disjoint on P) := by
  have hanti : Antitone R := antitone_nat_of_succ_le fun n ↦ (hR n).symm ▸ Set.sdiff_subset
  refine (pairwise_disjoint_on P).2 fun i j hij ↦ Set.disjoint_left.2 fun u hi hj ↦ ?_
  have hu : u ∈ R (i + 1) := hanti (Nat.succ_le_of_lt hij) (hPR j hj)
  rw [hR] at hu
  exact hu.2 hi

/-- If a property `p` of sets holds for `A₀`, and every set with `p` splits into two parts with `p`,
then there are pairwise disjoint sets `P₀, P₁, …`, all with `p`. -/
theorem exists_pairwise_disjoint_of_forall_exists_sdiff {α : Type*} {p : Set α → Prop}
    {A₀ : Set α} (h₀ : p A₀) (h : ∀ A, p A → ∃ B ⊆ A, p B ∧ p (A \ B)) :
    ∃ P : ℕ → Set α, Pairwise (Disjoint on P) ∧ ∀ n, p (P n) := by
  choose piece piece_sub piece_p rest_p using fun A : {A // p A} ↦ h A.1 A.2
  let R : ℕ → {A // p A} := fun n ↦ (fun A ↦ ⟨A.1 \ piece A, rest_p A⟩)^[n] ⟨A₀, h₀⟩
  refine ⟨fun n ↦ piece (R n), pairwise_disjoint_of_succ_eq_sdiff (R := fun n ↦ (R n).1)
    (fun n ↦ piece_sub (R n)) fun n ↦ ?_, fun n ↦ piece_p (R n)⟩
  simp only [R, Function.iterate_succ_apply']

end Set

open Set

namespace LinearMap

variable (g : (ι → ℝ) →ₗ[ℝ] ℝ)

theorem sum_single_smul_apply [DecidableEq ι] (T : Finset ι) (c : ι → ℝ) (u : ι) :
    (∑ t ∈ T, c t • (Pi.single t 1 : ι → ℝ)) u = if u ∈ T then c u else 0 := by
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
    mul_zero]
  exact Finset.sum_ite_eq T u c

/-- For a sequentially continuous linear functional `g`, no sequence of pairwise disjoint sets has
`g (1_{Pₖ}) ≠ 0` for every `k`. -/
theorem not_forall_apply_indicator_ne_zero (hg : SeqContinuous g) (P : ℕ → Set ι)
    (hP : Pairwise (Disjoint on P)) : ¬ ∀ k, g ((P k).indicator 1) ≠ 0 := by
  intro hne
  let c : ℕ → ℝ := fun k ↦ 1 / g ((P k).indicator 1)
  let s : ℕ → ι → ℝ := fun N ↦ ∑ k ∈ Finset.range N, c k • (P k).indicator 1
  have hlim := hg.tendsto_of_forall_tendsto_apply (Set.tendsto_sum_indicator_smul P hP c)
  have hval : ∀ N, g (s N) = N := by
    intro N
    simp only [s, map_sum, map_smul, smul_eq_mul, c]
    rw [Finset.sum_congr rfl fun k _ ↦ one_div_mul_cancel (hne k)]
    simp
  have htop : Tendsto (fun N ↦ g (s N)) atTop atTop := by
    simp_rw [hval]
    exact tendsto_natCast_atTop_atTop
  exact not_tendsto_nhds_of_tendsto_atTop htop _ hlim

/-- For a sequentially continuous linear functional `g` and an injective sequence `tₖ`, the
values `g (e_{tₖ})` on the standard basis cannot all be nonzero. -/
theorem not_forall_apply_single_ne_zero [DecidableEq ι] (hg : SeqContinuous g) {t : ℕ → ι}
    (ht : Injective t) : ¬ ∀ k, g (Pi.single (t k) 1) ≠ 0 := by
  simpa only [Set.indicator_singleton, Pi.one_apply] using
    not_forall_apply_indicator_ne_zero g hg _ ht.pairwise_disjoint_singleton

/-- A sequentially continuous linear functional on `ι → ℝ` is nonzero on only finitely many
vectors of the standard basis. -/
theorem finite_setOf_apply_single_ne_zero [DecidableEq ι] (hg : SeqContinuous g) :
    {t | g (Pi.single t 1) ≠ 0}.Finite := by
  by_contra hinf
  let e := Set.Infinite.natEmbedding _ hinf
  exact not_forall_apply_single_ne_zero g hg (t := fun k ↦ (e k : ι))
    (fun a b h ↦ e.injective (Subtype.ext h)) fun k ↦ (e k).2

theorem apply_indicator_eq_add_sdiff {A B : Set ι} (hBA : B ⊆ A) :
    g (A.indicator 1) = g (B.indicator 1) + g ((A \ B).indicator 1) := by
  rw [← map_add]
  congr 1
  ext u
  by_cases hB : u ∈ B
  · simp [Set.indicator_of_mem (hBA hB), hB]
  · by_cases hA : u ∈ A
    · simp [hA, hB]
    · simp [Set.indicator_of_notMem hB, hA]

/-- For sequentially continuous `g`, the set function `A ↦ g (1_A)` vanishes on a countable
disjoint union of sets on which it vanishes. -/
theorem apply_indicator_iUnion_eq_zero (hg : SeqContinuous g) (P : ℕ → Set ι)
    (hP : Pairwise (Disjoint on P)) (h0 : ∀ k, g ((P k).indicator 1) = 0) :
    g ((⋃ k, P k).indicator 1) = 0 := by
  classical
  have hlim := hg.tendsto_of_forall_tendsto_apply (Set.tendsto_sum_indicator_smul P hP (fun _ ↦ 1))
  have hfun : disjointIndicatorSum P (fun _ ↦ (1 : ℝ)) = (⋃ k, P k).indicator 1 := by
    ext u
    by_cases h : ∃ k, u ∈ P k
    · obtain ⟨k, hk⟩ := h
      rw [disjointIndicatorSum_of_mem hP _ hk, Set.indicator_of_mem (Set.mem_iUnion.2 ⟨k, hk⟩)]
      rfl
    · simp only [not_exists] at h
      rw [disjointIndicatorSum_of_forall_notMem P _ h, Set.indicator_of_notMem (by simpa using h)]
  rw [hfun] at hlim
  have hval : ∀ N, g (∑ k ∈ Finset.range N, (fun _ ↦ (1 : ℝ)) k • (P k).indicator 1) = 0 := by
    intro N
    simp [map_sum, h0]
  simp_rw [hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/- ### Approximation by functions with countably many values -/

end LinearMap

/-- The lower approximations `⌊(n + 1) a⌋ / (n + 1)` of a real number `a` tend to `a`. -/
theorem tendsto_intFloor_mul_div_add_one (a : ℝ) :
    Tendsto (fun n : ℕ ↦ (⌊((n : ℝ) + 1) * a⌋ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 a) := by
  have hpos : ∀ n : ℕ, (0 : ℝ) < (n : ℝ) + 1 := fun n ↦ by positivity
  have hlow : ∀ n : ℕ, a - 1 / ((n : ℝ) + 1) ≤ (⌊((n : ℝ) + 1) * a⌋ : ℝ) / ((n : ℝ) + 1) := by
    intro n
    have h1 := Int.lt_floor_add_one (((n : ℝ) + 1) * a)
    have h2 : a - 1 / ((n : ℝ) + 1) = (((n : ℝ) + 1) * a - 1) / ((n : ℝ) + 1) := by
      rw [sub_div, mul_div_cancel_left₀ _ (hpos n).ne']
    rw [h2]
    exact div_le_div_of_nonneg_right (by linarith) (hpos n).le
  have hup : ∀ n : ℕ, (⌊((n : ℝ) + 1) * a⌋ : ℝ) / ((n : ℝ) + 1) ≤ a := by
    intro n
    have := Int.floor_le (((n : ℝ) + 1) * a)
    rw [div_le_iff₀ (hpos n)]
    linarith
  have hl : Tendsto (fun n : ℕ ↦ a - 1 / ((n : ℝ) + 1)) atTop (𝓝 a) := by
    simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds hlow hup

namespace LinearMap

variable (g : (ι → ℝ) →ₗ[ℝ] ℝ)

/-- A sequentially continuous linear functional on `ι → ℝ` vanishing on all indicator functions
vanishes on every function `c ∘ φ` with `φ : ι → ℕ`, i.e. on every function with countably many
values. -/
theorem apply_comp_eq_zero_of_forall_indicator (hg : SeqContinuous g)
    (h0 : ∀ A : Set ι, g (A.indicator 1) = 0) (φ : ι → ℕ) (c : ℕ → ℝ) : g (c ∘ φ) = 0 := by
  let P : ℕ → Set ι := fun k ↦ φ ⁻¹' {k}
  have hP : Pairwise (Disjoint on P) := fun i j hij ↦
    Set.disjoint_left.2 fun u (hi : φ u = i) (hj : φ u = j) ↦ hij (hi.symm.trans hj)
  have hlim := hg.tendsto_of_forall_tendsto_apply (Set.tendsto_sum_indicator_smul P hP c)
  have hfun : disjointIndicatorSum P c = c ∘ φ := funext fun u ↦
    disjointIndicatorSum_of_mem hP c (Set.mem_preimage.2 (Set.mem_singleton (φ u)))
  have hval : ∀ N, g (∑ k ∈ Finset.range N, c k • (P k).indicator 1) = 0 := by
    intro N
    simp [map_sum, h0]
  simp_rw [hfun, hval] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- A sequentially continuous linear functional on `ι → ℝ` vanishing on all indicator functions
vanishes. -/
theorem eq_zero_of_seqContinuous_of_forall_indicator (hg : SeqContinuous g)
    (h0 : ∀ A : Set ι, g (A.indicator 1) = 0) (x : ι → ℝ) : g x = 0 := by
  let e : ℕ ≃ ℤ := Equiv.intEquivNat.symm
  -- `y n` takes values in `ℤ / (n + 1)` and converges to `x`.
  have hy : ∀ n : ℕ, g (fun u ↦ (⌊((n : ℝ) + 1) * x u⌋ : ℝ) / ((n : ℝ) + 1)) = 0 := fun n ↦ by
    simpa [Function.comp_def, e] using apply_comp_eq_zero_of_forall_indicator g hg h0
      (fun u ↦ e.symm ⌊((n : ℝ) + 1) * x u⌋) (fun k ↦ (e k : ℝ) / ((n : ℝ) + 1))
  have hlim := hg.tendsto_of_forall_tendsto_apply fun u ↦ tendsto_intFloor_mul_div_add_one (x u)
  simp only [hy] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- If `g (1_{A₀}) ≠ 0`, some set `A` with `g (1_A) ≠ 0` cannot be split into two parts on which
`A ↦ g (1_A)` is nonzero. -/
theorem exists_apply_indicator_ne_zero_unsplittable (hg : SeqContinuous g) {A₀ : Set ι}
    (h₀ : g (A₀.indicator 1) ≠ 0) :
    ∃ A : Set ι, g (A.indicator 1) ≠ 0 ∧
      ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0 := by
  by_contra hcon
  push Not at hcon
  obtain ⟨P, hP, hne⟩ := exists_pairwise_disjoint_of_forall_exists_sdiff h₀ hcon
  exact not_forall_apply_indicator_ne_zero g hg P hP hne

/-- `A ↦ g (1_A)` is additive along the partition `A = (A ∩ C) ∪ (A ∩ Cᶜ)`. -/
theorem apply_indicator_inter_add_inter_compl (A C : Set ι) :
    g ((A ∩ C).indicator 1) + g ((A ∩ Cᶜ).indicator 1) = g (A.indicator 1) := by
  rw [apply_indicator_eq_add_sdiff g (Set.inter_subset_left : A ∩ C ⊆ A), Set.sdiff_self_inter,
    Set.sdiff_eq]

section Unsplittable

/-! ### Unsplittable sets

Throughout, `A` is a set such that `g (1_A) ≠ 0` and `A` cannot be split into two parts on which
`B ↦ g (1_B)` is nonzero. Then `B ↦ g (1_B)` takes only the values `0` and `g (1_A)` on subsets
of `A`, and `{C | g (1_{A ∩ C}) = g (1_A)}` is a countably complete ultrafilter. -/

variable {g} {A : Set ι}

/-- On subsets of an unsplittable set `A`, `B ↦ g (1_B)` takes only the values `0` and
`g (1_A)`. -/
theorem apply_indicator_eq_zero_or_eq_of_unsplittable
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) {B : Set ι}
    (hB : B ⊆ A) : g (B.indicator 1) = 0 ∨ g (B.indicator 1) = g (A.indicator 1) := by
  refine (hsplit B hB).imp (fun h ↦ h) fun h ↦ ?_
  rw [apply_indicator_eq_add_sdiff g hB, h, add_zero]

/-- Inside an unsplittable set `A` with `g (1_A) ≠ 0`, the subsets with `g (1_B) = g (1_A)` form
an upward closed family. -/
theorem apply_indicator_eq_of_subset_of_unsplittable (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) {B B' : Set ι}
    (hBB' : B ⊆ B') (hB'A : B' ⊆ A) (hB : g (B.indicator 1) = g (A.indicator 1)) :
    g (B'.indicator 1) = g (A.indicator 1) := by
  refine (apply_indicator_eq_zero_or_eq_of_unsplittable hsplit hB'A).resolve_left fun h' ↦ hA ?_
  have hs := apply_indicator_eq_add_sdiff g hBB'
  rcases apply_indicator_eq_zero_or_eq_of_unsplittable hsplit (Set.sdiff_subset.trans hB'A)
    with h'' | h'' <;> linarith

/-- Inside an unsplittable set `A` with `g (1_A) ≠ 0`, the subsets with `g (1_B) = 0` form a
downward closed family. -/
theorem apply_indicator_eq_zero_of_subset_of_unsplittable (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) {B B' : Set ι}
    (hBB' : B ⊆ B') (hB'A : B' ⊆ A) (hB' : g (B'.indicator 1) = 0) : g (B.indicator 1) = 0 :=
  (apply_indicator_eq_zero_or_eq_of_unsplittable hsplit (hBB'.trans hB'A)).resolve_right
    fun h ↦ hA <|
      (apply_indicator_eq_of_subset_of_unsplittable hA hsplit hBB' hB'A h).symm.trans hB'

/-- For sequentially continuous `g`, a countable union of subsets of an unsplittable set `A`
on which `B ↦ g (1_B)` vanishes is again such a set. -/
theorem apply_indicator_iUnion_eq_zero_of_unsplittable (hg : SeqContinuous g)
    (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) (E : ℕ → Set ι)
    (hEA : ∀ n, E n ⊆ A) (hE : ∀ n, g ((E n).indicator 1) = 0) :
    g ((⋃ n, E n).indicator 1) = 0 := by
  rw [← iUnion_disjointed]
  exact apply_indicator_iUnion_eq_zero g hg _ (disjoint_disjointed E) fun n ↦
    apply_indicator_eq_zero_of_subset_of_unsplittable hA hsplit (disjointed_subset E n) (hEA n)
      (hE n)

/-- For sequentially continuous `g` and an unsplittable set `A` with `g (1_A) ≠ 0`, the family
`{C | g (1_{A ∩ C}) = g (1_A)}` is closed under countable intersections. -/
theorem apply_indicator_inter_sInter_of_unsplittable (hg : SeqContinuous g)
    (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0)
    {S : Set (Set ι)} (hS : S.Countable)
    (hSA : ∀ C ∈ S, g ((A ∩ C).indicator 1) = g (A.indicator 1)) :
    g ((A ∩ ⋂₀ S).indicator 1) = g (A.indicator 1) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · rw [Set.sInter_empty, Set.inter_univ]
  obtain ⟨f, rfl⟩ := hS.exists_eq_range hne
  have hf : ∀ n, g ((A ∩ (f n)ᶜ).indicator 1) = 0 := fun n ↦ by
    have := apply_indicator_inter_add_inter_compl g A (f n)
    rw [hSA _ ⟨n, rfl⟩] at this
    linarith
  have hset : A ∩ (⋂₀ Set.range f)ᶜ = ⋃ n, A ∩ (f n)ᶜ := by
    rw [Set.sInter_range, Set.compl_iInter, Set.inter_iUnion]
  have h := apply_indicator_inter_add_inter_compl g A (⋂₀ Set.range f)
  rwa [hset, apply_indicator_iUnion_eq_zero_of_unsplittable hg hA hsplit _
    (fun _ ↦ Set.inter_subset_left) hf, add_zero] at h

/-- For an unsplittable set `A` with `g (1_A) ≠ 0`, exactly one of `C` and `Cᶜ` satisfies
`g (1_{A ∩ ·}) = g (1_A)`. -/
theorem apply_indicator_inter_compl_ne_iff_of_unsplittable (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) (C : Set ι) :
    g ((A ∩ Cᶜ).indicator 1) ≠ g (A.indicator 1) ↔
      g ((A ∩ C).indicator 1) = g (A.indicator 1) := by
  have h := apply_indicator_inter_add_inter_compl g A C
  constructor
  · intro hne
    rcases apply_indicator_eq_zero_or_eq_of_unsplittable hsplit
      (Set.inter_subset_left : A ∩ Cᶜ ⊆ A) with h0 | h0
    · linarith
    · exact absurd h0 hne
  · intro heq hcc
    exact hA (by linarith)

/-- The countably complete ultrafilter `{C | g (1_{A ∩ C}) = g (1_A)}` of an unsplittable set `A`
with `g (1_A) ≠ 0`, for sequentially continuous `g`. -/
noncomputable def unsplittableUltrafilter (hg : SeqContinuous g) (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) : Ultrafilter ι :=
  .ofComplNotMemIff
    (Filter.ofCountableInter {C | g ((A ∩ C).indicator 1) = g (A.indicator 1)}
      (fun _ hS hSA ↦ apply_indicator_inter_sInter_of_unsplittable hg hA hsplit hS hSA)
      fun _ _ hs hst ↦ apply_indicator_eq_of_subset_of_unsplittable hA hsplit
        (Set.inter_subset_inter_right A hst) Set.inter_subset_left hs)
    (apply_indicator_inter_compl_ne_iff_of_unsplittable hA hsplit)

theorem mem_unsplittableUltrafilter (hg : SeqContinuous g) (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) {C : Set ι} :
    C ∈ unsplittableUltrafilter hg hA hsplit ↔ g ((A ∩ C).indicator 1) = g (A.indicator 1) :=
  Iff.rfl

instance countableInterFilter_unsplittableUltrafilter (hg : SeqContinuous g)
    (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) :
    CountableInterFilter (unsplittableUltrafilter hg hA hsplit : Filter ι) :=
  ⟨fun _ hS hSU ↦ apply_indicator_inter_sInter_of_unsplittable hg hA hsplit hS hSU⟩

/-- If `g` vanishes on point masses, the ultrafilter of an unsplittable set contains no
singleton. -/
theorem singleton_notMem_unsplittableUltrafilter (hg : SeqContinuous g)
    (hpt : ∀ u, g (({u} : Set ι).indicator 1) = 0) (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) (t : ι) :
    ({t} : Set ι) ∉ unsplittableUltrafilter hg hA hsplit := by
  rw [mem_unsplittableUltrafilter]
  by_cases htA : t ∈ A
  · rw [Set.inter_eq_right.2 (Set.singleton_subset_iff.2 htA), hpt]
    exact fun h ↦ hA h.symm
  · rw [Set.inter_singleton_eq_empty.2 htA, Set.indicator_empty]
    exact fun h ↦ hA (h.symm.trans (map_zero g))

end Unsplittable

/-- An unsplittable set `A` with `g (1_A) ≠ 0` gives the countably complete ultrafilter
`{C | g (1_{A ∩ C}) = g (1_A)}`, which contains no singleton when `g` vanishes on point masses. -/
theorem exists_ultrafilter_of_unsplittable (hg : SeqContinuous g)
    (hpt : ∀ u, g (({u} : Set ι).indicator 1) = 0) {A : Set ι} (hA : g (A.indicator 1) ≠ 0)
    (hsplit : ∀ B ⊆ A, g (B.indicator 1) = 0 ∨ g ((A \ B).indicator 1) = 0) :
    ∃ U : Ultrafilter ι, CountableInterFilter (U : Filter ι) ∧ ∀ t, ({t} : Set ι) ∉ U :=
  ⟨unsplittableUltrafilter hg hA hsplit, inferInstance,
    singleton_notMem_unsplittableUltrafilter hg hpt hA hsplit⟩

/-- If every countably complete ultrafilter on `ι` is principal, a sequentially continuous linear
functional on `ι → ℝ` vanishing on every point mass vanishes. -/
theorem eq_zero_of_seqContinuous_of_forall_single
    (hι : ∀ U : Ultrafilter ι, CountableInterFilter (U : Filter ι) → ∃ t, ({t} : Set ι) ∈ U)
    (hg : SeqContinuous g) (hpt : ∀ u, g (({u} : Set ι).indicator 1) = 0) (x : ι → ℝ) :
    g x = 0 := by
  refine eq_zero_of_seqContinuous_of_forall_indicator g hg (fun A₀ ↦ ?_) x
  by_contra h₀
  obtain ⟨A, hA, hsplit⟩ := exists_apply_indicator_ne_zero_unsplittable g hg h₀
  obtain ⟨U, hU, hns⟩ := exists_ultrafilter_of_unsplittable g hg hpt hA hsplit
  obtain ⟨t, ht⟩ := hι U hU
  exact hns t ht

/-- Subtracting from `f` the finite combination of evaluations `x ↦ ∑ t ∈ S, a t * x t`. -/
theorem sub_sum_smul_proj_apply (f : (ι → ℝ) →ₗ[ℝ] ℝ) (S : Finset ι) (a : ι → ℝ) (x : ι → ℝ) :
    (f - ∑ t ∈ S, a t • LinearMap.proj t : (ι → ℝ) →ₗ[ℝ] ℝ) x = f x - ∑ t ∈ S, a t * x t := by
  simp [LinearMap.sum_apply]

/-- Subtracting a finite combination of evaluations preserves sequential continuity. -/
theorem seqContinuous_sub_sum_smul_proj {f : (ι → ℝ) →ₗ[ℝ] ℝ} (hf : SeqContinuous f)
    (S : Finset ι) (a : ι → ℝ) :
    SeqContinuous ⇑(f - ∑ t ∈ S, a t • LinearMap.proj t : (ι → ℝ) →ₗ[ℝ] ℝ) := by
  refine seqContinuous_pi_iff.2 fun x y hxy ↦ ?_
  simp only [sub_sum_smul_proj_apply]
  exact (hf.tendsto_of_forall_tendsto_apply hxy).sub
    (tendsto_finsetSum _ fun t _ ↦ (hxy t).const_mul (a t))

/-- If `S` contains every `t` with `f (eₜ) ≠ 0`, then subtracting `x ↦ ∑ t ∈ S, f (eₜ) * x t`
from `f` leaves a functional that vanishes on the standard basis. -/
theorem sub_sum_smul_proj_apply_single [DecidableEq ι] (f : (ι → ℝ) →ₗ[ℝ] ℝ) {S : Finset ι}
    (hS : ∀ t ∉ S, f (Pi.single t 1) = 0) (u : ι) :
    (f - ∑ t ∈ S, f (Pi.single t 1) • LinearMap.proj t : (ι → ℝ) →ₗ[ℝ] ℝ) (Pi.single u 1) = 0 := by
  rw [sub_sum_smul_proj_apply]
  have hsum : ∑ t ∈ S, f (Pi.single t 1) * (Pi.single u (1 : ℝ) : ι → ℝ) t =
      if u ∈ S then f (Pi.single u 1) else 0 := by
    simp [Pi.single_apply, mul_ite]
  rw [hsum]
  split_ifs with hu
  · simp
  · simpa using hS u hu

/-- **Mazur's theorem** [Ma52] (Banach, Mazur: Scottish Book, Problem 10). If every countably
complete ultrafilter on `ι` is principal, every sequentially continuous linear functional on
`ι → ℝ` is a finite linear combination of evaluations. -/
theorem exists_finset_eq_sum_of_seqContinuous
    (hι : ∀ U : Ultrafilter ι, CountableInterFilter (U : Filter ι) → ∃ t, ({t} : Set ι) ∈ U)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (hf : SeqContinuous f) :
    ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t := by
  classical
  have hfin := finite_setOf_apply_single_ne_zero f hf
  have hS : ∀ t ∉ hfin.toFinset, f (Pi.single t 1) = 0 := fun t ht ↦ by
    by_contra h
    exact ht (hfin.mem_toFinset.2 h)
  refine ⟨hfin.toFinset, fun t ↦ f (Pi.single t 1), fun x ↦ ?_⟩
  have h := eq_zero_of_seqContinuous_of_forall_single _ hι
    (seqContinuous_sub_sum_smul_proj hf _ _) (fun u ↦ by
      rw [Set.indicator_singleton, Pi.one_apply]
      exact sub_sum_smul_proj_apply_single f hS u) x
  rw [sub_sum_smul_proj_apply] at h
  linarith

/-- Mazur's theorem when `ι` injects into a space whose points are separated by countably many
sets (e.g. `#ι ≤ 𝔠`, with `β = ℝ`). -/
theorem exists_finset_eq_sum_of_seqContinuous_of_injective {β : Type*} [TopologicalSpace β]
    [T0Space β] [SecondCountableTopology β] {e : ι → β} (he : Injective e)
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (hf : SeqContinuous f) :
    ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t :=
  exists_finset_eq_sum_of_seqContinuous (fun U _ ↦ U.exists_singleton_mem_of_injective he) f hf

/-- Mazur's theorem for countable `ι`. -/
theorem exists_finset_eq_sum_of_seqContinuous_of_countable [Countable ι]
    (f : (ι → ℝ) →ₗ[ℝ] ℝ) (hf : SeqContinuous f) :
    ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  exact exists_finset_eq_sum_of_seqContinuous_of_injective
    (Nat.cast_injective.comp he : Injective ((↑) ∘ e : ι → ℝ)) f hf

end LinearMap

/-- Conversely, if every sequentially continuous linear functional on `ι → ℝ` is a finite
combination of evaluations, every countably complete ultrafilter on `ι` is principal. -/
theorem exists_singleton_mem_of_forall_seqContinuous
    (hP : ∀ f : (ι → ℝ) →ₗ[ℝ] ℝ, SeqContinuous f →
      ∃ (s : Finset ι) (a : ι → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t)
    (U : Ultrafilter ι) [CountableInterFilter (U : Filter ι)] : ∃ t, ({t} : Set ι) ∈ U := by
  by_contra h
  simp only [not_exists] at h
  exact U.not_exists_eventualValueₗ_eq_sum h
    (hP _ (seqContinuous_pi_iff.2 fun _ _ hxy ↦ U.tendsto_eventualValue hxy))

/-- If `#ι ≤ 𝔠`, every countably complete ultrafilter on `ι` is principal. -/
theorem Ultrafilter.exists_singleton_mem_of_mk_le_continuum {ι : Type u}
    (hι : Cardinal.mk ι ≤ Cardinal.continuum) (U : Ultrafilter ι)
    [CountableInterFilter (U : Filter ι)] : ∃ t, ({t} : Set ι) ∈ U := by
  have h : Cardinal.lift.{0} (Cardinal.mk ι) ≤ Cardinal.lift.{u} (Cardinal.mk ℝ) := by
    rw [Cardinal.mk_real, Cardinal.lift_continuum, Cardinal.lift_uzero]
    exact hι
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.1 h
  exact U.exists_singleton_mem_of_injective e.injective
