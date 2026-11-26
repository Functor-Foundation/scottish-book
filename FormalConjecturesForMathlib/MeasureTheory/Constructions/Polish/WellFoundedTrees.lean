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

public import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.NonBorel

/-!
# Well-founded trees on `ℕ`

A subset of `List ℕ`, coded by its indicator `T : List ℕ → Bool`, is a *tree* if it is closed under
prefixes, and it is *ill-founded* if it contains all finite restrictions of some infinite sequence.
Every analytic subset of the Baire space is the preimage of the ill-founded codes under a continuous
map, so the set of well-founded trees is not Borel.

## Main definitions

* `MeasureTheory.seqRes x n`: the restriction of `x : ℕ → ℕ` to its first `n` values, as a list.
* `MeasureTheory.IsTree T`: the set coded by `T` is closed under prefixes.
* `MeasureTheory.IllFounded T`: the set coded by `T` has an infinite branch.
* `MeasureTheory.rangeTree g x`: the finite sequences that can be extended to some `z` with `g z`
  agreeing with `x` so far.

## Main statements

* `MeasureTheory.mem_range_iff_exists_seqRes_mem_rangeTree`: for continuous `g`, `x ∈ range g` iff
  `rangeTree g x` has an infinite branch.
* `MeasureTheory.AnalyticSet.exists_isClosed_eq_setOf_exists_mem`: an analytic set in a Hausdorff
  space `α` is the projection of a closed subset of `α × (ℕ → ℕ)`.
* `MeasureTheory.tendsto_atTop_of_forall_lt_eq` and `MeasureTheory.seqRes_length_eq_of_prefix`:
  auxiliary facts on convergence in `ℕ → β` and on restrictions of sequences.
* `MeasureTheory.exists_continuous_illFounded_iff`: an analytic `s ⊆ ℕ → ℕ` is the preimage of the
  ill-founded trees under a continuous map.
* `MeasureTheory.not_measurableSet_setOf_isTree_not_illFounded`: the well-founded trees do not form
  a Borel set.

## References

* A. S. Kechris, *Classical descriptive set theory*, Springer (1995), 25.A and 27.A.
-/

@[expose] public section

open Set TopologicalSpace Filter Topology

namespace MeasureTheory

/-- The restriction `x|n` of a sequence, as a list of length `n`. -/
def seqRes (x : ℕ → ℕ) (n : ℕ) : List ℕ := List.ofFn fun i : Fin n ↦ x i

theorem seqRes_eq_seqRes_iff {x z : ℕ → ℕ} {n : ℕ} :
    seqRes x n = seqRes z n ↔ ∀ i < n, x i = z i := by
  simp only [seqRes, List.ofFn_inj, funext_iff, Fin.forall_iff]

/-- A code `T : List ℕ → Bool` of a set of finite sequences is *ill-founded* if it contains all
restrictions of some infinite sequence. -/
def IllFounded (T : List ℕ → Bool) : Prop := ∃ x : ℕ → ℕ, ∀ n, T (seqRes x n) = true

/-- A code `T : List ℕ → Bool` is a *tree* if the set it codes is closed under prefixes. -/
def IsTree (T : List ℕ → Bool) : Prop := ∀ ⦃u v : List ℕ⦄, v <+: u → T u = true → T v = true

theorem seqRes_take {x : ℕ → ℕ} {m n : ℕ} (h : m ≤ n) : (seqRes x n).take m = seqRes x m := by
  apply List.ext_getElem <;> simp [seqRes, h]

@[simp] theorem seqRes_zero (x : ℕ → ℕ) : seqRes x 0 = [] := rfl

theorem seqRes_succ (x : ℕ → ℕ) (n : ℕ) : seqRes x (n + 1) = seqRes x n ++ [x n] := by
  unfold seqRes; rw [List.ofFn_succ', List.concat_eq_append]; rfl

@[simp] theorem length_seqRes (x : ℕ → ℕ) (n : ℕ) : (seqRes x n).length = n := List.length_ofFn

/-! ### The tree of the range of a map -/

section RangeTree

variable (g : (ℕ → ℕ) → (ℕ → ℕ))

/-- The tree of `x` relative to `g : (ℕ → ℕ) → (ℕ → ℕ)`: the finite sequences `s` such that some
`z` extending `s` has `g z` agreeing with `x` on the first `length s` coordinates. For continuous
`g` it has an infinite branch iff `x ∈ range g` (`mem_range_iff_exists_seqRes_mem_rangeTree`). -/
def rangeTree (x : ℕ → ℕ) : Set (List ℕ) :=
  {s | ∃ z, seqRes z s.length = s ∧ ∀ i < s.length, g z i = x i}

variable {g}

/-- `rangeTree g x` is closed under prefixes. -/
theorem mem_rangeTree_of_prefix {x : ℕ → ℕ} {s t : List ℕ} (hts : t <+: s)
    (hs : s ∈ rangeTree g x) : t ∈ rangeTree g x := by
  obtain ⟨z, hz, hx⟩ := hs
  have hle : t.length ≤ s.length := hts.length_le
  refine ⟨z, ?_, fun i hi ↦ hx i (hi.trans_le hle)⟩
  rw [← seqRes_take hle, hz]
  exact (List.prefix_iff_eq_take.mp hts).symm

variable (g)

theorem rangeTree_parent (x : ℕ → ℕ) (s : List ℕ) (a : ℕ) (h : s ++ [a] ∈ rangeTree g x) :
    s ∈ rangeTree g x :=
  mem_rangeTree_of_prefix (List.prefix_append s [a]) h

variable {g}

/-- For continuous `g`, `x ∈ range g` iff `rangeTree g x` has an infinite branch. -/
theorem mem_range_iff_exists_seqRes_mem_rangeTree (hg : Continuous g) (x : ℕ → ℕ) :
    x ∈ range g ↔ ∃ y, ∀ n, seqRes y n ∈ rangeTree g x := by
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨z, fun n ↦ ⟨z, by rw [length_seqRes], fun i _ ↦ rfl⟩⟩
  · rintro ⟨y, hy⟩
    choose z hz hzx using hy
    simp only [length_seqRes] at hz hzx
    have hzy : Tendsto z atTop (𝓝 y) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (seqRes_eq_seqRes_iff.1 (hz n) i hn).symm
    have hgx : Tendsto (fun n ↦ g (z n)) atTop (𝓝 x) := by
      refine tendsto_pi_nhds.2 fun i ↦ tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop i] with n hn
      exact (hzx n i hn).symm
    exact ⟨y, tendsto_nhds_unique ((hg.tendsto y).comp hzy) hgx⟩

variable (g)

/-- Membership of `s` in `rangeTree g x` depends only on the first `length s` values of `x`. -/
theorem eventually_mem_rangeTree_iff (s : List ℕ) (x : ℕ → ℕ) :
    ∀ᶠ x' in 𝓝 x, (s ∈ rangeTree g x' ↔ s ∈ rangeTree g x) := by
  have : ∀ᶠ x' in 𝓝 x, ∀ i ∈ Finset.range s.length, x' i = x i := by
    rw [Filter.eventually_all_finset]
    intro i _
    exact (continuous_apply i).continuousAt.eventually_mem
      ((isOpen_discrete {x i}).mem_nhds (mem_singleton _))
  filter_upwards [this] with x' hx'
  simp only [Finset.mem_range] at hx'
  constructor
  · rintro ⟨z, hz, h⟩; exact ⟨z, hz, fun i hi ↦ (h i hi).trans (hx' i hi)⟩
  · rintro ⟨z, hz, h⟩; exact ⟨z, hz, fun i hi ↦ (h i hi).trans (hx' i hi).symm⟩

end RangeTree

/-! ### Auxiliary lemmas -/

/-- If `seqRes z` sends the length of `u` to `u`, it does the same for every prefix of `u`. -/
theorem seqRes_length_eq_of_prefix {z : ℕ → ℕ} {u v : List ℕ} (hvu : v <+: u)
    (hu : seqRes z u.length = u) : seqRes z v.length = v := by
  rw [← seqRes_take hvu.length_le, hu]
  exact (List.prefix_iff_eq_take.mp hvu).symm

/-- A sequence of functions on `ℕ` whose `n`-th term agrees with `y` below `n` converges to `y`
pointwise. -/
theorem tendsto_atTop_of_forall_lt_eq {β : Type*} [TopologicalSpace β] {z : ℕ → ℕ → β}
    {y : ℕ → β} (h : ∀ n, ∀ i < n, z n i = y i) : Tendsto z atTop (𝓝 y) :=
  tendsto_pi_nhds.2 fun i ↦ tendsto_nhds_of_eventually_eq <|
    (eventually_gt_atTop i).mono fun n hn ↦ h n i hn

/-- An analytic set in a Hausdorff space `α` is the projection of a closed subset of
`α × (ℕ → ℕ)`. -/
theorem AnalyticSet.exists_isClosed_eq_setOf_exists_mem {α : Type*} [TopologicalSpace α]
    [T2Space α] {s : Set α} (hs : AnalyticSet s) :
    ∃ C : Set (α × (ℕ → ℕ)), IsClosed C ∧ s = {x | ∃ z, (x, z) ∈ C} := by
  rw [AnalyticSet_def] at hs
  rcases hs with rfl | ⟨f, hf, rfl⟩
  · exact ⟨∅, isClosed_empty, by simp⟩
  · exact ⟨{p | f p.2 = p.1}, isClosed_eq (by fun_prop) (by fun_prop), by ext x; simp⟩

/-! ### Analytic sets as preimages of ill-founded trees -/

/-- Every analytic subset of the Baire space is the preimage of the ill-founded codes under a
continuous map. -/
theorem exists_continuous_illFounded_iff {s : Set (ℕ → ℕ)} (hs : AnalyticSet s) :
    ∃ φ : (ℕ → ℕ) → (List ℕ → Bool), Continuous φ ∧ (∀ x, IsTree (φ x)) ∧
      ∀ x, x ∈ s ↔ IllFounded (φ x) := by
  classical
  obtain ⟨C, hCc, rfl⟩ := hs.exists_isClosed_eq_setOf_exists_mem
  let g : (u : List ℕ) → (Fin u.length → ℕ) → Bool := fun u v ↦
    decide (∃ p ∈ C, (∀ i : Fin u.length, p.1 i = v i) ∧ seqRes p.2 u.length = u)
  refine ⟨fun x u ↦ g u fun i ↦ x i, ?_, fun x u v hvu hu ↦ ?_, fun x ↦ ?_⟩
  · exact continuous_pi fun u ↦ (continuous_of_discreteTopology (f := g u)).comp
      (continuous_pi fun i ↦ continuous_apply (i : ℕ))
  · simp only [g, decide_eq_true_eq] at hu ⊢
    obtain ⟨p, hpC, hp1, hp2⟩ := hu
    exact ⟨p, hpC, fun i ↦ hp1 ⟨i, i.2.trans_le hvu.length_le⟩,
      seqRes_length_eq_of_prefix hvu hp2⟩
  simp only [mem_ofPred_eq, IllFounded, g, decide_eq_true_eq, List.length_ofFn, seqRes]
  refine ⟨fun ⟨z, hz⟩ ↦ ⟨z, fun n ↦ ⟨(x, z), hz, fun i ↦ rfl, rfl⟩⟩, fun ⟨z, hz⟩ ↦ ?_⟩
  choose p hpC hp1 hp2 using hz
  refine ⟨z, hCc.mem_of_tendsto (b := atTop) (f := p) ?_ (Eventually.of_forall hpC)⟩
  rw [nhds_prod_eq, Filter.tendsto_prod_iff']
  exact ⟨tendsto_atTop_of_forall_lt_eq fun n i hi ↦ hp1 n ⟨i, by simpa using hi⟩,
    tendsto_atTop_of_forall_lt_eq fun n ↦ seqRes_eq_seqRes_iff.1 (hp2 n)⟩

/-- The set of well-founded codes is not Borel. -/
theorem not_measurableSet_setOf_not_illFounded :
    ¬ MeasurableSet {T : List ℕ → Bool | ¬ IllFounded T} := by
  intro h
  obtain ⟨s, hs, hsm⟩ := exists_analyticSet_not_measurableSet
  obtain ⟨φ, hφ, -, hφs⟩ := exists_continuous_illFounded_iff hs
  have : s = φ ⁻¹' {T | ¬ IllFounded T}ᶜ := by ext x; simp [hφs]
  exact hsm (this ▸ hφ.measurable h.compl)

/-- The set of well-founded trees on `ℕ` is not Borel. -/
theorem not_measurableSet_setOf_isTree_not_illFounded :
    ¬ MeasurableSet {T : List ℕ → Bool | IsTree T ∧ ¬ IllFounded T} := by
  intro h
  obtain ⟨s, hs, hsm⟩ := exists_analyticSet_not_measurableSet
  obtain ⟨φ, hφ, hφT, hφs⟩ := exists_continuous_illFounded_iff hs
  have : s = φ ⁻¹' {T | IsTree T ∧ ¬ IllFounded T}ᶜ := by ext x; simp [hφs, hφT x]
  exact hsm (this ▸ hφ.measurable h.compl)

end MeasureTheory
