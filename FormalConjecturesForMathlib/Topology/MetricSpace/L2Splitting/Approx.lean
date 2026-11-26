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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Atomic
public import Mathlib.Topology.MetricSpace.GromovHausdorff

/-!
# Approximating a compact space by the fibre of its large atoms

Let `X` be a compact metric space with base point `o`. The `ℓ²`-splittings of `X` at `o` form an
atomic Boolean algebra (`Metric.L2Splitting.instIsAtomic`) in which only finitely many atoms have
squared fibre diameter at least `ε > 0` (`Metric.L2Splitting.finite_setOf_isAtom_le_diamSq`).
Let `approx ε` be the join of these atoms. Every point `x` lies at distance `d(x, r x)` from the
first fibre of a splitting `r`, and this distance is at most the diameter of the complementary
fibre. Since the complements of `approx ε` decrease to `⊥` as `ε ↓ 0` (an atom below all of them
would have positive squared diameter), their squared diameters tend to `0`. Hence the fibre of
`approx ε` converges to `X` in the Hausdorff and in the Gromov-Hausdorff distance.

This replaces, for compact spaces, the countable product of indecomposable factors in the proof
of Theorem A of A. Lytchak, *A question of Ulam and a theorem of de Rham* (arXiv:2610.00200,
2026), Section 7.

## Main definitions

* `Metric.L2Splitting.largeAtoms ε`: the finite set of atoms of squared diameter at least `ε`.
* `Metric.L2Splitting.approx ε`: their join.

## Main statements

* `Metric.L2Splitting.hausdorffDist_range_fst_le`: the first fibre of `r` is within Hausdorff
  distance `diam (range rᶜ.fst)` of `X`.
* `Metric.L2Splitting.ghDist_range_fst_le`: the same bound for the Gromov-Hausdorff distance.
* `Metric.L2Splitting.exists_diamSq_compl_approx_lt`: `(approx ε)ᶜ` has arbitrarily small squared
  diameter.
* `Metric.L2Splitting.tendsto_diamSq_compl_approx`: `(approx ε)ᶜ.diamSq → 0` as `ε → 0⁺`.
-/

@[expose] public section

open Filter Topology Set

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] {o : X}

/-- The distance from `x` to its projection to the first fibre is the length of its projection
to the second fibre. -/
lemma dist_fst_self (r : L2Splitting X o) (x : X) : dist x (r.fst x) = dist (r.snd x) o := by
  have h := r.dist_sq x (r.fst x)
  rw [r.fst_fst, dist_self, r.snd_fst] at h
  exact (pow_left_inj₀ dist_nonneg dist_nonneg two_ne_zero).mp (by simpa using h)

section Compact

variable [CompactSpace X]

omit [CompactSpace X] in
lemma diam_range_fst_eq_sqrt (r : L2Splitting X o) : diam (range r.fst) = √r.diamSq :=
  (Real.sqrt_sq diam_nonneg).symm

lemma dist_fst_self_le (r : L2Splitting X o) (x : X) :
    dist x (r.fst x) ≤ diam (range rᶜ.fst) := by
  rw [dist_fst_self]
  simpa using rᶜ.dist_fst_le_diam x o

/-- The first fibre of a splitting is within Hausdorff distance `diam (range rᶜ.fst)` of the
whole space. -/
theorem hausdorffDist_range_fst_le (r : L2Splitting X o) :
    hausdorffDist univ (range r.fst) ≤ diam (range rᶜ.fst) := by
  apply hausdorffDist_le_of_mem_dist diam_nonneg
  · intro x _
    exact ⟨r.fst x, mem_range_self x, r.dist_fst_self_le x⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨r.fst x, mem_univ _, by rw [dist_self]; exact diam_nonneg⟩

instance (r : L2Splitting X o) : CompactSpace (range r.fst) :=
  isCompact_iff_compactSpace.mp r.isCompact_range_fst

instance (r : L2Splitting X o) : Nonempty (range r.fst) := ⟨⟨o, o, r.fst_base⟩⟩

/-- The Gromov-Hausdorff distance from a nonempty compact space to the first fibre of one of its
splittings is at most the diameter of the second fibre. -/
theorem ghDist_range_fst_le [Nonempty X] (r : L2Splitting X o) :
    GromovHausdorff.ghDist X (range r.fst) ≤ diam (range rᶜ.fst) := by
  refine (GromovHausdorff.ghDist_le_hausdorffDist isometry_id isometry_subtype_coe).trans ?_
  rw [range_id, Subtype.range_coe]
  exact r.hausdorffDist_range_fst_le

/-! ### Atoms of large diameter -/

/-- The finite set of atoms of squared diameter at least `ε` (empty for `ε ≤ 0`). -/
noncomputable def largeAtoms (ε : ℝ) : Finset (L2Splitting X o) :=
  if h : 0 < ε then (finite_setOf_isAtom_le_diamSq h).toFinset else ∅

lemma mem_largeAtoms {ε : ℝ} (hε : 0 < ε) {a : L2Splitting X o} :
    a ∈ largeAtoms ε ↔ IsAtom a ∧ ε ≤ a.diamSq := by
  simp [largeAtoms, hε]

lemma isAtom_of_mem_largeAtoms {ε : ℝ} {a : L2Splitting X o} (h : a ∈ largeAtoms ε) :
    IsAtom a := by
  unfold largeAtoms at h
  split_ifs at h with hε
  · exact ((Set.Finite.mem_toFinset _).mp h).1
  · simp at h

lemma le_diamSq_of_mem_largeAtoms {ε : ℝ} {a : L2Splitting X o} (h : a ∈ largeAtoms ε) :
    ε ≤ a.diamSq := by
  unfold largeAtoms at h
  split_ifs at h with hε
  · exact ((Set.Finite.mem_toFinset _).mp h).2
  · simp at h

lemma pairwiseDisjoint_largeAtoms (ε : ℝ) :
    ((largeAtoms ε : Finset (L2Splitting X o)) : Set (L2Splitting X o)).PairwiseDisjoint id :=
  fun _ ha _ hb hab ↦
    (isAtom_of_mem_largeAtoms ha).disjoint_of_ne (isAtom_of_mem_largeAtoms hb) hab

lemma largeAtoms_anti {ε ε' : ℝ} (h : ε' ≤ ε) (hε' : 0 < ε') :
    (largeAtoms ε : Finset (L2Splitting X o)) ⊆ largeAtoms ε' := by
  intro a ha
  rw [mem_largeAtoms hε']
  exact ⟨isAtom_of_mem_largeAtoms ha, h.trans (le_diamSq_of_mem_largeAtoms ha)⟩

/-- The join of the atoms of squared diameter at least `ε`. -/
noncomputable def approx (ε : ℝ) : L2Splitting X o := (largeAtoms ε).sup id

lemma le_approx {ε : ℝ} (hε : 0 < ε) {a : L2Splitting X o} (ha : IsAtom a)
    (h : ε ≤ a.diamSq) : a ≤ approx ε :=
  Finset.le_sup (f := id) ((mem_largeAtoms hε).mpr ⟨ha, h⟩)

lemma approx_anti {ε ε' : ℝ} (h : ε' ≤ ε) (hε' : 0 < ε') :
    (approx ε : L2Splitting X o) ≤ approx ε' :=
  Finset.sup_mono (largeAtoms_anti h hε')

/-- The squared diameter of `approx ε` is the sum over the large atoms. -/
lemma diamSq_approx (ε : ℝ) :
    (approx ε : L2Splitting X o).diamSq =
      ∑ a ∈ (largeAtoms ε : Finset (L2Splitting X o)), a.diamSq :=
  diamSq_finset_sup (pairwiseDisjoint_largeAtoms ε)

/-- An atom below the complement of `approx ε` has squared diameter less than `ε`. -/
lemma diamSq_lt_of_le_compl_approx {ε : ℝ} (hε : 0 < ε) {c : L2Splitting X o} (hc : IsAtom c)
    (h : c ≤ (approx ε)ᶜ) : c.diamSq < ε := by
  by_contra hle
  push Not at hle
  have h1 := le_approx hε hc hle
  exact hc.1 ((le_compl_iff_disjoint_right.mp h).eq_bot_of_le h1)

lemma diamSq_compl_approx_anti {ε ε' : ℝ} (h : ε' ≤ ε) (hε' : 0 < ε') :
    (approx ε' : L2Splitting X o)ᶜ.diamSq ≤ (approx ε : L2Splitting X o)ᶜ.diamSq :=
  diamSq_mono (compl_le_compl (approx_anti h hε'))

/-- The complement of `approx ε` has arbitrarily small squared diameter: the complements
decrease, their greatest lower bound is a uniform limit of a subsequence, and an atom below it
would lie below the complement of `approx ε` for `ε` smaller than its squared diameter. -/
theorem exists_diamSq_compl_approx_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, (approx ε : L2Splitting X o)ᶜ.diamSq < δ := by
  by_contra! H
  set r : ℕ → L2Splitting X o := fun n ↦ (approx (1 / ((n : ℝ) + 1)))ᶜ with hr_def
  have hr : Antitone r := by
    intro m n hmn
    refine compl_le_compl (approx_anti ?_ (by positivity))
    gcongr
  obtain ⟨s, hs, φ, -, hu⟩ := exists_isGLB_of_antitone hr
  have hs0 : s = ⊥ := by
    rcases eq_bot_or_exists_atom_le s with h | ⟨c, hc, hcs⟩
    · exact h
    · exfalso
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (diamSq_pos hc.1)
      have h1 : c ≤ r n := hcs.trans (hs.1 ⟨n, rfl⟩)
      have := diamSq_lt_of_le_compl_approx (by positivity) hc h1
      linarith
  have hD := tendsto_diamSq hu
  rw [hs0, diamSq_bot] at hD
  obtain ⟨n, hn⟩ := (hD.eventually (gt_mem_nhds hδ)).exists
  exact (H _ (by positivity)).not_gt hn

/-- `(approx ε)ᶜ.diamSq → 0` as `ε → 0⁺`. -/
theorem tendsto_diamSq_compl_approx :
    Tendsto (fun ε ↦ (approx ε : L2Splitting X o)ᶜ.diamSq) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro δ hδ
  obtain ⟨ε₀, hε₀, h⟩ := exists_diamSq_compl_approx_lt (X := X) (o := o) hδ
  filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (diamSq_nonneg _)]
  exact (diamSq_compl_approx_anti hε.2 hε.1).trans_lt h

/-- The fibre of `approx ε` approximates `X`: for every `δ > 0` there is `ε > 0` such that it lies
within Hausdorff distance `δ` of `X`. -/
theorem exists_hausdorffDist_range_approx_lt {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, hausdorffDist univ (range (approx ε : L2Splitting X o).fst) < δ := by
  obtain ⟨ε, hε, h⟩ := exists_diamSq_compl_approx_lt (X := X) (o := o) (pow_pos hδ 2)
  refine ⟨ε, hε, (hausdorffDist_range_fst_le _).trans_lt ?_⟩
  rw [diam_range_fst_eq_sqrt]
  calc √(approx ε)ᶜ.diamSq < √(δ ^ 2) := Real.sqrt_lt_sqrt (diamSq_nonneg _) h
    _ = δ := Real.sqrt_sq hδ.le

end Compact

end Metric.L2Splitting
