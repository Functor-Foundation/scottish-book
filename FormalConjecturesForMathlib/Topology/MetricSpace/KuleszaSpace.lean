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

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Bases
public import Mathlib.Topology.MetricSpace.Basic
public import FormalConjecturesForMathlib.SetTheory.Cardinal.UncountablyFull
public import FormalConjecturesForMathlib.Topology.ClopenSeparation
public import FormalConjecturesForMathlib.Topology.MetricSpace.Bernstein
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Real.Cardinality
public import FormalConjecturesForMathlib.Topology.Metrizable.Frink

/-!
# Kulesza's space E3: clopen base, metrizability, and two closed sets no clopen set separates

Kulesza (*Metrizable spaces where the inductive dimensions disagree*, Trans. AMS 318 (1990),
§V) builds a metrizable space with a base of clopen sets in which two disjoint closed sets cannot
be separated by a clopen set. This file sets up the space and proves all three properties.

The ingredients are a metric space `M`, a set `B ⊆ M` and a labelling `c : M → ℕ × M`.

* `michaelTop B`: the topology on `M` in which every point outside `B` is isolated and every point
  of `B` keeps its metric neighbourhoods (a refinement of the metric topology, as for the Michael
  line).
* `KuleszaSpace.E3 B c`: the sequences `σ : ℕ → M` that either avoid `B`, or hit `B` exactly at
  one index `k` and after `k` take values labelled `(k, σ k)`. It carries the subspace topology of
  the product of countably many copies of `(M, michaelTop B)`.
* `KuleszaSpace.V t σ`: the cylinder of sequences that agree with `σ` before `t` at the indices
  where `σ` avoids `B`, and are `(t + 1)⁻¹`-close to `σ` at the index where `σ` hits `B` (if
  that index is below `t`).

## Main results

* `KuleszaSpace.hasBasis_nhds`: the sets `V t σ` form a neighbourhood base at `σ`.
* `KuleszaSpace.isClopen_V`: `V t σ` is clopen as soon as `t` is beyond the index where `σ` hits
  `B` by at least two (the label of the value at `k + 1` records the value `σ k ∈ B`).
* `KuleszaSpace.isClosed_preimage_of_forall_notMem`: a set of sequences is closed in `E3` if its
  complement is locally cut out by one coordinate.
* `KuleszaSpace.isTopologicalBasis_isClopen`: `E3 B c` has a base of clopen sets.
* `KuleszaSpace.frink`, `KuleszaSpace.metrizableSpace`: `E3 B c` satisfies Frink's condition,
  hence is metrizable (`TopologicalSpace.metrizableSpace_of_frink`). The steps are
  `KuleszaSpace.apply_eq_of_mem_V_of_lt`, `KuleszaSpace.label_snd_eq_of_mem_V` and
  `KuleszaSpace.apply_eq_of_mem_V_of_inv_le_dist`: when `V m σ` meets `V m τ` and `τ` hits `B`
  at `i`, the label of `σ (i + 1)` names `τ i`, so `σ i = τ i` unless `σ i` is close to it.
* `KuleszaSpace.exists_uncountablyFull_V_subset`: Kulesza's Lemma 1.3.1 for a countable open
  cover. The steps are `KuleszaSpace.exists_preimage_V_subset` (every sequence has a neighbourhood
  `V t σ` inside a member of an open cover), `KuleszaSpace.map_range_conc_append_singleton` (the
  prefixes of the sequence starting with `p`, `b`) and
  `KuleszaSpace.preimage_V_subset_of_map_range_eq` (`V s σ` only depends on a prefix of `σ`).
* `KuleszaSpace.coneIn_of_V_subset`: Kulesza's Lemma 1.3.1 in the form of cones. The steps are
  `KuleszaSpace.exists_mem_E3_map_range_eq` (a list outside `B`, a point `b ∈ B` and points
  labelled by `b` start a sequence of `E3`; via `KuleszaSpace.conc_const_mem`) and
  `KuleszaSpace.mem_V_of_map_range_eq_append_cons` (replacing `b` by a point close to it keeps a
  sequence in the neighbourhood `V`).
* `KuleszaSpace.exists_isOpen_coneIn` (the first half of Lemma 1.3.2): open sets covering `B`
  whose points extend a list by cones; from `KuleszaSpace.exists_eventually_coneIn` (Lemma 1.3.1
  near a point of `B`) and `exists_isOpen_cover_of_forall_eventually` (pointwise neighbourhoods
  give an open cover).
* `KuleszaSpace.exists_step` (Lemma 1.3.2) splits into two cases: the two open sets meet, and
  `exists_notMem_forall_mem_of_inter_nonempty` gives a common point outside `B`; or one of them is
  empty, and `mem_apply_of_mem_union_of_eq_empty` puts the new point into the other.
* `KuleszaSpace.exists_step`, `KuleszaSpace.not_clopenSeparated` (Kulesza's 1.3.1–1.3.3): under
  explicit hypotheses on `M`, `B` and `c`, two explicit disjoint closed sets of `E3 B c` are not
  separated by a clopen set. The core is `KuleszaSpace.not_coneIn_of_isOpen` (no point outside
  `B` carries cones inside both sets of an open partition of `E3`) and its clopen form
  `KuleszaSpace.not_coneIn_of_isClopen`. Its last step `KuleszaSpace.not_forall_coneIn` rests on
  `KuleszaSpace.exists_mem_V_of_coneIn` (a cone over an initial segment of a sequence `σ` outside
  `B` meets every neighbourhood `V t σ`) and `KuleszaSpace.mem_V_of_map_range_eq_append`.
* `KuleszaSpace.exists_not_clopenSeparated_plane`: these hypotheses hold in the plane with a
  Bernstein set `B`. The planar facts used are separate statements:
  `IsBernsteinSet.inter_nonempty_of_isOpen_plane` (a Bernstein set in the plane meets every
  nonempty open set), `IsBernsteinSet.exists_fst_eq_notMem_plane`,
  `KuleszaSpace.isClosed_and_not_countable_image_Icc` (vertical segments), and
  `KuleszaSpace.exists_forall_not_countable_preimage_singleton` (a set of cardinality `𝔠` is the
  image of a map from `ℝ` with uncountable fibres), which gives the labelling in
  `KuleszaSpace.exists_forall_not_countable_lab` (an injection `ℝ → M` avoiding `B` yields a
  labelling with uncountable classes `Lab B c k b`), `Set.not_countable_preimage_diff_of_section`
  (a section of `f` avoiding `B` makes `f ⁻¹' s \ B` uncountable for uncountable `s`) and
  `Set.Countable.isPreconnected_compl_plane` (the complement of a countable planar set).

The labelling `c` replaces Kulesza's sets `A_i` (the points with label `(k, b)` play the role of
his `A_{b,k}`); his condition that these points are at mutual distance at least `1`, used only for
the subspaces of small weight in §V.2 and for completeness, is not needed here.
-/

@[expose] public section

open Set Filter Topology

variable {M : Type*} [MetricSpace M]

/-- The topology on `M` that isolates every point outside `B` and keeps the metric neighbourhoods
of the points of `B`. -/
@[instance_reducible]
def michaelTop (B : Set M) : TopologicalSpace M :=
  (inferInstance : TopologicalSpace M) ⊓ TopologicalSpace.generateFrom {s | ∃ a ∉ B, s = {a}}

/-- The basic neighbourhoods in `michaelTop B`: metric balls of radius `(n + 1)⁻¹` around points
of `B`, singletons elsewhere. -/
noncomputable def michaelBall (B : Set M) (x : M) (n : ℕ) : Set M :=
  open scoped Classical in if x ∈ B then Metric.ball x ((n : ℝ) + 1)⁻¹ else {x}

namespace MichaelTop

variable {B : Set M}

theorem nhds_of_mem {x : M} (hx : x ∈ B) : @nhds M (michaelTop B) x = 𝓝 x := by
  rw [michaelTop, nhds_inf, TopologicalSpace.nhds_generateFrom]
  have : {s : Set M | x ∈ s ∧ s ∈ {s | ∃ a ∉ B, s = {a}}} = ∅ := by
    ext s
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_exists]
    rintro hxs a ha rfl
    exact ha (mem_singleton_iff.1 hxs ▸ hx)
  rw [this]
  simp

theorem nhds_of_notMem {x : M} (hx : x ∉ B) : @nhds M (michaelTop B) x = pure x := by
  apply le_antisymm
  · rw [michaelTop, nhds_inf]
    refine inf_le_of_right_le ?_
    rw [TopologicalSpace.nhds_generateFrom]
    exact iInf₂_le {x} ⟨mem_singleton x, x, hx, rfl⟩ |>.trans (by simp)
  · exact @pure_le_nhds M (michaelTop B) x

theorem isOpen_singleton {a : M} (ha : a ∉ B) : IsOpen[michaelTop B] {a} := by
  rw [@isOpen_singleton_iff_nhds_eq_pure, nhds_of_notMem ha]

theorem le_metric : michaelTop B ≤ (inferInstance : TopologicalSpace M) := inf_le_left

theorem isOpen_of_isOpen {s : Set M} (hs : IsOpen s) : IsOpen[michaelTop B] s :=
  le_metric s hs

theorem isOpen_compl_singleton (x : M) : IsOpen[michaelTop B] {x}ᶜ :=
  isOpen_of_isOpen _root_.isOpen_compl_singleton

theorem isOpen_michaelBall (x : M) (n : ℕ) : IsOpen[michaelTop B] (michaelBall B x n) := by
  unfold michaelBall
  split_ifs with hx
  · exact isOpen_of_isOpen Metric.isOpen_ball
  · exact isOpen_singleton hx

theorem mem_michaelBall (x : M) (n : ℕ) : x ∈ michaelBall B x n := by
  unfold michaelBall
  split_ifs
  · exact Metric.mem_ball_self (by positivity)
  · exact mem_singleton x

theorem michaelBall_anti (x : M) {m n : ℕ} (h : m ≤ n) : michaelBall B x n ⊆ michaelBall B x m := by
  unfold michaelBall
  split_ifs
  · refine Metric.ball_subset_ball ?_
    gcongr
  · exact subset_rfl

theorem hasBasis_nhds (x : M) :
    (@nhds M (michaelTop B) x).HasBasis (fun _ : ℕ ↦ True) (michaelBall B x) := by
  by_cases hx : x ∈ B
  · rw [nhds_of_mem hx]
    have : michaelBall B x = fun n : ℕ ↦ Metric.ball x ((n : ℝ) + 1)⁻¹ := by
      funext n; simp [michaelBall, hx]
    rw [this]
    simpa only [one_div] using Metric.nhds_basis_ball_inv_nat_succ (x := x)
  · rw [nhds_of_notMem hx]
    have : michaelBall B x = fun _ ↦ {x} := by funext n; simp [michaelBall, hx]
    rw [this]
    exact (hasBasis_pure x).to_hasBasis (fun _ _ ↦ ⟨0, trivial, subset_rfl⟩)
      (fun _ _ ↦ ⟨(), trivial, subset_rfl⟩)

end MichaelTop

namespace Set

variable {β : Type*} {Y : Set β}

/-- An uncountably full set keeps the property when restricted to its lists of the right length
with entries in `Y`. -/
theorem UncountablyFull.restrict {n : ℕ} {S : Set (List β)} (h : UncountablyFull Y n S) :
    UncountablyFull Y n {l ∈ S | l.length = n ∧ ∀ x ∈ l, x ∈ Y} := by
  induction n generalizing S with
  | zero =>
    rw [uncountablyFull_zero] at h ⊢
    exact ⟨h, rfl, by simp⟩
  | succ n ih =>
    rw [uncountablyFull_succ] at h ⊢
    intro hc
    apply h
    refine Set.Countable.mono ?_ hc
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    refine ⟨hx.1, (ih hx.2).mono ?_⟩
    rintro t ⟨ht, hlen, hY⟩
    refine ⟨ht, by simp [hlen], ?_⟩
    simp only [List.mem_cons, forall_eq_or_imp]
    exact ⟨hx.1, hY⟩

theorem UncountablyFull.mono_set {Y' : Set β} (hY : Y ⊆ Y') {n : ℕ} {S : Set (List β)}
    (h : UncountablyFull Y n S) : UncountablyFull Y' n S := by
  induction n generalizing S with
  | zero => exact h
  | succ n ih =>
    rw [uncountablyFull_succ] at h ⊢
    intro hc
    apply h
    refine Set.Countable.mono ?_ hc
    intro x hx
    simp only [mem_ofPred_eq] at hx ⊢
    exact ⟨hY hx.1, ih hx.2⟩

end Set

namespace List

/-- From a one-point list satisfying `P` and a way to extend every list satisfying `P` by one
point, a sequence all of whose initial segments satisfy `P`. -/
theorem exists_seq_forall_map_range {α : Type*} {P : List α → Prop} {a : α} (h0 : P [a])
    (hstep : ∀ q, P q → ∃ x, P (q ++ [x])) :
    ∃ σ : ℕ → α, σ 0 = a ∧ ∀ n, P ((List.range (n + 1)).map σ) := by
  have step (q : List α) : ∃ x, P q → P (q ++ [x]) := by
    by_cases hq : P q
    · obtain ⟨x, hx⟩ := hstep q hq
      exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨a, fun h ↦ absurd h hq⟩
  choose g hg using step
  let L : ℕ → List α := fun n ↦ Nat.rec [a] (fun _ q ↦ q ++ [g q]) n
  let σ : ℕ → α := fun n ↦ Nat.casesOn n a fun n ↦ g (L n)
  have hL (n : ℕ) : L n = (List.range (n + 1)).map σ := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.map_append, ← ih]
      rfl
  refine ⟨σ, rfl, fun n ↦ ?_⟩
  rw [← hL]
  induction n with
  | zero => exact h0
  | succ n ih => exact hg _ ih

end List

namespace KuleszaSpace

variable (B : Set M) (c : M → ℕ × M)

/-- Kulesza's set E3: sequences that avoid `B`, or hit `B` exactly at one index `k` and then take
values labelled `(k, σ k)` (all outside `B`). -/
def E3 : Set (ℕ → M) :=
  {σ | (∀ i, σ i ∉ B) ∨
    ∃ k, (∀ i < k, σ i ∉ B) ∧ σ k ∈ B ∧ ∀ i, k < i → σ i ∉ B ∧ c (σ i) = (k, σ k)}

/-- The product topology on sequences, with `michaelTop B` on each factor. -/
@[instance_reducible]
def piTop : TopologicalSpace (ℕ → M) :=
  @Pi.topologicalSpace ℕ (fun _ ↦ M) (fun _ ↦ michaelTop B)

instance : TopologicalSpace (E3 B c) := TopologicalSpace.induced Subtype.val (piTop B)

/-- The basic neighbourhood `V t σ`. -/
def V (t : ℕ) (σ : ℕ → M) : Set (ℕ → M) :=
  (Iio t).pi fun j ↦ michaelBall B (σ j) t

variable {B c}

theorem mem_self_V (t : ℕ) (σ : ℕ → M) : σ ∈ V B t σ :=
  fun j _ ↦ MichaelTop.mem_michaelBall (σ j) t

theorem V_anti (σ : ℕ → M) {s t : ℕ} (h : s ≤ t) : V B t σ ⊆ V B s σ := fun _ hτ j hj ↦
  MichaelTop.michaelBall_anti _ h (hτ j (lt_of_lt_of_le hj h))

theorem isOpen_V (t : ℕ) (σ : ℕ → M) : IsOpen[piTop B] (V B t σ) :=
  @isOpen_set_pi ℕ (fun _ ↦ M) (fun _ ↦ michaelTop B) _ _ (finite_Iio t)
    fun _ _ ↦ MichaelTop.isOpen_michaelBall _ _

theorem nhds_piTop (σ : ℕ → M) :
    @nhds _ (piTop B) σ = Filter.pi fun i ↦ @nhds M (michaelTop B) (σ i) :=
  @nhds_pi ℕ (fun _ ↦ M) (fun _ ↦ michaelTop B) σ

theorem hasBasis_nhds_pi (σ : ℕ → M) :
    (@nhds _ (piTop B) σ).HasBasis (fun _ : ℕ ↦ True) (fun t ↦ V B t σ) := by
  have h := Filter.hasBasis_pi (fun i ↦ MichaelTop.hasBasis_nhds (B := B) (σ i))
  rw [nhds_piTop]
  refine h.to_hasBasis ?_ (fun t _ ↦ ?_)
  · rintro ⟨I, n⟩ hIf
    dsimp only at hIf ⊢
    obtain ⟨T, hT⟩ := (hIf.1.image id).bddAbove
    let N := hIf.1.toFinset.sup n
    refine ⟨T + 1 + N, trivial, fun τ hτ i hi ↦ ?_⟩
    have hiT : i < T + 1 + N := by
      have := hT (mem_image_of_mem id hi)
      simp only [id] at this
      omega
    refine MichaelTop.michaelBall_anti _ ?_ (hτ i hiT)
    have : n i ≤ N := Finset.le_sup (f := n) (hIf.1.mem_toFinset.2 hi)
    omega
  · exact ⟨(Iio t, fun _ ↦ t), ⟨finite_Iio t, fun _ _ ↦ trivial⟩, subset_rfl⟩

theorem hasBasis_nhds (σ : E3 B c) :
    (𝓝 σ).HasBasis (fun _ : ℕ ↦ True) (fun t ↦ Subtype.val ⁻¹' V B t σ.1) := by
  have e : 𝓝 σ = Filter.comap Subtype.val (@nhds _ (piTop B) σ.1) :=
    @nhds_induced _ _ (piTop B) _ _
  rw [e]
  exact (hasBasis_nhds_pi σ.1).comap _

theorem isOpen_preimage_V (t : ℕ) (σ : ℕ → M) :
    IsOpen (Subtype.val ⁻¹' V B t σ : Set (E3 B c)) :=
  isOpen_induced (t := piTop B) (isOpen_V t σ)

/-- A coordinate condition is open: the set of sequences whose `j`-th value lies in a set open
for `michaelTop B`. -/
theorem isOpen_eval_preimage (j : ℕ) {s : Set M} (hs : IsOpen[michaelTop B] s) :
    IsOpen ({τ : E3 B c | τ.1 j ∈ s}) :=
  isOpen_induced (t := piTop B) (s := {τ : ℕ → M | τ j ∈ s})
    (@IsOpen.preimage (ℕ → M) M (piTop B) (michaelTop B) (fun τ ↦ τ j)
      (@continuous_apply ℕ (fun _ ↦ M) (fun _ ↦ michaelTop B) j) s hs)

omit [MetricSpace M] in
/-- In a sequence of `E3`, a value in `B` fixes the shape of the sequence. -/
theorem eq_of_mem {τ : ℕ → M} (hτ : τ ∈ E3 B c) {k : ℕ} (hk : τ k ∈ B) :
    (∀ i < k, τ i ∉ B) ∧ ∀ i, k < i → τ i ∉ B ∧ c (τ i) = (k, τ k) := by
  rcases hτ with h | ⟨k', h1, h2, h3⟩
  · exact absurd hk (h k)
  · rcases lt_trichotomy k k' with hlt | rfl | hgt
    · exact absurd hk (h1 k hlt)
    · exact ⟨h1, h3⟩
    · exact absurd hk (h3 k hgt).1

/-- Around a point outside `B` the basic neighbourhood is a singleton. -/
theorem michaelBall_of_notMem {x : M} (hx : x ∉ B) (n : ℕ) : michaelBall B x n = {x} := by
  simp [michaelBall, hx]

/-- In a sequence `ρ ∈ V m σ`, an index `j < m` at which `σ` avoids `B` carries the value `σ j`. -/
theorem apply_eq_of_mem_V {ρ σ : ℕ → M} {m j : ℕ} (h : ρ ∈ V B m σ) (hj : j < m)
    (hσj : σ j ∉ B) : ρ j = σ j := by
  simpa [michaelBall_of_notMem hσj] using h j hj

/-- In a sequence `ρ ∈ V m σ`, an index `j < m` at which `σ` hits `B` carries a value
`(m + 1)⁻¹`-close to `σ j`. -/
theorem dist_lt_of_mem_V {ρ σ : ℕ → M} {m j : ℕ} (h : ρ ∈ V B m σ) (hj : j < m)
    (hσj : σ j ∈ B) : dist (ρ j) (σ j) < ((m : ℝ) + 1)⁻¹ := by
  simpa [michaelBall, hσj] using h j hj

omit [MetricSpace M] in
/-- Two sequences of `E3` that hit `B` at the same index `i` and agree at `i + 1` agree at `i`:
the common value at `i + 1` has label `(i, σ i) = (i, τ i)`. -/
theorem apply_eq_of_apply_succ_eq {σ τ : ℕ → M} (hσ : σ ∈ E3 B c) (hτ : τ ∈ E3 B c) {i : ℕ}
    (hσi : σ i ∈ B) (hτi : τ i ∈ B) (h : σ (i + 1) = τ (i + 1)) : σ i = τ i := by
  have hσ1 := ((eq_of_mem hσ hσi).2 (i + 1) (Nat.lt_succ_self i)).2
  have hτ1 := ((eq_of_mem hτ hτi).2 (i + 1) (Nat.lt_succ_self i)).2
  rw [h, hτ1] at hσ1
  exact (Prod.ext_iff.1 hσ1).2.symm

/-- A set of sequences is closed in `E3` if every point of `E3` outside it has a coordinate `j`
and a neighbourhood `s` of its `j`-th value, open for `michaelTop B`, such that no point of `E3`
with `j`-th value in `s` lies in the set. -/
theorem isClosed_preimage_of_forall_notMem {S : Set (ℕ → M)}
    (h : ∀ τ ∈ E3 B c, τ ∉ S → ∃ j, ∃ s, IsOpen[michaelTop B] s ∧ τ j ∈ s ∧
      ∀ ρ ∈ E3 B c, ρ j ∈ s → ρ ∉ S) :
    IsClosed (Subtype.val ⁻¹' S : Set (E3 B c)) := by
  refine ⟨isOpen_iff_forall_mem_open.2 fun τ hτ ↦ ?_⟩
  obtain ⟨j, s, hs, hτs, hS⟩ := h τ.1 τ.2 hτ
  exact ⟨{ρ : E3 B c | ρ.1 j ∈ s}, fun ρ hρ ↦ hS ρ.1 ρ.2 hρ, isOpen_eval_preimage j hs, hτs⟩

/-- `V t σ` is clopen when every index `k < t` with `σ k ∈ B` also has `k + 1 < t`. -/
theorem isClopen_V {σ : ℕ → M} (hσ : σ ∈ E3 B c) {t : ℕ}
    (ht : ∀ k < t, σ k ∈ B → k + 1 < t) :
    IsClopen (Subtype.val ⁻¹' V B t σ : Set (E3 B c)) := by
  refine ⟨isClosed_preimage_of_forall_notMem fun τ hτE hτ ↦ ?_, isOpen_preimage_V t σ⟩
  simp only [V, Set.mem_pi, mem_Iio, not_forall] at hτ
  obtain ⟨j, hjt, hj⟩ := hτ
  by_cases hσj : σ j ∈ B
  · -- the index where `σ` hits `B`
    simp only [michaelBall, hσj, if_true, Metric.mem_ball, not_lt] at hj
    by_cases hτj : τ j ∈ B
    · -- then `τ j ≠ σ j` and the labels at `j + 1` differ
      have hτ1 := (eq_of_mem hτE hτj).2 (j + 1) (Nat.lt_succ_self j)
      refine ⟨j + 1, {τ (j + 1)}, MichaelTop.isOpen_singleton hτ1.1, rfl, fun ρ _ hρ hρV ↦ ?_⟩
      rw [apply_eq_of_apply_succ_eq hτE hσ hτj hσj ((mem_singleton_iff.1 hρ).symm.trans
        (apply_eq_of_mem_V hρV (ht j hjt hσj)
          ((eq_of_mem hσ hσj).2 (j + 1) (Nat.lt_succ_self j)).1)), dist_self] at hj
      exact absurd hj (not_le.2 (by positivity))
    · refine ⟨j, {τ j}, MichaelTop.isOpen_singleton hτj, rfl, fun ρ _ hρ hρV ↦ ?_⟩
      exact not_lt.2 hj (mem_singleton_iff.1 hρ ▸ dist_lt_of_mem_V hρV hjt hσj)
  · simp only [michaelBall, hσj, if_false, mem_singleton_iff] at hj
    exact ⟨j, {σ j}ᶜ, MichaelTop.isOpen_compl_singleton _, hj,
      fun ρ _ hρ hρV ↦ hρ (apply_eq_of_mem_V hρV hjt hσj)⟩

/-- Every point of `E3` has arbitrarily small clopen basic neighbourhoods. -/
theorem exists_isClopen_V (σ : E3 B c) (s : ℕ) :
    ∃ t, s ≤ t ∧ IsClopen (Subtype.val ⁻¹' V B t σ.1 : Set (E3 B c)) := by
  rcases σ.2 with h | ⟨k, h1, -, h3⟩
  · exact ⟨s, le_rfl, isClopen_V σ.2 fun k _ hk ↦ absurd hk (h k)⟩
  · refine ⟨s + k + 2, by omega, isClopen_V σ.2 fun k' _ hk' ↦ ?_⟩
    rcases lt_trichotomy k' k with hlt | rfl | hgt
    · exact absurd hk' (h1 k' hlt)
    · omega
    · exact absurd hk' (h3 k' hgt).1

/-- `E3` has a base of clopen sets (Kulesza, Trans. AMS 318 (1990), §III, 3.1). -/
theorem isTopologicalBasis_isClopen :
    TopologicalSpace.IsTopologicalBasis {s : Set (E3 B c) | IsClopen s} := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds (fun s hs ↦ hs.isOpen)
    fun σ U hσU hU ↦ ?_
  obtain ⟨s, -, hs⟩ := (hasBasis_nhds σ).mem_iff.1 (hU.mem_nhds hσU)
  obtain ⟨t, hst, ht⟩ := exists_isClopen_V σ s
  exact ⟨_, ht, mem_self_V t σ.1, (preimage_mono (V_anti σ.1 hst)).trans hs⟩


/-! ### Metrizability (Kulesza, §III, 3.2) -/

omit [MetricSpace M] in
/-- Sequences of `E3` hitting `B` at `i` and at `i + 1` respectively disagree at `i + 2`: the
labels there have first components `i` and `i + 1`. -/
theorem apply_add_two_ne {σ τ : ℕ → M} (hσ : σ ∈ E3 B c) (hτ : τ ∈ E3 B c) {i : ℕ}
    (hτi : τ i ∈ B) (hσ1 : σ (i + 1) ∈ B) : σ (i + 2) ≠ τ (i + 2) := by
  intro h
  have hσ2 := ((eq_of_mem hσ hσ1).2 (i + 2) (by omega)).2
  have hτ2 := ((eq_of_mem hτ hτi).2 (i + 2) (by omega)).2
  rw [h, hτ2] at hσ2
  exact absurd (Prod.ext_iff.1 hσ2).1 (by omega)

omit [MetricSpace M] in
/-- If `τ ∈ E3` hits `B` at `i`, any sequence agreeing with `τ` at `i + 1` has there a value
whose label names `τ i`. -/
theorem label_snd_eq_of_apply_succ_eq {σ τ : ℕ → M} (hτ : τ ∈ E3 B c) {i : ℕ} (hτi : τ i ∈ B)
    (h : σ (i + 1) = τ (i + 1)) : (c (σ (i + 1))).2 = τ i := by
  rw [h, ((eq_of_mem hτ hτi).2 (i + 1) (Nat.lt_succ_self i)).2]

/-- For two points of a metric space there is `m` with `(m + 1)⁻¹ < dist x y` unless `x = y`. -/
theorem _root_.exists_nat_inv_lt_dist {X : Type*} [MetricSpace X] (x y : X) :
    ∃ m : ℕ, x ≠ y → ((m : ℝ) + 1)⁻¹ < dist x y := by
  by_cases h : x = y
  · exact ⟨0, fun h' ↦ absurd h h'⟩
  · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (dist_pos.2 h)
    exact ⟨m, fun _ ↦ by simpa [one_div] using hm⟩

/-- In a sequence `ρ ∈ V m τ`, an index `j < m` after the index `i` where `τ ∈ E3` hits `B`
carries the value `τ j`. -/
theorem apply_eq_of_mem_V_of_lt {ρ τ : ℕ → M} (hτ : τ ∈ E3 B c) {m i j : ℕ} (h : ρ ∈ V B m τ)
    (hτi : τ i ∈ B) (hij : i < j) (hj : j < m) : ρ j = τ j :=
  apply_eq_of_mem_V h hj ((eq_of_mem hτ hτi).2 j hij).1

/-- If `ρ` lies in `V m σ` and in `V m τ` for `σ, τ ∈ E3`, and `τ` hits `B` at `i` with
`i + 2 < m`, then the label of `σ (i + 1)` names `τ i`. If `σ (i + 1) ∈ B`, the common value of
`σ`, `ρ`, `τ` at `i + 2` would carry labels with first components `i + 1` and `i`. -/
theorem label_snd_eq_of_mem_V {σ τ ρ : ℕ → M} (hσ : σ ∈ E3 B c) (hτ : τ ∈ E3 B c) {m i : ℕ}
    (hρσ : ρ ∈ V B m σ) (hρτ : ρ ∈ V B m τ) (hτi : τ i ∈ B) (hi : i + 2 < m) :
    (c (σ (i + 1))).2 = τ i := by
  by_cases hσ1 : σ (i + 1) ∈ B
  · exact absurd ((apply_eq_of_mem_V_of_lt hσ hρσ hσ1 (by omega) hi).symm.trans
      (apply_eq_of_mem_V_of_lt hτ hρτ hτi (by omega) hi)) (apply_add_two_ne hσ hτ hτi hσ1)
  · exact label_snd_eq_of_apply_succ_eq hτ hτi ((apply_eq_of_mem_V hρσ (by omega) hσ1).symm.trans
      (apply_eq_of_mem_V_of_lt hτ hρτ hτi (Nat.lt_succ_self i) (by omega)))

/-- If `ρ` lies in `V m σ` and in `V m τ` for `σ, τ ∈ E3`, `τ` hits `B` at `i` with `i + 2 < m`,
and `σ i` is either the point named by the label of `σ (i + 1)` or at distance at least
`(m + 1)⁻¹` from it, then `σ i = τ i`. -/
theorem apply_eq_of_mem_V_of_inv_le_dist {σ τ ρ : ℕ → M} (hσ : σ ∈ E3 B c) (hτ : τ ∈ E3 B c)
    {m i : ℕ} (hρσ : ρ ∈ V B m σ) (hρτ : ρ ∈ V B m τ) (hτi : τ i ∈ B) (hi : i + 2 < m)
    (h : σ i ≠ (c (σ (i + 1))).2 → ((m : ℝ) + 1)⁻¹ ≤ dist (σ i) (c (σ (i + 1))).2) :
    σ i = τ i := by
  have hβ := label_snd_eq_of_mem_V hσ hτ hρσ hρτ hτi hi
  by_cases hσi : σ i ∈ B
  · rwa [((eq_of_mem hσ hσi).2 (i + 1) (Nat.lt_succ_self i)).2] at hβ
  have hd := dist_lt_of_mem_V hρτ (by omega : i < m) hτi
  rw [apply_eq_of_mem_V hρσ (by omega) hσi] at hd
  rw [hβ] at h
  exact absurd (h fun h' ↦ hσi (h' ▸ hτi)) (not_le.2 hd)

/-- Frink's condition for the basic neighbourhoods `V t σ` of `E3`, by the labels. Suppose `V m τ`
meets `V m σ` and `i < n`. If `τ i ∉ B`, the value at `i` is fixed. If `τ i ∈ B` and `σ i ∈ B`,
the common value at `i + 1` has label `(i, τ i) = (i, σ i)`, so `τ i = σ i`. If `τ i ∈ B` and
`σ i ∉ B`: when `σ (i + 1) ∈ B` the common value at `i + 2` would carry labels with first
components `i` and `i + 1`; otherwise the label of `σ (i + 1)` names `τ i`, a point determined by
`σ` and different from `σ i`, hence not `(m + 1)⁻¹`-close to it for large `m`. -/
theorem frink (σ : E3 B c) (n : ℕ) : ∃ m, ∀ τ : E3 B c,
    ((Subtype.val ⁻¹' V B m σ.1 : Set (E3 B c)) ∩ Subtype.val ⁻¹' V B m τ.1).Nonempty →
      (Subtype.val ⁻¹' V B m τ.1 : Set (E3 B c)) ⊆ Subtype.val ⁻¹' V B n σ.1 := by
  choose μ hμ using fun i ↦ exists_nat_inv_lt_dist (σ.1 i) (c (σ.1 (i + 1))).2
  refine ⟨n + 2 + ∑ i ∈ Finset.range n, μ i, fun τ ⟨ρ, hρσ, hρτ⟩ π hπ i hi ↦ ?_⟩
  set m := n + 2 + ∑ i ∈ Finset.range n, μ i with hm_def
  rw [mem_Iio] at hi
  change π.1 i ∈ michaelBall B (σ.1 i) n
  have hρσ' : ρ.1 ∈ V B m σ.1 := hρσ
  have hρτ' : ρ.1 ∈ V B m τ.1 := hρτ
  by_cases hτi : τ.1 i ∈ B
  · -- `σ i = τ i`, since otherwise the label of `σ (i + 1)` names `τ i`, far from `σ i`
    rw [apply_eq_of_mem_V_of_inv_le_dist σ.2 τ.2 hρσ' hρτ' hτi (by omega)
      fun h ↦ (hμ i h).le.trans' ?_]
    · exact MichaelTop.michaelBall_anti _ (by omega) (hπ i (show i < m by omega))
    gcongr
    exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hi)).trans
      (by omega)
  · rw [apply_eq_of_mem_V hπ (by omega) hτi, ← apply_eq_of_mem_V hρτ' (by omega) hτi]
    exact MichaelTop.michaelBall_anti _ (by omega) (hρσ i (show i < m by omega))

/-- `E3` is Hausdorff: `michaelTop B` refines the metric topology. -/
instance t2Space : T2Space (E3 B c) :=
  letI := piTop B
  have : @T2Space M (michaelTop B) := t2Space_antitone MichaelTop.le_metric inferInstance
  have : T2Space (ℕ → M) := @Pi.t2Space ℕ (fun _ ↦ M) (fun _ ↦ michaelTop B) fun _ ↦ this
  inferInstanceAs (T2Space (Subtype (· ∈ E3 B c)))

/-- `E3` is metrizable (Kulesza, §III, 3.2, by Frink's theorem). -/
instance metrizableSpace : TopologicalSpace.MetrizableSpace (E3 B c) :=
  TopologicalSpace.metrizableSpace_of_frink (fun σ t ↦ Subtype.val ⁻¹' V B t σ.1) hasBasis_nhds
    (fun σ _ _ h ↦ preimage_mono (V_anti σ.1 h)) frink

/-! ### Prefixes and Kulesza's Lemma 1.3.1 -/

/-- The sequence that starts with the list `l` and continues with `σ`. -/
def conc (l : List M) (σ : ℕ → M) (i : ℕ) : M :=
  if h : i < l.length then l[i] else σ (i - l.length)

omit [MetricSpace M] in
theorem conc_of_lt {l : List M} (σ : ℕ → M) {i : ℕ} (h : i < l.length) : conc l σ i = l[i] :=
  dif_pos h

omit [MetricSpace M] in
theorem conc_add (l : List M) (σ : ℕ → M) (i : ℕ) : conc l σ (l.length + i) = σ i := by
  simp [conc]

omit [MetricSpace M] in
theorem map_range_conc (l : List M) (σ : ℕ → M) (n : ℕ) :
    (List.range (l.length + n)).map (conc l σ) = l ++ (List.range n).map σ := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
  simp only [List.getElem_map, List.getElem_range]
  by_cases hi : i < l.length
  · rw [conc_of_lt σ hi, List.getElem_append_left hi]
  · rw [List.getElem_append_right (not_lt.1 hi)]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hi)
    simp [conc_add]

omit [MetricSpace M] in
theorem map_range_eq_iff {σ σ' : ℕ → M} {n : ℕ} :
    (List.range n).map σ = (List.range n).map σ' ↔ ∀ i < n, σ i = σ' i := by
  simp [List.map_inj_left]

/-- `V t σ` only depends on the first `t` values of `σ`. -/
theorem V_congr {σ σ' : ℕ → M} {t : ℕ} (h : ∀ i < t, σ i = σ' i) : V B t σ = V B t σ' := by
  ext τ
  simp only [V, Set.mem_pi, mem_Iio]
  exact forall₂_congr fun j hj ↦ by rw [h j hj]

variable (B c) in
/-- The points outside `B` labelled `(k, b)`: Kulesza's set `A_{b,k}`. -/
def Lab (k : ℕ) (b : M) : Set M := {a | a ∉ B ∧ c a = (k, b)}

omit [MetricSpace M] in
/-- A list outside `B`, a point of `B`, then a sequence labelled by the position and the point:
a sequence of `E3`. -/
theorem conc_mem_E3 {p : List M} (hp : ∀ x ∈ p, x ∉ B) {b : M} (hb : b ∈ B) {d : ℕ → M}
    (hd : ∀ i, d i ∈ Lab B c p.length b) : conc (p ++ [b]) d ∈ E3 B c := by
  refine Or.inr ⟨p.length, fun i hi ↦ ?_, ?_, fun i hi ↦ ?_⟩
  · rw [conc_of_lt d (by simp; omega), List.getElem_append_left hi]
    exact hp _ (List.getElem_mem hi)
  · rw [conc_of_lt d (by simp)]
    simpa using hb
  · have h1 : conc (p ++ [b]) d p.length = b := by rw [conc_of_lt d (by simp)]; simp
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt hi
    have := conc_add (p ++ [b]) d j
    simp only [List.length_append, List.length_singleton] at this
    rw [h1, show p.length + j + 1 = p.length + 1 + j by omega, this]
    exact hd j

omit [MetricSpace M] in
/-- A sequence outside `B` belongs to `E3`. -/
theorem mem_E3_of_forall_notMem {σ : ℕ → M} (hσ : ∀ i, σ i ∉ B) : σ ∈ E3 B c := Or.inl hσ

omit [MetricSpace M] in
/-- The first `|p| + 1 + t` values of the sequence that starts with `p`, `b` and continues with
`d`. -/
theorem map_range_conc_append_singleton (p : List M) (b : M) (d : ℕ → M) (t : ℕ) :
    (List.range (p.length + 1 + t)).map (conc (p ++ [b]) d) = p ++ b :: (List.range t).map d := by
  have := map_range_conc (p ++ [b]) d t
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at this
  exact this

/-- For an open cover `U` of `E3`, every sequence has a neighbourhood `V t σ` inside some
member of the cover. -/
theorem exists_preimage_V_subset {ι : Type*} {U : ι → Set (E3 B c)} (hUo : ∀ i, IsOpen (U i))
    (hU : ∀ σ, ∃ i, σ ∈ U i) (σ : E3 B c) : ∃ i t, Subtype.val ⁻¹' V B t σ.1 ⊆ U i := by
  obtain ⟨i, hi⟩ := hU σ
  obtain ⟨t, -, ht⟩ := (hasBasis_nhds σ).mem_iff.1 ((hUo i).mem_nhds hi)
  exact ⟨i, t, ht⟩

/-- If `σ` agrees with `τ` on the first `s ≥ t` indices and the neighbourhood `V t τ` lies in
`W`, then so does the neighbourhood `V s σ`. -/
theorem preimage_V_subset_of_map_range_eq {σ τ : ℕ → M} {s t : ℕ} {W : Set (E3 B c)}
    (hts : t ≤ s) (h : (List.range s).map σ = (List.range s).map τ)
    (ht : Subtype.val ⁻¹' V B t τ ⊆ W) : Subtype.val ⁻¹' V B s σ ⊆ W := by
  rw [map_range_eq_iff] at h
  rw [V_congr h]
  exact (preimage_mono (V_anti _ hts)).trans ht

/-- **Kulesza's Lemma 1.3.1.** Let `U` be a countable open cover of `E3`, `p` a list of points
outside `B` and `b ∈ B` with uncountably many points labelled `(p.length, b)`. Then for some
member `U i` and some length `m` there is an uncountably full set `C` of continuations such that
every sequence starting with `p`, `b` and a list of `C` has its neighbourhood `V (|p| + 1 + m)`
inside `U i`. -/
theorem exists_uncountablyFull_V_subset {ι : Type*} [Countable ι] {U : ι → Set (E3 B c)}
    (hUo : ∀ i, IsOpen (U i)) (hU : ∀ σ, ∃ i, σ ∈ U i) {p : List M} (hp : ∀ x ∈ p, x ∉ B)
    {b : M} (hb : b ∈ B) (hlab : ¬ (Lab B c p.length b).Countable) :
    ∃ i m, ∃ C : Set (List M), UncountablyFull (Lab B c p.length b) m C ∧
      ∀ d ∈ C, ∀ σ : E3 B c, (List.range (p.length + 1 + m)).map σ.1 = p ++ b :: d →
        Subtype.val ⁻¹' V B (p.length + 1 + m) σ.1 ⊆ U i := by
  let T' : ι → ℕ → Set (List M) := fun i n ↦ {l | ∀ σ : E3 B c,
    (List.range (p.length + 1 + n)).map σ.1 = p ++ b :: l →
      Subtype.val ⁻¹' V B (p.length + 1 + n) σ.1 ⊆ U i}
  have hT : ∀ d : ℕ → M, (∀ i, d i ∈ Lab B c p.length b) →
      ∃ n, (List.range n).map d ∈ ⋃ i, T' i n := by
    intro d hd
    obtain ⟨i, t, ht⟩ := exists_preimage_V_subset hUo hU ⟨conc (p ++ [b]) d, conc_mem_E3 hp hb hd⟩
    refine ⟨t, mem_iUnion.2 ⟨i, fun σ hσ ↦ ?_⟩⟩
    rw [← map_range_conc_append_singleton] at hσ
    exact preimage_V_subset_of_map_range_eq (by omega) hσ ht
  obtain ⟨m, hm⟩ := exists_uncountablyFull_of_forall_prefix hlab (fun n ↦ ⋃ i, T' i n) hT
  obtain ⟨i, hi⟩ := hm.of_iUnion
  exact ⟨i, m, T' i m, hi, fun d hd σ hσ ↦ hd σ hσ⟩


omit [MetricSpace M] in
theorem map_range_eq_iff' {σ : ℕ → M} {n : ℕ} {l : List M} :
    (List.range n).map σ = l ↔ n = l.length ∧ ∀ i (h : i < l.length), σ i = l[i] := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨rfl, h⟩
    exact List.ext_getElem (by simp) fun i h₁ h₂ ↦ by simp [h i h₂]

omit [MetricSpace M] in
/-- A prefix of a prefix. -/
theorem map_range_of_append {σ : ℕ → M} {l l' : List M}
    (h : (List.range (l.length + l'.length)).map σ = l ++ l') :
    (List.range l.length).map σ = l := by
  rw [map_range_eq_iff'] at h ⊢
  refine ⟨rfl, fun i hi ↦ ?_⟩
  rw [h.2 i (by simp; omega), List.getElem_append_left hi]

variable (B c) in
/-- Every sequence of `E3` that starts with `q ++ d` for some `d ∈ C` lies in `W`. -/
def ConeIn (q : List M) (C : Set (List M)) (W : Set (E3 B c)) : Prop :=
  ∀ d ∈ C, ∀ σ : E3 B c, (List.range (q.length + d.length)).map σ.1 = q ++ d → σ ∈ W

omit [MetricSpace M] in
theorem getElem_append_cons_of_ne {q d : List M} {x y : M} {j : ℕ}
    (h₁ : j < (q ++ x :: d).length) (h₂ : j < (q ++ y :: d).length) (hj : j ≠ q.length) :
    (q ++ x :: d)[j] = (q ++ y :: d)[j] := by
  by_cases hq : j < q.length
  · rw [List.getElem_append_left hq, List.getElem_append_left hq]
  · have : j - q.length ≠ 0 := by omega
    simp [List.getElem_append, hq, List.getElem_cons, this]

omit [MetricSpace M] in
/-- A list continued by a constant sequence: if the list and the constant lie in `S`, so does every
value. -/
theorem conc_const_mem {l : List M} {S : Set M} (hl : ∀ y ∈ l, y ∈ S) {e : M} (he : e ∈ S)
    (i : ℕ) : conc l (fun _ ↦ e) i ∈ S := by
  simp only [conc]
  split_ifs with h
  · exact hl _ (List.getElem_mem h)
  · exact he

omit [MetricSpace M] in
/-- A list `q` outside `B`, a point `b ∈ B` and a list `d` of points labelled `(|q|, b)` form a
prefix of a sequence of `E3`, as soon as some point carries this label. -/
theorem exists_mem_E3_map_range_eq {q : List M} (hq : ∀ x ∈ q, x ∉ B) {b : M} (hb : b ∈ B)
    {d : List M} (hd : ∀ y ∈ d, y ∈ Lab B c q.length b) (hne : (Lab B c q.length b).Nonempty) :
    ∃ σ ∈ E3 B c, (List.range (q.length + 1 + d.length)).map σ = q ++ b :: d := by
  obtain ⟨e₀, he₀⟩ := hne
  refine ⟨conc (q ++ [b]) (conc d fun _ ↦ e₀), conc_mem_E3 hq hb (conc_const_mem hd he₀), ?_⟩
  have h1 := map_range_conc (q ++ [b]) (conc d fun _ ↦ e₀) d.length
  have h2 := map_range_conc d (fun _ ↦ e₀) 0
  simp only [add_zero, List.range_zero, List.map_nil, List.append_nil] at h2
  simp only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] at h1
  rw [h1, h2]

/-- Two sequences starting with `q ++ x :: d` and `q ++ b :: d`, where `b ∈ B` and `x` is within
`(t + 1)⁻¹` of `b` for `t = |q| + 1 + |d|`: the first lies in the neighbourhood `V t` of the
second. -/
theorem mem_V_of_map_range_eq_append_cons {q d : List M} {x b : M} (hb : b ∈ B) {ρ ρ' : ℕ → M}
    (hx : dist x b < (((q.length + 1 + d.length : ℕ) : ℝ) + 1)⁻¹)
    (hρ : (List.range (q.length + 1 + d.length)).map ρ = q ++ x :: d)
    (hρ' : (List.range (q.length + 1 + d.length)).map ρ' = q ++ b :: d) :
    ρ ∈ V B (q.length + 1 + d.length) ρ' := by
  intro j hj
  have hjl : j < q.length + 1 + d.length := hj
  rw [map_range_eq_iff'] at hρ hρ'
  by_cases hjq : j = q.length
  · subst hjq
    have e1 : ρ q.length = x := by simp [hρ.2 q.length (by simp)]
    have e2 : ρ' q.length = b := by simp [hρ'.2 q.length (by simp)]
    simpa only [michaelBall, e1, e2, hb, if_true, Metric.mem_ball] using hx
  · have e : ρ j = ρ' j := by
      rw [hρ.2 j (by simp; omega), hρ'.2 j (by simp; omega)]
      exact getElem_append_cons_of_ne _ _ hjq
    rw [e]
    exact MichaelTop.mem_michaelBall _ _

/-- Lemma 1.3.1 turned into cones: a point `x` close enough to `b` can replace `b`. -/
theorem coneIn_of_V_subset {q : List M} (hq : ∀ x ∈ q, x ∉ B) {b : M} (hb : b ∈ B) {m : ℕ}
    {C : Set (List M)} {W : Set (E3 B c)} (hne : (Lab B c q.length b).Nonempty)
    (hC : ∀ d ∈ C, ∀ σ : E3 B c, (List.range (q.length + 1 + m)).map σ.1 = q ++ b :: d →
      Subtype.val ⁻¹' V B (q.length + 1 + m) σ.1 ⊆ W)
    {x : M} (hx : dist x b < (((q.length + 1 + m : ℕ) : ℝ) + 1)⁻¹) :
    ConeIn B c (q ++ [x]) {d ∈ C | d.length = m ∧ ∀ y ∈ d, y ∈ Lab B c q.length b} W := by
  rintro d ⟨hdC, rfl, hdY⟩ σ hσ
  obtain ⟨σ', hσ'E, hσ'⟩ := exists_mem_E3_map_range_eq hq hb hdY hne
  refine hC d hdC ⟨σ', hσ'E⟩ hσ' (mem_V_of_map_range_eq_append_cons hb hx ?_ hσ')
  simpa only [List.length_append, List.length_singleton, List.append_assoc,
    List.singleton_append] using hσ

omit [MetricSpace M] in
/-- From a cone over `q` built on an uncountably full set, a cone over `q ++ [x]` for some `x`
in any set `S` with countable complement. -/
theorem exists_coneIn_cons (hA : ¬ (Bᶜ).Countable) {q : List M} {m : ℕ} {C : Set (List M)}
    {W : Set (E3 B c)} (hC : UncountablyFull Bᶜ m C) (hW : ConeIn B c q C W) {S : Set M}
    (hS : (Sᶜ).Countable) :
    ∃ x ∈ S, x ∉ B ∧ ∃ n D, UncountablyFull Bᶜ n D ∧ ConeIn B c (q ++ [x]) D W := by
  cases m with
  | zero =>
    obtain ⟨x, hxB, hxS⟩ := nonempty_of_not_countable (s := Bᶜ ∩ S) (fun h ↦ hA ((h.union hS).mono
      fun y hy ↦ by by_cases hyS : y ∈ S <;> simp_all))
    refine ⟨x, hxS, hxB, 0, {[]}, rfl, fun d hd σ hσ ↦ ?_⟩
    rw [mem_singleton_iff] at hd
    subst hd
    simp only [List.length_nil, add_zero, List.append_nil] at hσ
    exact hW [] hC σ (by simpa using map_range_of_append (l' := [x]) (by simpa using hσ))
  | succ n =>
    rw [uncountablyFull_succ] at hC
    obtain ⟨x, ⟨hxB, hxC⟩, hxS⟩ := nonempty_of_not_countable
      (s := {x | x ∈ Bᶜ ∧ UncountablyFull Bᶜ n {t | x :: t ∈ C}} ∩ S) (fun h ↦ hC ((h.union hS).mono
      fun y hy ↦ by by_cases hyS : y ∈ S <;> simp_all))
    refine ⟨x, hxS, hxB, n, _, hxC, fun d hd σ hσ ↦ hW (x :: d) hd σ ?_⟩
    simp only [List.length_append, List.append_assoc, List.singleton_append,
      List.length_cons] at hσ ⊢
    rwa [show q.length + (d.length + 1) = q.length + 1 + d.length by omega]


/-- If the union of two open sets indexed by `Bool` is preconnected and they do not meet, one of
them is empty. -/
theorem _root_.IsPreconnected.exists_eq_empty_of_not_nonempty_inter {X : Type*}
    [TopologicalSpace X] {W : Bool → Set X} (h : IsPreconnected (W true ∪ W false))
    (ho : ∀ j, IsOpen (W j)) (hd : ¬ (W true ∩ W false).Nonempty) : ∃ j, W j = ∅ := by
  by_contra hne
  simp only [not_exists, ← ne_eq, ← nonempty_iff_ne_empty] at hne
  obtain ⟨y, hy⟩ := hne true
  obtain ⟨z, hz⟩ := hne false
  obtain ⟨w, -, hw⟩ := h (W true) (W false) (ho true) (ho false) subset_rfl
    ⟨y, Or.inl hy, hy⟩ ⟨z, Or.inr hz, hz⟩
  exact hd ⟨w, hw⟩

/-- If every nonempty open set meets the complement of `B`, then two open sets indexed by `Bool`
that meet have a common point outside `B`. -/
theorem _root_.exists_notMem_forall_mem_of_inter_nonempty {X : Type*} [TopologicalSpace X]
    {B : Set X} (hdense : ∀ W : Set X, IsOpen W → W.Nonempty → (W \ B).Nonempty)
    {W : Bool → Set X} (ho : ∀ j, IsOpen (W j)) (h : (W true ∩ W false).Nonempty) :
    ∃ x, x ∉ B ∧ ∀ j, x ∈ W j := by
  obtain ⟨x, ⟨hx1, hx2⟩, hxB⟩ := hdense _ ((ho true).inter (ho false)) h
  exact ⟨x, hxB, fun j ↦ by cases j <;> assumption⟩

/-- A point of `W true ∪ W false` lies in every `W j` other than an empty one `W j₀`. -/
theorem _root_.mem_apply_of_mem_union_of_eq_empty {X : Type*} {W : Bool → Set X} {x : X}
    {j j₀ : Bool} (hx : x ∈ W true ∪ W false) (h₀ : W j₀ = ∅) (hj : j ≠ j₀) : x ∈ W j := by
  have hx0 : x ∉ W j₀ := h₀ ▸ notMem_empty x
  rcases hx with h | h <;> cases j <;> cases j₀ <;> simp_all

/-- If every point of `s` has a neighbourhood on which `p j` holds for some `j`, then `s` is covered
by open sets `W j` on which `p j` holds (take `W j` to be the interior of `{y | p j y}`). -/
theorem _root_.exists_isOpen_cover_of_forall_eventually {X ι : Type*} [TopologicalSpace X]
    {s : Set X} {p : ι → X → Prop} (h : ∀ x ∈ s, ∃ j, ∀ᶠ y in 𝓝 x, p j y) :
    ∃ W : ι → Set X, (∀ j, IsOpen (W j)) ∧ (∀ x ∈ s, ∃ j, x ∈ W j) ∧ ∀ j, ∀ x ∈ W j, p j x :=
  ⟨fun j ↦ interior {y | p j y}, fun _ ↦ isOpen_interior,
    fun x hx ↦ (h x hx).imp fun _ hj ↦ mem_interior_iff_mem_nhds.2 hj,
    fun _ _ hx ↦ interior_subset hx⟩

/-- Kulesza's Lemma 1.3.1 near a point: for a countable open cover `U` of `E3`, a list `q`
outside `B` and a point `b ∈ B` with uncountably many points labelled `(q.length, b)`, there is a
member `U j` such that `q` extended by any point `x` close to `b` carries a cone on an uncountably
full set inside `U j` (by `exists_uncountablyFull_V_subset` and `coneIn_of_V_subset`). -/
theorem exists_eventually_coneIn {ι : Type*} [Countable ι] {U : ι → Set (E3 B c)}
    (hUo : ∀ i, IsOpen (U i)) (hU : ∀ σ, ∃ i, σ ∈ U i) {q : List M} (hq : ∀ x ∈ q, x ∉ B)
    {b : M} (hb : b ∈ B) (hlab : ¬ (Lab B c q.length b).Countable) :
    ∃ j, ∀ᶠ x in 𝓝 b, ∃ n D, UncountablyFull Bᶜ n D ∧ ConeIn B c (q ++ [x]) D (U j) := by
  obtain ⟨j, m, C, hCf, hCV⟩ := exists_uncountablyFull_V_subset hUo hU hq hb hlab
  refine ⟨j, Metric.eventually_nhds_iff.2
    ⟨(((q.length + 1 + m : ℕ) : ℝ) + 1)⁻¹, by positivity, fun x hx ↦ ?_⟩⟩
  exact ⟨m, _, hCf.restrict.mono_set fun y hy ↦ hy.1,
    coneIn_of_V_subset hq hb (nonempty_of_not_countable hlab) hCV hx⟩

/-- The first half of Kulesza's Lemma 1.3.2: for an open cover `U` of `E3` by two sets and a list
`q` outside `B`, there are open sets `Wj j` covering `B` such that `q` extended by any point of
`Wj j` carries a cone on an uncountably full set inside `U j`. The sets `Wj j` come from small
balls around the points of `B`, by `exists_eventually_coneIn`. -/
theorem exists_isOpen_coneIn (hlab : ∀ k, ∀ b ∈ B, ¬ (Lab B c k b).Countable)
    {U : Bool → Set (E3 B c)} (hUo : ∀ j, IsOpen (U j)) (hU : ∀ σ, ∃ j, σ ∈ U j)
    {q : List M} (hq : ∀ x ∈ q, x ∉ B) :
    ∃ Wj : Bool → Set M, (∀ j, IsOpen (Wj j)) ∧ B ⊆ Wj true ∪ Wj false ∧
      ∀ j, ∀ x ∈ Wj j, ∃ n D, UncountablyFull Bᶜ n D ∧ ConeIn B c (q ++ [x]) D (U j) := by
  obtain ⟨Wj, hWo, hBW, hW⟩ := exists_isOpen_cover_of_forall_eventually fun b hb ↦
    exists_eventually_coneIn hUo hU hq hb (hlab q.length b hb)
  refine ⟨Wj, hWo, fun b hb ↦ ?_, hW⟩
  obtain ⟨j, hj⟩ := hBW b hb
  cases j
  exacts [Or.inr hj, Or.inl hj]

/-- **Kulesza's Lemma 1.3.2.** Let `U` be an open cover of `E3` by two sets and `q` a list outside
`B` carrying, for each of the two sets, a cone on an uncountably full set inside it. Then `q` can be
extended by one point outside `B` keeping this property. The plane-specific inputs are
hypotheses: open sets containing `B` have countable complement (a Bernstein set), such open sets are
preconnected (the plane minus a countable set), and nonempty open sets meet the complement of
`B`. -/
theorem exists_step
    (hcount : ∀ W : Set M, IsOpen W → B ⊆ W → (Wᶜ).Countable)
    (hconn : ∀ W : Set M, IsOpen W → (Wᶜ).Countable → IsPreconnected W)
    (hdense : ∀ W : Set M, IsOpen W → W.Nonempty → (W \ B).Nonempty)
    (hA : ¬ (Bᶜ).Countable) (hlab : ∀ k, ∀ b ∈ B, ¬ (Lab B c k b).Countable)
    {U : Bool → Set (E3 B c)} (hUo : ∀ j, IsOpen (U j)) (hU : ∀ σ, ∃ j, σ ∈ U j)
    {q : List M} (hq : ∀ x ∈ q, x ∉ B)
    (hC : ∀ j, ∃ m C, UncountablyFull Bᶜ m C ∧ ConeIn B c q C (U j)) :
    ∃ x, x ∉ B ∧ ∀ j, ∃ m D, UncountablyFull Bᶜ m D ∧ ConeIn B c (q ++ [x]) D (U j) := by
  obtain ⟨Wj, hWjo, hBW, hmemWj⟩ := exists_isOpen_coneIn hlab hUo hU hq
  have hWo : IsOpen (Wj true ∪ Wj false) := (hWjo true).union (hWjo false)
  have hWc := hcount _ hWo hBW
  by_cases hint : (Wj true ∩ Wj false).Nonempty
  · obtain ⟨x, hxB, hx⟩ := exists_notMem_forall_mem_of_inter_nonempty hdense hWjo hint
    exact ⟨x, hxB, fun j ↦ hmemWj j x (hx j)⟩
  · obtain ⟨j₀, hj₀⟩ := (hconn _ hWo hWc).exists_eq_empty_of_not_nonempty_inter hWjo hint
    obtain ⟨m₀, C₀, hC₀, hW₀⟩ := hC j₀
    obtain ⟨x, hxW, hxB, n, D, hD, hDc⟩ := exists_coneIn_cons hA hC₀ hW₀ hWc
    refine ⟨x, hxB, fun j ↦ ?_⟩
    by_cases hj : j = j₀
    · exact hj ▸ ⟨n, D, hD, hDc⟩
    · exact hmemWj j x (mem_apply_of_mem_union_of_eq_empty hxW hj₀ hj)

/-- The sequences of `E3` starting with a given point and then a point of a closed set form a
closed set. -/
theorem isClosed_setOf_apply_zero_eq_apply_one_mem (a : M) {S : Set M} (hS : IsClosed S) :
    IsClosed {σ : E3 B c | σ.1 0 = a ∧ σ.1 1 ∈ S} := by
  have : {σ : E3 B c | σ.1 0 = a ∧ σ.1 1 ∈ S}ᶜ =
      {σ : E3 B c | σ.1 0 ∈ ({a}ᶜ : Set M)} ∪ {σ | σ.1 1 ∈ Sᶜ} := by
    ext σ
    simp only [mem_compl_iff, mem_ofPred_eq, mem_union, mem_singleton_iff, not_and_or]
  rw [← isOpen_compl_iff, this]
  exact (isOpen_eval_preimage 0 (MichaelTop.isOpen_compl_singleton a)).union
    (isOpen_eval_preimage 1 (MichaelTop.isOpen_of_isOpen hS.isOpen_compl))

omit [MetricSpace M] in
/-- The one-point lists of a set `S` with uncountably many points outside `B` form an uncountably
full set of length one. -/
theorem uncountablyFull_singletons {S : Set M} (hS : ¬ (S \ B).Countable) :
    UncountablyFull Bᶜ 1 {l | ∃ x ∈ S \ B, l = [x]} := by
  rw [uncountablyFull_succ]
  intro hc
  refine hS (hc.mono fun x hx ↦ ?_)
  exact ⟨hx.2, ⟨x, hx, rfl⟩⟩

omit [MetricSpace M] in
/-- If `W` contains every sequence of `E3` starting with `a` and then a point of `S`, then `W`
contains the cone over `[a]` on the one-point lists of `S \ B`. -/
theorem coneIn_singletons {a : M} {S : Set M} {W : Set (E3 B c)}
    (hW : ∀ σ : E3 B c, σ.1 0 = a → σ.1 1 ∈ S → σ ∈ W) :
    ConeIn B c [a] {l | ∃ x ∈ S \ B, l = [x]} W := by
  rintro d ⟨x, hx, rfl⟩ σ hσ
  rw [map_range_eq_iff'] at hσ
  have h0 : σ.1 0 = a := by simpa using hσ.2 0 (by simp)
  have h1 : σ.1 1 = x := by simpa using hσ.2 1 (by simp)
  exact hW σ h0 (h1 ▸ hx.1)

/-- A sequence `τ` starting with a list `l ++ d`, where `l` is an initial segment of `σ` of length
at least `t`, lies in the neighbourhood `V t σ`. -/
theorem mem_V_of_map_range_eq_append {σ τ : ℕ → M} {l d : List M} {t : ℕ} (ht : t ≤ l.length)
    (hσ : (List.range l.length).map σ = l)
    (hτ : (List.range (l.length + d.length)).map τ = l ++ d) : τ ∈ V B t σ := by
  have h := (map_range_of_append hτ).trans hσ.symm
  rw [map_range_eq_iff] at h
  rw [V_congr fun i hi ↦ (h i (hi.trans_le ht)).symm]
  exact mem_self_V t τ

/-- For a sequence `σ` outside `B`, a cone on an uncountably full set over an initial segment of
`σ` of length `n ≥ t` contains a point of `E3` in the neighbourhood `V t σ` (a sequence outside
`B` continuing the segment by a list of the cone base). -/
theorem exists_mem_V_of_coneIn {σ : ℕ → M} (hσB : ∀ i, σ i ∉ B) {n m t : ℕ} (ht : t ≤ n)
    {C : Set (List M)} {W : Set (E3 B c)} (hCf : UncountablyFull Bᶜ m C)
    (hC : ConeIn B c ((List.range n).map σ) C W) : ∃ τ ∈ W, τ.1 ∈ V B t σ := by
  obtain ⟨d, hdC, -, hdY⟩ := hCf.exists_mem
  set L := (List.range n).map σ with hL
  have hLB : ∀ x ∈ L, x ∉ B := fun x hx ↦ by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact hσB i
  have hτB : ∀ i, conc (L ++ d) (fun _ ↦ σ 0) i ∉ B :=
    conc_const_mem (S := Bᶜ) (fun y hy ↦ (List.mem_append.1 hy).elim (hLB y) (hdY y)) (hσB 0)
  have hτpre : (List.range (L.length + d.length)).map (conc (L ++ d) fun _ ↦ σ 0) = L ++ d := by
    simpa using map_range_conc (L ++ d) (fun _ ↦ σ 0) 0
  refine ⟨⟨_, mem_E3_of_forall_notMem hτB⟩, hC d hdC _ hτpre, ?_⟩
  exact mem_V_of_map_range_eq_append (by simpa [hL] using ht) (by simp [hL]) hτpre

/-- Let `E3` be the union of two disjoint open sets `U j`. No sequence outside `B` has, over each
of its initial segments, cones on uncountably full sets inside both `U j`. -/
theorem not_forall_coneIn {U : Bool → Set (E3 B c)} (hUo : ∀ j, IsOpen (U j))
    (hU : ∀ σ, ∃ j, σ ∈ U j) (hUd : ∀ σ j, σ ∈ U j → σ ∈ U (!j) → False) {σ : ℕ → M}
    (hσB : ∀ i, σ i ∉ B) (hcone : ∀ n j, ∃ m C, UncountablyFull Bᶜ m C ∧
      ConeIn B c ((List.range (n + 1)).map σ) C (U j)) : False := by
  let σE : E3 B c := ⟨σ, mem_E3_of_forall_notMem hσB⟩
  obtain ⟨j, hj⟩ := hU σE
  obtain ⟨t, -, ht⟩ := (hasBasis_nhds σE).mem_iff.1 ((hUo j).mem_nhds hj)
  obtain ⟨m, C, hCf, hCc⟩ := hcone t (!j)
  obtain ⟨τ, hτ, hτV⟩ := exists_mem_V_of_coneIn hσB (Nat.le_succ t) hCf hCc
  exact hUd τ j (ht hτV) hτ

/-- Kulesza's 1.3.3 for an open partition: under the hypotheses of `exists_step`, if `E3` is the
union of two disjoint open sets `U j`, no point `a ∉ B` carries cones on uncountably full sets
inside both `U j` (otherwise `exists_step` extends `[a]` forever, against `not_forall_coneIn`). -/
theorem not_coneIn_of_isOpen
    (hcount : ∀ W : Set M, IsOpen W → B ⊆ W → (Wᶜ).Countable)
    (hconn : ∀ W : Set M, IsOpen W → (Wᶜ).Countable → IsPreconnected W)
    (hdense : ∀ W : Set M, IsOpen W → W.Nonempty → (W \ B).Nonempty)
    (hA : ¬ (Bᶜ).Countable) (hlab : ∀ k, ∀ b ∈ B, ¬ (Lab B c k b).Countable)
    {U : Bool → Set (E3 B c)} (hUo : ∀ j, IsOpen (U j)) (hU : ∀ σ, ∃ j, σ ∈ U j)
    (hUd : ∀ σ j, σ ∈ U j → σ ∈ U (!j) → False) {a : M} (ha : a ∉ B)
    (hC : ∀ j, ∃ m C, UncountablyFull Bᶜ m C ∧ ConeIn B c [a] C (U j)) : False := by
  let P : List M → Prop := fun q ↦ (∀ x ∈ q, x ∉ B) ∧
    ∀ j, ∃ m C, UncountablyFull Bᶜ m C ∧ ConeIn B c q C (U j)
  have hstep (q : List M) (hq : P q) : ∃ x, P (q ++ [x]) := by
    obtain ⟨x, hxB, hx⟩ := exists_step hcount hconn hdense hA hlab hUo hU hq.1 hq.2
    exact ⟨x, fun y hy ↦ (List.mem_append.1 hy).elim (hq.1 y)
      fun h ↦ List.mem_singleton.1 h ▸ hxB, hx⟩
  obtain ⟨σ, -, hσ⟩ := List.exists_seq_forall_map_range (P := P) ⟨by simpa using ha, hC⟩ hstep
  exact not_forall_coneIn hUo hU hUd
    (fun i ↦ (hσ i).1 _ (List.mem_map.2 ⟨i, List.mem_range.2 (Nat.lt_succ_self i), rfl⟩))
    fun n ↦ (hσ n).2

/-- Kulesza's 1.3.3 for a clopen set: under the hypotheses of `exists_step`, no point `a ∉ B`
carries cones on uncountably full sets inside both a clopen set `U₀` of `E3` and its complement. -/
theorem not_coneIn_of_isClopen
    (hcount : ∀ W : Set M, IsOpen W → B ⊆ W → (Wᶜ).Countable)
    (hconn : ∀ W : Set M, IsOpen W → (Wᶜ).Countable → IsPreconnected W)
    (hdense : ∀ W : Set M, IsOpen W → W.Nonempty → (W \ B).Nonempty)
    (hA : ¬ (Bᶜ).Countable) (hlab : ∀ k, ∀ b ∈ B, ¬ (Lab B c k b).Countable)
    {U₀ : Set (E3 B c)} (hU₀ : IsClopen U₀) {a : M} (ha : a ∉ B)
    (h₁ : ∃ m C, UncountablyFull Bᶜ m C ∧ ConeIn B c [a] C U₀)
    (h₂ : ∃ m C, UncountablyFull Bᶜ m C ∧ ConeIn B c [a] C U₀ᶜ) : False := by
  refine not_coneIn_of_isOpen hcount hconn hdense hA hlab (U := fun j ↦ cond j U₀ U₀ᶜ)
    (fun j ↦ ?_) (fun σ ↦ ?_) (fun σ j h h' ↦ ?_) ha fun j ↦ ?_
  · cases j
    exacts [hU₀.isClosed.isOpen_compl, hU₀.isOpen]
  · by_cases h : σ ∈ U₀
    exacts [⟨true, h⟩, ⟨false, h⟩]
  · cases j
    exacts [h h', h' h]
  · cases j
    exacts [h₂, h₁]

/-- **Kulesza's 1.3.3: `Ind E3 > 0`.** Under the hypotheses of `exists_step`, if two disjoint
closed sets of `M` both have uncountably many points outside `B`, then `E3` has two disjoint closed
sets (sequences starting with a fixed point outside `B` and then a point of one of the two sets)
that no clopen set separates. -/
theorem not_clopenSeparated
    (hcount : ∀ W : Set M, IsOpen W → B ⊆ W → (Wᶜ).Countable)
    (hconn : ∀ W : Set M, IsOpen W → (Wᶜ).Countable → IsPreconnected W)
    (hdense : ∀ W : Set M, IsOpen W → W.Nonempty → (W \ B).Nonempty)
    (hA : ¬ (Bᶜ).Countable) (hlab : ∀ k, ∀ b ∈ B, ¬ (Lab B c k b).Countable)
    {a : M} (ha : a ∉ B) {S : Bool → Set M} (hSc : ∀ j, IsClosed (S j))
    (hS : Disjoint (S true) (S false)) (hSu : ∀ j, ¬ (S j \ B).Countable) :
    ¬ ClopenSeparated (E3 B c) := by
  intro hsep
  -- a clopen set separating the two closed sets carries cones over `[a]` on both sides
  obtain ⟨U₀, hU₀, hFU, hUG⟩ := hsep _ _ (isClosed_setOf_apply_zero_eq_apply_one_mem a (hSc true))
    (isClosed_setOf_apply_zero_eq_apply_one_mem a (hSc false))
    (Set.disjoint_left.2 fun σ h₁ h₂ ↦ Set.disjoint_left.1 hS h₁.2 h₂.2)
  exact not_coneIn_of_isClopen hcount hconn hdense hA hlab hU₀ ha
    ⟨1, _, uncountablyFull_singletons (hSu true), coneIn_singletons fun σ h0 h1 ↦ hFU ⟨h0, h1⟩⟩
    ⟨1, _, uncountablyFull_singletons (hSu false),
      coneIn_singletons fun σ h0 h1 hσU ↦ Set.disjoint_left.1 hUG hσU ⟨h0, h1⟩⟩


/-! ### Kulesza's example in the plane -/

section Plane

open Cardinal

theorem not_countable_of_mk {s : Set ℝ} (h : #s = 𝔠) : ¬ s.Countable := fun hs ↦
  absurd (le_aleph0_iff_set_countable.2 hs) (by rw [h]; exact not_le.2 aleph0_lt_continuum)

/-- A vertical segment `{x} × [a, b]` with `a < b` is closed and uncountable. -/
theorem isClosed_and_not_countable_image_Icc (x : ℝ) {a b : ℝ} (hab : a < b) :
    IsClosed ((fun t : ℝ ↦ (x, t)) '' Icc a b) ∧ ¬ ((fun t : ℝ ↦ (x, t)) '' Icc a b).Countable := by
  refine ⟨(isCompact_Icc.image (by fun_prop)).isClosed, fun h ↦ ?_⟩
  have hinj : Function.Injective (fun t : ℝ ↦ (x, t)) := fun _ _ h ↦ (Prod.ext_iff.1 h).2
  exact not_countable_of_mk (mk_Icc_real hab)
    ((h.preimage hinj).mono (subset_preimage_image _ _))

/-- A Bernstein set in the plane meets every nonempty open set. -/
theorem _root_.IsBernsteinSet.inter_nonempty_of_isOpen_plane {B : Set (ℝ × ℝ)}
    (hB : IsBernsteinSet B) {W : Set (ℝ × ℝ)} (hW : IsOpen W) (hne : W.Nonempty) :
    (W ∩ B).Nonempty := by
  obtain ⟨y, hy⟩ := hne
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW y hy
  obtain ⟨hc, hu⟩ := isClosed_and_not_countable_image_Icc y.1 (a := y.2 - ε / 2) (b := y.2)
    (by linarith)
  obtain ⟨z, hz, hzB⟩ := (hB _ hc hu).1
  refine ⟨z, hball ?_, hzB⟩
  obtain ⟨t, ⟨ht1, ht2⟩, rfl⟩ := hz
  rw [Metric.mem_ball, Prod.dist_eq]
  simp only [dist_self, Real.dist_eq]
  rw [max_lt_iff, abs_lt]
  exact ⟨hε, by linarith, by linarith⟩

/-- The complement of a Bernstein set in the plane meets every vertical line. -/
theorem _root_.IsBernsteinSet.exists_fst_eq_notMem_plane {B : Set (ℝ × ℝ)}
    (hB : IsBernsteinSet B) (x : ℝ) : ∃ y : ℝ × ℝ, y.1 = x ∧ y ∉ B := by
  obtain ⟨hc, hu⟩ := isClosed_and_not_countable_image_Icc x zero_lt_one
  obtain ⟨y, ⟨t, -, rfl⟩, hyB⟩ := (hB _ hc hu).2
  exact ⟨(x, t), rfl, hyB⟩

/-- Every type of cardinality `𝔠` is the target of a map `ℝ → V` all of whose fibres are
uncountable. -/
theorem exists_forall_not_countable_preimage_singleton {V : Type*} (hV : #V = 𝔠) :
    ∃ φ : ℝ → V, ∀ v, ¬ (φ ⁻¹' {v}).Countable := by
  obtain ⟨e⟩ : Nonempty (ℝ ≃ V × ℝ) := by
    rw [← Cardinal.lift_mk_eq', mk_prod, hV, mk_real]
    simp
  refine ⟨fun x ↦ (e x).1, fun v h ↦ ?_⟩
  have hinj : Function.Injective (fun t : ℝ ↦ e.symm (v, t)) := fun _ _ h ↦ by
    simpa using congrArg (fun z ↦ (e z).2) h
  refine not_countable_of_mk mk_univ_real ((h.preimage hinj).mono fun t _ ↦ ?_)
  simp

/-- The complement of a countable set in the plane is preconnected. -/
theorem _root_.Set.Countable.isPreconnected_compl_plane {s : Set (ℝ × ℝ)} (hs : s.Countable) :
    IsPreconnected sᶜ :=
  (hs.isConnected_compl_of_one_lt_rank
    (by rw [rank_prod', Module.rank_self]; norm_num)).isPreconnected

/-- If `p` is a section of `f` (`f (p y) = y`) avoiding `B`, then the preimage under `f` of an
uncountable set has uncountably many points outside `B`. -/
theorem _root_.Set.not_countable_preimage_diff_of_section {X Y : Type*} (f : X → Y) (p : Y → X)
    {B : Set X} (hp : ∀ y, f (p y) = y ∧ p y ∉ B) {s : Set Y} (hs : ¬ s.Countable) :
    ¬ (f ⁻¹' s \ B).Countable := fun h ↦ hs <| (h.image f).mono fun y hy ↦
  show y ∈ f '' (f ⁻¹' s \ B) from ⟨p y, ⟨by simpa [(hp y).1] using hy, (hp y).2⟩, (hp y).1⟩

omit [MetricSpace M] in
/-- If `M` has cardinality `𝔠` (through `ℕ × M`) and an injection `p : ℝ → M` avoids `B`, then
some labelling `c` of `M` has uncountably many points outside `B` with every label `(k, b)`. -/
theorem exists_forall_not_countable_lab {B : Set M} (hM : #(ℕ × M) = 𝔠) {p : ℝ → M}
    (hp : Function.Injective p) (hpB : ∀ x, p x ∉ B) :
    ∃ c : M → ℕ × M, ∀ k b, ¬ (Lab B c k b).Countable := by
  classical
  obtain ⟨φ, hφ⟩ := exists_forall_not_countable_preimage_singleton hM
  refine ⟨Function.extend p φ fun x ↦ (0, x), fun k b h ↦ hφ (k, b) ?_⟩
  refine ((h.preimage hp).mono fun x hx ↦ ?_)
  exact ⟨hpB x, by simpa [hp.extend_apply] using hx⟩

/-- **Kulesza's example E3** (Trans. AMS 318 (1990), §V; the variant with a labelling function, see
the module docstring): for a Bernstein set `B` in the plane and a labelling of its complement with
uncountable fibres, no clopen set of `E3` separates two
explicit disjoint closed sets. -/
theorem exists_not_clopenSeparated_plane :
    ∃ (B : Set (ℝ × ℝ)) (c : ℝ × ℝ → ℕ × (ℝ × ℝ)), ¬ ClopenSeparated (E3 B c) := by
  obtain ⟨B, hB⟩ := exists_isBernsteinSet (X := ℝ × ℝ)
  choose p hp using hB.exists_fst_eq_notMem_plane
  have hu := fun s ↦ not_countable_preimage_diff_of_section Prod.fst p hp (s := s)
  obtain ⟨c, hlab⟩ := exists_forall_not_countable_lab (B := B) (by simp [mk_real])
    (Function.LeftInverse.injective fun x ↦ (hp x).1) fun x ↦ (hp x).2
  refine ⟨B, c, not_clopenSeparated (fun W hW hBW ↦ hB.countable_compl_of_subset hW hBW)
    (fun W _ hW ↦ by simpa using hW.isPreconnected_compl_plane)
    (fun W hW hne ↦ hB.compl.inter_nonempty_of_isOpen_plane hW hne)
    (by simpa [← compl_eq_univ_sdiff] using hu univ (not_countable_of_mk mk_univ_real))
    (fun k b _ ↦ hlab k b)
    (hp 0).2 (S := fun j ↦ cond j {y | y.1 ≤ 0} {y | 1 ≤ y.1}) (fun j ↦ ?_) ?_ (fun j ↦ ?_)⟩
  · cases j
    exacts [isClosed_le continuous_const continuous_fst,
      isClosed_le continuous_fst continuous_const]
  · refine Set.disjoint_left.2 fun y h1 h2 ↦ ?_
    simp only [cond_true, cond_false, mem_ofPred_eq] at h1 h2
    linarith
  · cases j
    exacts [hu _ (not_countable_of_mk (mk_Ici_real 1)), hu _ (not_countable_of_mk (mk_Iic_real 0))]

end Plane

end KuleszaSpace
