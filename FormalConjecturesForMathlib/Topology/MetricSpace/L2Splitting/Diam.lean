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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Compact

/-!
# The squared diameter of the fibres of `ℓ²`-splittings of a compact space

For an `ℓ²`-splitting `r` of a compact metric space we consider the squared diameter
`r.diamSq` of its first fibre. It is additive on disjoint splittings, vanishes exactly at `⊥`,
is strictly monotone, and is continuous along uniformly converging projections. Together with
the sequential compactness of the splittings this gives splittings minimising the squared
diameter among those of squared diameter at least `η` below a given splitting. This is the
first step of our proof that the Boolean algebra of splittings of a compact space is atomic
(which replaces the appeal to a theorem of Papert Strauss in A. Lytchak, *A question of Ulam
and a theorem of de Rham*, arXiv:2610.00200, 2026, right after Lemma 6.3).

## Main definitions

* `Metric.L2Splitting.diamSq`: the squared diameter of the first fibre.

## Main statements

* `Metric.L2Splitting.diamSq_sup_of_disjoint`: additivity on disjoint splittings.
* `Metric.L2Splitting.diamSq_pos`, `Metric.L2Splitting.diamSq_lt_diamSq`: strict positivity and
  strict monotonicity.
* `Metric.L2Splitting.tendsto_diamSq`: continuity along uniformly converging projections.
* `Metric.L2Splitting.dist_fst_fst_sq`: the squared distance between the projections of a point
  to two fibres is the sum over the two differences.
* `Metric.L2Splitting.exists_diamSq_min`: minimisers of the squared diameter.
-/

@[expose] public section

open Filter Topology Set

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] {o : X}

/-! ### Disjointness and differences -/

section Bounded

variable [BoundedSpace X]

lemma inf_compl_fst (u v : L2Splitting X o) (x : X) : (u ⊓ vᶜ).fst x = u.fst (v.snd x) := rfl

/-- If `s` and `t` are disjoint, the first projection of `t` factors through the second
projection of `s`. -/
lemma fst_snd_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) (z : X) :
    t.fst (s.snd z) = t.fst z := by
  rw [fst_comp_snd_comm t s]
  exact s.swap.fst_eq_self_iff.mpr (disjoint_iff.mp h z)

/-- The squared distance between the projections of `x` to the first fibres of `u` and `v` is
the sum of the squared lengths of the projections of `x` to the fibres of `u \ v` and `v \ u`. -/
lemma dist_fst_fst_sq (u v : L2Splitting X o) (x : X) :
    dist (u.fst x) (v.fst x) ^ 2 =
      dist ((u ⊓ vᶜ).fst x) o ^ 2 + dist ((v ⊓ uᶜ).fst x) o ^ 2 := by
  have c1 : v.fst (u.fst x) = u.fst (v.fst x) := fst_comp_fst_comm' v u x
  have c2 : v.fst (u.snd x) = u.snd (v.fst x) := fst_comp_snd_comm v u x
  have e2 : v.fst (u.fst (v.fst x)) = u.fst (v.fst x) := by
    rw [fst_comp_fst_comm' v u, v.fst_fst]
  have e3 : v.snd (u.fst x) = u.fst (v.snd x) := (fst_comp_snd_comm u v x).symm
  have e4 : v.snd (u.fst (v.fst x)) = o := by
    rw [← fst_comp_snd_comm u v, v.snd_fst, u.fst_base]
  have h1 := u.dist_sq (u.fst x) (v.fst x)
  rw [u.fst_fst, u.snd_fst, ← c2] at h1
  have h2 := v.dist_sq (u.fst x) (u.fst (v.fst x))
  rw [e2, e4, e3, c1, dist_self] at h2
  rw [inf_compl_fst, inf_compl_fst, h1, h2, dist_comm o (v.fst (u.snd x))]
  ring

end Bounded

/-! ### Limits and the order -/

lemma le_of_tendsto {r : ℕ → L2Splitting X o} {s w : L2Splitting X o} (hr : ∀ n, r n ≤ w)
    (h : ∀ x, Tendsto (fun n ↦ (r n).fst x) atTop (𝓝 (s.fst x))) : s ≤ w := by
  rw [le_def]
  intro x
  have h1 : Tendsto (fun n ↦ w.fst ((r n).fst x)) atTop (𝓝 (w.fst (s.fst x))) :=
    (w.continuous_fst.tendsto _).comp (h x)
  exact tendsto_nhds_unique h1 ((h x).congr fun n ↦ (le_def.mp (hr n) x).symm)

lemma le_of_tendsto' {r : ℕ → L2Splitting X o} {s w : L2Splitting X o} (hr : ∀ n, w ≤ r n)
    (h : ∀ x, Tendsto (fun n ↦ (r n).fst x) atTop (𝓝 (s.fst x))) : w ≤ s := by
  rw [le_def]
  intro x
  exact tendsto_nhds_unique (h (w.fst x)) (tendsto_const_nhds.congr fun n ↦
    (le_def.mp (hr n) x).symm)

/-! ### The squared diameter of the first fibre -/

section Compact

variable [CompactSpace X]

/-- The squared diameter of the first fibre of a splitting. -/
noncomputable def diamSq (r : L2Splitting X o) : ℝ := diam (range r.fst) ^ 2

lemma isCompact_range_fst (r : L2Splitting X o) : IsCompact (range r.fst) :=
  isCompact_range r.continuous_fst

lemma dist_fst_le_diam (r : L2Splitting X o) (x y : X) :
    dist (r.fst x) (r.fst y) ≤ diam (range r.fst) :=
  dist_le_diam_of_mem r.isCompact_range_fst.isBounded ⟨x, rfl⟩ ⟨y, rfl⟩

omit [CompactSpace X] in
lemma diamSq_nonneg (r : L2Splitting X o) : 0 ≤ r.diamSq := sq_nonneg _

lemma dist_fst_sq_le_diamSq (r : L2Splitting X o) (x y : X) :
    dist (r.fst x) (r.fst y) ^ 2 ≤ r.diamSq :=
  pow_le_pow_left₀ dist_nonneg (r.dist_fst_le_diam x y) 2

lemma dist_fst_base_sq_le_diamSq (r : L2Splitting X o) (x : X) :
    dist (r.fst x) o ^ 2 ≤ r.diamSq := by
  simpa using r.dist_fst_sq_le_diamSq x o

/-- The diameter of a fibre of a compact space is attained. -/
lemma exists_dist_fst_eq_diam (r : L2Splitting X o) :
    ∃ x y, dist (r.fst x) (r.fst y) = diam (range r.fst) := by
  obtain ⟨⟨x, y⟩, -, h⟩ := (isCompact_univ : IsCompact (univ : Set (X × X))).exists_isMaxOn
    ⟨(o, o), trivial⟩ (f := fun p : X × X ↦ dist (r.fst p.1) (r.fst p.2))
    ((r.continuous_fst.comp _root_.continuous_fst).dist
      (r.continuous_fst.comp _root_.continuous_snd)).continuousOn
  refine ⟨x, y, le_antisymm (r.dist_fst_le_diam x y) ?_⟩
  apply diam_le_of_forall_dist_le dist_nonneg
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
  exact h (mem_univ (a, b))

lemma exists_dist_fst_sq_eq_diamSq (r : L2Splitting X o) :
    ∃ x y, dist (r.fst x) (r.fst y) ^ 2 = r.diamSq := by
  obtain ⟨x, y, h⟩ := r.exists_dist_fst_eq_diam
  exact ⟨x, y, by rw [h]; rfl⟩

lemma diamSq_le {r : L2Splitting X o} {c : ℝ} (h : ∀ x y, dist (r.fst x) (r.fst y) ^ 2 ≤ c) :
    r.diamSq ≤ c := by
  obtain ⟨x, y, hxy⟩ := r.exists_dist_fst_sq_eq_diamSq
  rw [← hxy]
  exact h x y

@[simp] lemma diamSq_bot : (⊥ : L2Splitting X o).diamSq = 0 :=
  le_antisymm (diamSq_le fun x y ↦ by simp) (diamSq_nonneg _)

omit [CompactSpace X] in
lemma exists_fst_ne_of_ne_bot {r : L2Splitting X o} (hr : r ≠ ⊥) : ∃ x, r.fst x ≠ o := by
  by_contra h
  push Not at h
  exact hr (ext h)

lemma diamSq_pos {r : L2Splitting X o} (hr : r ≠ ⊥) : 0 < r.diamSq := by
  obtain ⟨x, hx⟩ := exists_fst_ne_of_ne_bot hr
  exact (pow_pos (dist_pos.mpr hx) 2).trans_le (r.dist_fst_base_sq_le_diamSq x)

lemma diamSq_eq_zero_iff {r : L2Splitting X o} : r.diamSq = 0 ↔ r = ⊥ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ diamSq_bot⟩
  by_contra hr
  exact (diamSq_pos hr).ne' h

/-- **Additivity** of the squared diameter on disjoint splittings: the two first fibres are
independent coordinates of the first fibre of the join. -/
theorem diamSq_sup_of_disjoint {s t : L2Splitting X o} (h : Disjoint s t) :
    (s ⊔ t).diamSq = s.diamSq + t.diamSq := by
  apply le_antisymm
  · apply diamSq_le
    intro x y
    rw [dist_sq_sup_fst_of_disjoint h]
    exact add_le_add (s.dist_fst_sq_le_diamSq x y) (t.dist_fst_sq_le_diamSq x y)
  · obtain ⟨x, y, hs⟩ := s.exists_dist_fst_sq_eq_diamSq
    obtain ⟨x', y', ht⟩ := t.exists_dist_fst_sq_eq_diamSq
    have hz := (s ⊔ t).dist_fst_sq_le_diamSq (s.point x x') (s.point y y')
    rw [dist_sq_sup_fst_of_disjoint h, s.fst_point, s.fst_point,
      ← fst_snd_of_disjoint h (s.point x x'), ← fst_snd_of_disjoint h (s.point y y'),
      s.snd_point, s.snd_point, fst_snd_of_disjoint h, fst_snd_of_disjoint h, hs, ht] at hz
    exact hz

theorem diamSq_add_sdiff {r t : L2Splitting X o} (h : r ≤ t) :
    r.diamSq + (t \ r).diamSq = t.diamSq := by
  rw [← diamSq_sup_of_disjoint disjoint_sdiff_self_right, sup_sdiff_cancel_right h]

theorem diamSq_mono {r t : L2Splitting X o} (h : r ≤ t) : r.diamSq ≤ t.diamSq := by
  rw [← diamSq_add_sdiff h]
  linarith [diamSq_nonneg (t \ r)]

theorem diamSq_lt_diamSq {r t : L2Splitting X o} (h : r < t) : r.diamSq < t.diamSq := by
  rw [← diamSq_add_sdiff h.le]
  have : t \ r ≠ ⊥ := fun h' ↦ h.not_ge (sdiff_eq_bot_iff.mp h')
  linarith [diamSq_pos this]

/-! ### Continuity -/

lemma diam_range_le_of_dist_le {f g : X → X} (hg : Continuous g) {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ x, dist (f x) (g x) ≤ ε) : diam (range f) ≤ diam (range g) + 2 * ε := by
  apply diam_le_of_forall_dist_le (by have := diam_nonneg (s := range g); positivity)
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
  have hb := dist_le_diam_of_mem (isCompact_range hg).isBounded (mem_range_self x)
    (mem_range_self y)
  have hy := h y
  rw [dist_comm] at hy
  linarith [dist_triangle4 (f x) (g x) (g y) (f y), h x]

/-- The diameter of the first fibre is continuous along uniformly converging projections. -/
lemma tendsto_diam_range {r : ℕ → L2Splitting X o} {s : L2Splitting X o}
    (h : TendstoUniformly (fun n ↦ (r n).fst) s.fst atTop) :
    Tendsto (fun n ↦ diam (range (r n).fst)) atTop (𝓝 (diam (range s.fst))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε / 3) (by positivity)] with n hn
  have h1 := diam_range_le_of_dist_le s.continuous_fst (by positivity : (0 : ℝ) ≤ ε / 3)
    fun x ↦ by rw [dist_comm]; exact (hn x).le
  have h2 := diam_range_le_of_dist_le (r n).continuous_fst (by positivity : (0 : ℝ) ≤ ε / 3)
    fun x ↦ (hn x).le
  rw [Real.dist_eq, abs_sub_lt_iff]
  constructor <;> linarith

lemma tendsto_diamSq {r : ℕ → L2Splitting X o} {s : L2Splitting X o}
    (h : TendstoUniformly (fun n ↦ (r n).fst) s.fst atTop) :
    Tendsto (fun n ↦ (r n).diamSq) atTop (𝓝 s.diamSq) :=
  (tendsto_diam_range h).pow 2

/-! ### Minimisers -/

/-- Below `w`, the squared diameter attains its minimum on the splittings of squared diameter at
least `η` (first step of the proof of atomicity). -/
theorem exists_diamSq_min {w : L2Splitting X o} {η : ℝ} (hw : η ≤ w.diamSq) :
    ∃ u ≤ w, η ≤ u.diamSq ∧ ∀ r ≤ w, η ≤ r.diamSq → u.diamSq ≤ r.diamSq := by
  set S := diamSq '' {r : L2Splitting X o | r ≤ w ∧ η ≤ r.diamSq} with hS
  have hne : S.Nonempty := ⟨_, w, ⟨le_rfl, hw⟩, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨r, -, rfl⟩; exact diamSq_nonneg r⟩
  obtain ⟨a, -, ha, haS⟩ := exists_seq_tendsto_sInf hne hbdd
  choose r hr hra using haS
  obtain ⟨u, φ, hφ, hu, -⟩ := exists_tendstoUniformly_subseq r
  have hD : Tendsto (fun n ↦ (r (φ n)).diamSq) atTop (𝓝 u.diamSq) := tendsto_diamSq hu
  have hD' : Tendsto (fun n ↦ (r (φ n)).diamSq) atTop (𝓝 (sInf S)) := by
    simp_rw [hra]
    exact ha.comp hφ.tendsto_atTop
  have heq := tendsto_nhds_unique hD hD'
  refine ⟨u, le_of_tendsto (fun n ↦ (hr (φ n)).1) (fun x ↦ hu.tendsto_at x), ?_, ?_⟩
  · exact ge_of_tendsto hD (Eventually.of_forall fun n ↦ (hr (φ n)).2)
  · intro r' hr' hη
    rw [heq]
    exact csInf_le hbdd ⟨r', ⟨hr', hη⟩, rfl⟩

/-- Every splitting strictly below a minimiser from `exists_diamSq_min` has squared diameter less
than `η`. -/
theorem diamSq_lt_of_min {w u : L2Splitting X o} {η : ℝ} (hu : u ≤ w)
    (hmin : ∀ r ≤ w, η ≤ r.diamSq → u.diamSq ≤ r.diamSq) {v : L2Splitting X o} (hv : v < u) :
    v.diamSq < η := by
  by_contra hη
  push Not at hη
  exact (diamSq_lt_diamSq hv).not_ge (hmin v (hv.le.trans hu) hη)

end Compact

end Metric.L2Splitting
