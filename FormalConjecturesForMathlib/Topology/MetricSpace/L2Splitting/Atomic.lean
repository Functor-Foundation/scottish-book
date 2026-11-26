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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Diam
public import Mathlib.Order.Atoms

/-!
# The Boolean algebra of `ℓ²`-splittings of a compact space is atomic

A. Lytchak (*A question of Ulam and a theorem of de Rham*, arXiv:2610.00200, 2026, Lemma 6.3)
shows that the Boolean algebra of `ℓ²`-splittings of a compact metric space at a base point is a
compact Hausdorff topological Boolean algebra and concludes, right after that lemma, that it is
atomic by a theorem of Papert Strauss. We give a direct argument instead.

Fix a point `p` and write `μ r = d(r p, o)²` for the squared length of the projection of `p`
to the first fibre of `r`; `μ` is additive on disjoint splittings. Suppose that no splitting
below `s ≠ ⊥` is an atom.

1. *Intermediate values.* Below every `r ≤ s`, `μ` takes every value in `[0, μ r]` up to any
   `η > 0`: a splitting `u ≤ r` minimising the squared diameter among those of squared diameter
   at least `η / 2` is not an atom, so it has squared diameter less than `η`, and we recurse on
   `r \ u`, whose squared diameter is smaller by at least `η / 2`.
2. *Simultaneous halving.* For every finite list `l` and `r ≤ s` there is `h ≤ r` with
   `μ h ≈ μ r / 2` and `μ (h ⊓ a) ≈ μ (r ⊓ a) / 2` for all `a ∈ l` (induction on `l`, halving
   `r ⊓ a` and `r \ a` separately).
3. *Separated points.* If `μ s = M > 0`, step 2 for the list of splittings already chosen gives
   a new `h ≤ s` with `d(h p, a p)² = μ (h \ a) + μ (a \ h) ≥ M / 4` for all earlier `a`. The
   points `h p` form an infinite `√M / 2`-separated sequence in the compact space `X`, a
   contradiction.

## Main statements

* `Metric.L2Splitting.sqNormAt_add_sdiff`, `Metric.L2Splitting.sqNormAt_sup_inf`: additivity of
  `sqNormAt p` along `u ≤ r` and over a disjoint join met with a third splitting.
* `Metric.L2Splitting.exists_le_diamSq_lt_two_mul`: below an atomless splitting, a splitting of
  squared diameter at least `θ > 0` lies above one with squared diameter in `[θ, 2 θ)`.
* `Metric.L2Splitting.exists_sqNormAt_approx`: intermediate values below an atomless splitting.
* `abs_add_sub_add_div_two_le`: errors of two halvings add up.
* `exists_seq_forall_lt_of_forall_list`: dependent choice along finite lists.
* `exists_lt_dist_lt_of_compactSpace`: every sequence in a compact metric space has two close
  terms.
* `Metric.L2Splitting.exists_half`: simultaneous halving.
* `Metric.L2Splitting.instIsAtomic`: the splittings of a compact space form an atomic Boolean
  algebra.
* `Metric.L2Splitting.finite_setOf_isAtom_le_diamSq`: for `ε > 0` only finitely many atoms have
  squared diameter at least `ε`.
-/

@[expose] public section

open Filter Topology Set

/-- Halving is additive up to the sum of the errors: if `x₁` and `x₂` are within `η / 2` of
`y₁ / 2` and `y₂ / 2`, then `x₁ + x₂` is within `η` of `(y₁ + y₂) / 2`. -/
lemma abs_add_sub_add_div_two_le {x₁ x₂ y₁ y₂ η : ℝ} (h₁ : |x₁ - y₁ / 2| ≤ η / 2)
    (h₂ : |x₂ - y₂ / 2| ≤ η / 2) : |x₁ + x₂ - (y₁ + y₂) / 2| ≤ η := by
  rw [abs_le] at *
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

/-- **Dependent choice along finite lists**: if every finite list of elements satisfying `P`
can be extended by an element `a` satisfying `P` and related by `R a b` to every member `b` of
the list, then there is a sequence of elements satisfying `P` with `R (x n) (x m)` for `m < n`. -/
theorem exists_seq_forall_lt_of_forall_list {α : Type*} {P : α → Prop} {R : α → α → Prop}
    (h : ∀ l : List α, (∀ b ∈ l, P b) → ∃ a, P a ∧ ∀ b ∈ l, R a b) :
    ∃ x : ℕ → α, (∀ n, P (x n)) ∧ ∀ m n, m < n → R (x n) (x m) := by
  choose g hgP hgR using h
  let L : ℕ → {l : List α // ∀ b ∈ l, P b} := fun n ↦ Nat.rec ⟨[], by simp⟩
    (fun _ l ↦ ⟨g l.1 l.2 :: l.1, by simpa using ⟨hgP _ _, l.2⟩⟩) n
  have hmem : ∀ m n, m < n → g (L m).1 (L m).2 ∈ (L n).1 := by
    intro m n hmn
    induction n with
    | zero => omega
    | succ n ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hmn with h | rfl
      · exact List.mem_cons_of_mem _ (ih h)
      · exact List.mem_cons_self
  exact ⟨fun n ↦ g (L n).1 (L n).2, fun n ↦ hgP _ _, fun m n h ↦ hgR _ _ _ (hmem m n h)⟩

/-- In a compact metric space every sequence has two terms `x m`, `x n` with `m < n` at distance
less than any given `ε > 0`: a convergent subsequence is Cauchy. -/
theorem exists_lt_dist_lt_of_compactSpace {Y : Type*} [PseudoMetricSpace Y] [CompactSpace Y]
    (x : ℕ → Y) {ε : ℝ} (hε : 0 < ε) : ∃ m n, m < n ∧ dist (x n) (x m) < ε := by
  obtain ⟨y, -, φ, hφ, hy⟩ := isCompact_univ.tendsto_subseq (x := x) fun _ ↦ mem_univ _
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp hy.cauchySeq ε hε
  exact ⟨φ N, φ (N + 1), hφ N.lt_succ_self, hN (N + 1) N.le_succ⟩

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] {o : X}

/-- The squared length `d(r p, o)²` of the projection of `p` to the first fibre of `r`. -/
noncomputable def sqNormAt (p : X) (r : L2Splitting X o) : ℝ := dist (r.fst p) o ^ 2

lemma sqNormAt_nonneg (p : X) (r : L2Splitting X o) : 0 ≤ sqNormAt p r := sq_nonneg _

@[simp] lemma sqNormAt_bot (p : X) : sqNormAt p (⊥ : L2Splitting X o) = 0 := by
  simp [sqNormAt]

section Compact

variable [CompactSpace X]

lemma sqNormAt_le_diamSq (p : X) (r : L2Splitting X o) : sqNormAt p r ≤ r.diamSq :=
  r.dist_fst_base_sq_le_diamSq p

lemma sqNormAt_sup (p : X) {a b : L2Splitting X o} (h : Disjoint a b) :
    sqNormAt p (a ⊔ b) = sqNormAt p a + sqNormAt p b :=
  dist_sup_fst_base_sq_of_disjoint h p

lemma sqNormAt_split (p : X) (r a : L2Splitting X o) :
    sqNormAt p r = sqNormAt p (r ⊓ a) + sqNormAt p (r \ a) := by
  rw [← sqNormAt_sup p disjoint_inf_sdiff, sup_inf_sdiff]

lemma exists_lt_ne_bot_of_not_isAtom {u : L2Splitting X o} (hu : u ≠ ⊥) (h : ¬ IsAtom u) :
    ∃ v < u, v ≠ ⊥ := by
  by_contra hc
  push Not at hc
  exact h ⟨hu, hc⟩

/-- `sqNormAt p` is additive along `u ≤ r`: it splits as the values on `u` and on `r \ u`. -/
lemma sqNormAt_add_sdiff (p : X) {u r : L2Splitting X o} (h : u ≤ r) :
    sqNormAt p u + sqNormAt p (r \ u) = sqNormAt p r := by
  rw [← sqNormAt_sup p disjoint_sdiff_self_right, sup_sdiff_cancel_right h]

/-- `sqNormAt p` of the meet of a disjoint join with `x` splits over the two joinands. -/
lemma sqNormAt_sup_inf (p : X) {a b : L2Splitting X o} (h : Disjoint a b) (x : L2Splitting X o) :
    sqNormAt p ((a ⊔ b) ⊓ x) = sqNormAt p (a ⊓ x) + sqNormAt p (b ⊓ x) := by
  rw [inf_sup_right, sqNormAt_sup p (h.mono inf_le_left inf_le_left)]

/-- Below a splitting `s` without atoms below it, every `r ≤ s` of squared diameter at least
`θ > 0` lies above a splitting `u` with `θ ≤ u.diamSq < 2 * θ`: take `u` minimising the squared
diameter among those of squared diameter at least `θ` and split it by a smaller `v ≠ ⊥`. -/
theorem exists_le_diamSq_lt_two_mul {s : L2Splitting X o} (hs : ∀ a ≤ s, ¬ IsAtom a) {θ : ℝ}
    (hθ : 0 < θ) {r : L2Splitting X o} (hr : r ≤ s) (hθr : θ ≤ r.diamSq) :
    ∃ u ≤ r, θ ≤ u.diamSq ∧ u.diamSq < 2 * θ := by
  obtain ⟨u, hur, huθ, hmin⟩ := exists_diamSq_min hθr
  have hu0 : u ≠ ⊥ := fun h ↦ by rw [h, diamSq_bot] at huθ; linarith
  obtain ⟨v, hvu, hv0⟩ := exists_lt_ne_bot_of_not_isAtom hu0 (hs u (hur.trans hr))
  have h1 := diamSq_lt_of_min hur hmin hvu
  have h2 := diamSq_lt_of_min hur hmin (sdiff_lt hvu.le hv0)
  exact ⟨u, hur, huθ, by rw [← diamSq_add_sdiff hvu.le]; linarith⟩

/-- **Intermediate values**: below a splitting `s` without atoms below it, `sqNormAt p` takes
every value in `[0, sqNormAt p r]` on splittings below `r ≤ s`, up to any `η > 0`. -/
theorem exists_sqNormAt_approx {s : L2Splitting X o} (hs : ∀ a ≤ s, ¬ IsAtom a) (p : X)
    {η : ℝ} (hη : 0 < η) {r : L2Splitting X o} (hr : r ≤ s) {c : ℝ} (hc0 : 0 ≤ c)
    (hc : c ≤ sqNormAt p r) : ∃ r' ≤ r, |sqNormAt p r' - c| ≤ η := by
  have hθ : 0 < η / 2 := by positivity
  have key : ∀ n : ℕ, ∀ r ≤ s, r.diamSq < n * (η / 2) → ∀ c, 0 ≤ c → c ≤ sqNormAt p r →
      ∃ r' ≤ r, |sqNormAt p r' - c| ≤ η := by
    intro n
    induction n with
    | zero => exact fun r _ h ↦ absurd h (by simpa using r.diamSq_nonneg)
    | succ n ih =>
      intro r hr hD c hc0 hc
      by_cases hsmall : r.diamSq < η / 2
      · exact ⟨⊥, bot_le, by simp [abs_of_nonneg hc0]; linarith [sqNormAt_le_diamSq p r]⟩
      obtain ⟨u, hur, huθ, hDu⟩ := exists_le_diamSq_lt_two_mul hs hθ hr (not_lt.1 hsmall)
      have := diamSq_add_sdiff hur
      have := sqNormAt_add_sdiff p hur
      by_cases hcw : c ≤ sqNormAt p (r \ u)
      · obtain ⟨r', hr', h⟩ := ih (r \ u) (sdiff_le.trans hr) (by push_cast at hD; linarith) c
          hc0 hcw
        exact ⟨r', hr'.trans sdiff_le, h⟩
      refine ⟨r, le_rfl, (abs_of_nonneg (by linarith)).trans_le ?_⟩
      linarith [sqNormAt_le_diamSq p u]
  obtain ⟨n, hn⟩ := exists_nat_gt (r.diamSq / (η / 2))
  exact key n r hr (by rwa [div_lt_iff₀ hθ] at hn) c hc0 hc

/-- **Simultaneous halving** below a splitting without atoms below it. -/
theorem exists_half {s : L2Splitting X o} (hs : ∀ a ≤ s, ¬ IsAtom a) (p : X)
    (l : List (L2Splitting X o)) :
    ∀ {η : ℝ}, 0 < η → ∀ {r : L2Splitting X o}, r ≤ s → ∃ h ≤ r,
      |sqNormAt p h - sqNormAt p r / 2| ≤ η ∧
        ∀ a ∈ l, |sqNormAt p (h ⊓ a) - sqNormAt p (r ⊓ a) / 2| ≤ η := by
  induction l with
  | nil =>
    intro η hη r hr
    exact (exists_sqNormAt_approx hs p hη hr (div_nonneg (sqNormAt_nonneg p r) zero_le_two)
      (half_le_self (sqNormAt_nonneg p r))).imp fun _ ⟨hh, hap⟩ ↦ ⟨hh, hap, by simp⟩
  | cons a l ih =>
    intro η hη r hr
    obtain ⟨h₁, hh₁, e₁, f₁⟩ := ih (half_pos hη) (r := r ⊓ a) (inf_le_left.trans hr)
    obtain ⟨h₂, hh₂, e₂, f₂⟩ := ih (half_pos hη) (r := r \ a) (sdiff_le.trans hr)
    have hd : Disjoint h₁ h₂ := (disjoint_inf_sdiff (x := r) (y := a)).mono hh₁ hh₂
    refine ⟨h₁ ⊔ h₂, sup_le (hh₁.trans inf_le_left) (hh₂.trans sdiff_le), ?_, fun b hb ↦ ?_⟩
    · rw [sqNormAt_sup p hd, sqNormAt_split p r a]
      exact abs_add_sub_add_div_two_le e₁ e₂
    rw [sqNormAt_sup_inf p hd]
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [inf_eq_left.mpr (hh₁.trans inf_le_right),
        (disjoint_sdiff_self_left.mono_left hh₂).eq_bot, sqNormAt_bot, add_zero]
      exact e₁.trans (half_le_self hη.le)
    rw [← sup_inf_sdiff r a, sqNormAt_sup_inf p disjoint_inf_sdiff]
    exact abs_add_sub_add_div_two_le (f₁ b hb) (f₂ b hb)

/-- Below a splitting without atoms below it and with `sqNormAt p s = M > 0`, every finite
list of splittings below `s` admits a splitting below `s` whose projection of `p` is at squared
distance at least `M / 4` from the projections of `p` for all members of the list. -/
theorem exists_far {s : L2Splitting X o} (hs : ∀ a ≤ s, ¬ IsAtom a) (p : X)
    (hM : 0 < sqNormAt p s) (l : List (L2Splitting X o)) :
    ∃ h ≤ s, ∀ a ∈ l, a ≤ s → sqNormAt p s / 4 ≤ dist (h.fst p) (a.fst p) ^ 2 := by
  obtain ⟨h, hh, e, f⟩ := exists_half hs p l (η := sqNormAt p s / 12) (by positivity) le_rfl
  refine ⟨h, hh, fun a ha has ↦ ?_⟩
  have g := f a ha
  rw [inf_eq_right.mpr has] at g
  have k1 := sqNormAt_split p h a
  have k2 := sqNormAt_split p a h
  rw [inf_comm a h] at k2
  rw [dist_fst_fst_sq]
  change _ ≤ sqNormAt p (h ⊓ aᶜ) + sqNormAt p (a ⊓ hᶜ)
  rw [← _root_.sdiff_eq, ← _root_.sdiff_eq]
  rw [abs_le] at e g
  linarith [e.1, e.2, g.1, g.2]

/-- **Atomicity**: the Boolean algebra of `ℓ²`-splittings of a compact metric space at a base
point is atomic (Lytchak, after Lemma 6.3; our proof avoids the theorem of Papert Strauss). -/
instance instIsAtomic : IsAtomic (L2Splitting X o) := by
  refine ⟨fun s ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  obtain ⟨hs0, hs⟩ := hcon
  have hs' : ∀ a ≤ s, ¬ IsAtom a := fun a ha hat ↦ hs a hat ha
  obtain ⟨p, hp⟩ := exists_fst_ne_of_ne_bot hs0
  have hM : 0 < sqNormAt p s := pow_pos (dist_pos.mpr hp) 2
  obtain ⟨x, -, hx⟩ := exists_seq_forall_lt_of_forall_list (P := (· ≤ s))
    (R := fun a b ↦ sqNormAt p s / 4 ≤ dist (a.fst p) (b.fst p) ^ 2) fun l hl ↦
      (exists_far hs' p hM l).imp fun h ⟨hh, hd⟩ ↦ ⟨hh, fun a ha ↦ hd a ha (hl a ha)⟩
  obtain ⟨m, n, hmn, hd⟩ := exists_lt_dist_lt_of_compactSpace (fun n ↦ (x n).fst p)
    (Real.sqrt_pos.mpr (by positivity : 0 < sqNormAt p s / 4))
  rw [Real.lt_sqrt dist_nonneg] at hd
  linarith [hx m n hmn]

/-! ### Atoms of large diameter -/

/-- The squared diameter is additive over finite families of pairwise disjoint splittings. -/
theorem diamSq_finset_sup {F : Finset (L2Splitting X o)}
    (hF : (F : Set (L2Splitting X o)).PairwiseDisjoint id) :
    (F.sup id).diamSq = ∑ a ∈ F, a.diamSq := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert a F haF ih =>
    have hF' : (F : Set (L2Splitting X o)).PairwiseDisjoint id :=
      hF.subset (Finset.coe_subset.mpr (Finset.subset_insert a F))
    have hd : Disjoint a (F.sup id) := by
      rw [Finset.disjoint_sup_right]
      intro b hb
      exact hF (by simp) (by simp [hb]) (by rintro rfl; exact haF hb)
    rw [Finset.sup_insert, Finset.sum_insert haF, id_eq, diamSq_sup_of_disjoint hd, ih hF']

/-- For `ε > 0` there are only finitely many atoms of squared diameter at least `ε`: distinct
atoms are disjoint and the squared diameter is additive. -/
theorem finite_setOf_isAtom_le_diamSq {ε : ℝ} (hε : 0 < ε) :
    {a : L2Splitting X o | IsAtom a ∧ ε ≤ a.diamSq}.Finite := by
  by_contra hinf
  obtain ⟨n, hn⟩ := exists_nat_gt ((⊤ : L2Splitting X o).diamSq / ε)
  obtain ⟨F, hFS, hFc⟩ := Set.Infinite.exists_subset_card_eq hinf n
  have hd : (F : Set (L2Splitting X o)).PairwiseDisjoint id := fun a ha b hb hab ↦
    (hFS ha).1.disjoint_of_ne (hFS hb).1 hab
  have h1 := diamSq_finset_sup hd
  have h2 : (n : ℝ) * ε ≤ ∑ a ∈ F, a.diamSq := by
    rw [← hFc]
    have := Finset.card_nsmul_le_sum F diamSq ε (fun a ha ↦ (hFS ha).2)
    simpa [nsmul_eq_mul] using this
  have h3 := diamSq_mono (le_top : F.sup id ≤ ⊤)
  rw [div_lt_iff₀ hε] at hn
  linarith

end Compact

end Metric.L2Splitting
