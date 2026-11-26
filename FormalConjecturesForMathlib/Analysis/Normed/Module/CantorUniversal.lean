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

public import Mathlib.Analysis.Normed.Module.Bases
public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Module.WeakDual
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.MetricSpace.HausdorffAlexandroff
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Data.Nat.Bitwise

/-!
# `C` of the Cantor space: a Schauder basis and universality

* `CantorUniversal.cantorBasis`: a monotone Schauder basis of `C(ℕ → Bool, ℝ)` made of indicators
  of cylinders (a Cantor-space analogue of the Faber–Schauder system). For `n = 0` the basis vector
  is `1` and the coordinate functional is evaluation at the constant sequence `false`. Node
  `n = 2ᵏ + q` (`q < 2ᵏ`) splits the cylinder of the first `k` bits of `q`; the basis vector is the
  indicator of the half where coordinate `k` is `true`, and the coordinate functional is
  `f ↦ f(tₙ) - f(sₙ)`, with `tₙ` the leftmost point of that half and `sₙ` the leftmost point of the
  split cylinder. The partial sums are `f ∘ πₙ` for maps `πₙ` onto finitely many leftmost points
  (`CantorUniversal.partial_sum`, from `CantorUniversal.piN_one` and the one-step identity
  `CantorUniversal.apply_piN_add_cvec_mul_bvec`, which uses `CantorUniversal.wpt_succ_of_lt`).
  Biorthogonality `CantorUniversal.ortho` comes from `CantorUniversal.cvec_zero_apply_bvec` (node
  `0`) and, for nodes `i, j ≥ 1`, from `CantorUniversal.bvec_apply_tpt_eq_bvec_apply_spt` (when
  `lev j < lev i`), `CantorUniversal.bvec_apply_spt_of_lev_le` and
  `CantorUniversal.bvec_apply_tpt_of_lev_le` (when `lev i ≤ lev j`).
* `CantorUniversal.exists_linearIsometry_cantor`: every separable real normed space embeds
  isometrically into `C(ℕ → Bool, ℝ)`. The weak-* closed unit ball of the dual is a continuous
  image of the Cantor space (`CantorUniversal.exists_continuous_range_eq_weakDual_closedBall`:
  Banach–Alaoglu, metrizability of the dual ball, Hausdorff–Alexandroff), and a norming family of
  functionals of norm at most `1` gives an isometry
  (`CantorUniversal.nonempty_linearIsometry_of_norming`; norming by Hahn–Banach).
* `CantorUniversal.separableSpace_of_schauderBasis`: a space with a Schauder basis is separable.

Used for Problem 49 of the Scottish Book.
-/

@[expose] public section

open Filter Topology Metric Finset

namespace CantorUniversal

/-- Index of the first `k` coordinates of a point of the Cantor space. -/
def idx (k : ℕ) (x : ℕ → Bool) : ℕ := ∑ j ∈ range k, if x j then 2 ^ j else 0

/-- Keep the first `L` coordinates, then `false`. -/
def cut (L : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun j ↦ if j < L then x j else false

/-- The point with first `L` coordinates the bits of `Q`, then `false`. -/
def wpt (L Q : ℕ) : ℕ → Bool := fun j ↦ if j < L then Q.testBit j else false

lemma idx_succ (k : ℕ) (x : ℕ → Bool) : idx (k + 1) x = idx k x + if x k then 2 ^ k else 0 :=
  sum_range_succ _ _

lemma idx_lt (k : ℕ) (x : ℕ → Bool) : idx k x < 2 ^ k := by
  induction k with
  | zero => simp [idx]
  | succ k ih => rw [idx_succ, pow_succ]; split_ifs <;> omega

lemma testBit_idx {k j : ℕ} (x : ℕ → Bool) (hj : j < k) : (idx k x).testBit j = x j := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [idx_succ]
    have hlt := idx_lt k x
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · split_ifs
      · rw [add_comm, Nat.testBit_two_pow_add_gt hj, ih hj]
      · rw [add_zero, ih hj]
    · split_ifs with h
      · rw [add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hlt, h]; rfl
      · rw [add_zero, Nat.testBit_eq_false_of_lt hlt]; simpa using h

lemma cut_eq_wpt (L : ℕ) (x : ℕ → Bool) : cut L x = wpt L (idx L x) := by
  funext j
  simp only [cut, wpt]
  split_ifs with h
  · rw [testBit_idx x h]
  · rfl

lemma idx_cut {k L : ℕ} (hk : k ≤ L) (x : ℕ → Bool) : idx k (cut L x) = idx k x :=
  sum_congr rfl fun j hj ↦ by simp [cut, show j < L by simp at hj; omega]

lemma cut_cut {a L : ℕ} (ha : a ≤ L) (x : ℕ → Bool) : cut a (cut L x) = cut a x := by
  funext j; simp only [cut]; split_ifs <;> first | rfl | omega

lemma mod_two_pow_succ' (Q j : ℕ) :
    Q % 2 ^ (j + 1) = Q % 2 ^ j + if Q.testBit j then 2 ^ j else 0 := by
  rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
  have h2 : Q / 2 ^ j % 2 < 2 := Nat.mod_lt _ (by norm_num)
  split_ifs with h
  · simp at h; rw [h]; ring
  · simp at h
    have h0 : Q / 2 ^ j % 2 = 0 := by omega
    rw [h0, mul_zero, add_zero]

lemma idx_wpt (L Q j : ℕ) : idx j (wpt L Q) = Q % 2 ^ (min j L) := by
  induction j with
  | zero => simp [idx, Nat.mod_one]
  | succ j ih =>
    rw [idx_succ, ih]
    by_cases hj : j < L
    · rw [show min (j + 1) L = min j L + 1 by omega, show min j L = j by omega, mod_two_pow_succ']
      simp [wpt, hj]
    · rw [show min (j + 1) L = min j L by omega]
      simp [wpt, hj]

/-- If `Q < 2 ^ L`, bit `L` of `Q` is `false`, so keeping one more bit of `Q` gives the same
point. -/
lemma wpt_succ_of_lt {L Q : ℕ} (hQ : Q < 2 ^ L) : wpt (L + 1) Q = wpt L Q := by
  funext j
  simp only [wpt]
  rcases lt_trichotomy j L with hj | rfl | hj
  · simp [hj, show j < L + 1 by omega]
  · simp [Nat.testBit_eq_false_of_lt hQ]
  · simp [show ¬ j < L by omega, show ¬ j < L + 1 by omega]

/-- A map that depends only on the first `L` coordinates is continuous. -/
lemma continuous_of_eq_cut {Y : Type*} [TopologicalSpace Y] (f : (ℕ → Bool) → Y) (L : ℕ)
    (h : ∀ x, f x = f (cut L x)) : Continuous f := by
  let r : (ℕ → Bool) → (Fin L → Bool) := fun x i ↦ x i
  let g : (Fin L → Bool) → Y := fun y ↦ f (fun j ↦ if hj : j < L then y ⟨j, hj⟩ else false)
  have hfg : f = g ∘ r := by
    funext x
    simp only [Function.comp, g, r]
    rw [h x]
    congr 1
  rw [hfg]
  exact continuous_of_discreteTopology.comp (continuous_pi fun i ↦ continuous_apply _)

/-- Uniform continuity on cylinders. -/
lemma exists_cylinder_dist_lt (f : C(ℕ → Bool, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K, ∀ x y : ℕ → Bool, (∀ j < K, x j = y j) → dist (f x) (f y) < ε := by
  have h : ∀ x : ℕ → Bool, ∃ n, ∀ y ∈ PiNat.cylinder x n, dist (f y) (f x) < ε / 2 := by
    intro x
    have hn : f ⁻¹' ball (f x) (ε / 2) ∈ 𝓝 x :=
      f.continuous.continuousAt (ball_mem_nhds _ (half_pos hε))
    obtain ⟨t, ⟨x', n, rfl⟩, hxt, hts⟩ :=
      (PiNat.isTopologicalBasis_cylinders (fun _ : ℕ ↦ Bool)).mem_nhds_iff.1 hn
    refine ⟨n, fun y hy ↦ ?_⟩
    have e : PiNat.cylinder x' n = PiNat.cylinder x n := (PiNat.mem_cylinder_iff_eq.1 hxt).symm
    exact hts (e ▸ hy)
  choose N hN using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x ↦ PiNat.cylinder x (N x))
    (fun x ↦ PiNat.isOpen_cylinder _ x _)
    (fun x _ ↦ Set.mem_iUnion.2 ⟨x, PiNat.self_mem_cylinder x _⟩)
  refine ⟨s.sup N, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz, hxz⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
  have hyz : y ∈ PiNat.cylinder z (N z) := by
    rw [PiNat.mem_cylinder_iff] at hxz ⊢
    intro i hi
    rw [← hxy i (lt_of_lt_of_le hi (le_sup hz)), hxz i hi]
  calc dist (f x) (f y) ≤ dist (f x) (f z) + dist (f y) (f z) := dist_triangle_right _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add (hN z x hxz) (hN z y hyz)
    _ = ε := add_halves ε

/- ### Indexing -/

/-- The level `⌊log₂ n⌋` of node `n`, so that `n = 2 ^ lev n + rem n` for `n ≥ 1`. -/
noncomputable def lev (n : ℕ) : ℕ := Nat.log 2 n

/-- The remainder `n - 2 ^ lev n`, so that `n = 2 ^ lev n + rem n` for `n ≥ 1`. -/
noncomputable def rem (n : ℕ) : ℕ := n - 2 ^ lev n

lemma lev_rem {k i : ℕ} (hi : i < 2 ^ k) : lev (2 ^ k + i) = k ∧ rem (2 ^ k + i) = i := by
  have h : lev (2 ^ k + i) = k :=
    Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
  exact ⟨h, by rw [rem, h]; omega⟩

lemma eq_two_pow_add {n : ℕ} (hn : 1 ≤ n) : n = 2 ^ lev n + rem n ∧ rem n < 2 ^ lev n := by
  have h1 : 2 ^ lev n ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h2 : n < 2 ^ (lev n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  rw [pow_succ] at h2
  exact ⟨by rw [rem]; omega, by rw [rem]; omega⟩

/-- The projection point map `π_n` (for `n ≥ 1`). -/
noncomputable def piN (n : ℕ) (x : ℕ → Bool) : ℕ → Bool :=
  cut (if idx (lev n) x < rem n then lev n + 1 else lev n) x

lemma piN_eq {k i : ℕ} (hi : i ≤ 2 ^ k) (x : ℕ → Bool) :
    piN (2 ^ k + i) x = cut (if idx k x < i then k + 1 else k) x := by
  rcases hi.lt_or_eq with hi | rfl
  · obtain ⟨h1, h2⟩ := lev_rem hi
    rw [piN, h1, h2]
  · have : 2 ^ k + 2 ^ k = 2 ^ (k + 1) + 0 := by rw [pow_succ]; ring
    obtain ⟨h1, h2⟩ := lev_rem (k := k + 1) (i := 0) (by positivity)
    rw [piN, this, h1, h2, if_neg (Nat.not_lt_zero _), if_pos (idx_lt k x)]

lemma piN_cut (n : ℕ) (x : ℕ → Bool) : piN n x = piN n (cut (lev n + 1) x) := by
  simp only [piN]
  rw [idx_cut (by omega)]
  split_ifs <;> rw [cut_cut (by omega)]

lemma continuous_piN (n : ℕ) : Continuous (piN n) := continuous_of_eq_cut _ _ (piN_cut n)

/-- `π_n x` agrees with `x` on the first `lev n` coordinates. -/
lemma piN_apply_of_lt {n j : ℕ} (x : ℕ → Bool) (hj : j < lev n) : piN n x j = x j := by
  simp only [piN, cut]; split_ifs <;> first | rfl | omega

/- ### The basis -/

/-- Basis vectors: `1` for `n = 0`; for `n = 2ᵏ + q`, the indicator of the cylinder whose first
`k` coordinates are the bits of `q` and whose coordinate `k` is `true`. -/
noncomputable def bvec (n : ℕ) : C(ℕ → Bool, ℝ) :=
  if n = 0 then 1 else
    ⟨fun x ↦ if idx (lev n + 1) x = rem n + 2 ^ lev n then 1 else 0,
      continuous_of_eq_cut _ (lev n + 1) fun x ↦ by rw [idx_cut le_rfl]⟩

/-- The point `tₙ`: the leftmost point of the half-cylinder where coordinate `lev n` is `true`. -/
noncomputable def tpt (n : ℕ) : ℕ → Bool := wpt (lev n + 1) (rem n + 2 ^ lev n)

/-- The point `sₙ`: the leftmost point of the cylinder split at node `n`. -/
noncomputable def spt (n : ℕ) : ℕ → Bool := wpt (lev n) (rem n)

/-- Coordinate functionals: evaluation at the constant sequence `false` for `n = 0`, and
`f ↦ f (tpt n) - f (spt n)` otherwise. -/
noncomputable def cvec (n : ℕ) : StrongDual ℝ C(ℕ → Bool, ℝ) :=
  if n = 0 then ContinuousMap.evalCLM ℝ (wpt 0 0) else
    ContinuousMap.evalCLM ℝ (tpt n) - ContinuousMap.evalCLM ℝ (spt n)

lemma bvec_apply {n : ℕ} (hn : n ≠ 0) (x : ℕ → Bool) :
    bvec n x = if idx (lev n + 1) x = rem n + 2 ^ lev n then 1 else 0 := by
  simp [bvec, hn]

lemma cvec_apply {n : ℕ} (hn : n ≠ 0) (f : C(ℕ → Bool, ℝ)) : cvec n f = f (tpt n) - f (spt n) := by
  simp [cvec, hn]

lemma wpt_zero : wpt 0 0 = fun _ ↦ false := by funext j; simp [wpt]

lemma cut_zero (x : ℕ → Bool) : cut 0 x = fun _ ↦ false := by funext j; simp [cut]

/-- `π₁` is the constant map to the sequence `false`. -/
lemma piN_one (x : ℕ → Bool) : piN 1 x = fun _ ↦ false := by
  rw [show (1 : ℕ) = 2 ^ 0 + 0 from rfl, piN_eq (by norm_num), if_neg (by omega), cut_zero]

/- ### Biorthogonality -/

/-- The coordinate functional of node `0` (evaluation at the constant sequence `false`) is `1` on
`bvec 0` and `0` on the other basis vectors. -/
lemma cvec_zero_apply_bvec (j : ℕ) : cvec 0 (bvec j) = (Pi.single j (1 : ℝ) : ℕ → ℝ) 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [cvec, bvec]
  rw [Pi.single_apply, if_neg (by omega)]
  simp only [cvec, if_true]
  rw [ContinuousMap.evalCLM_apply, bvec_apply (by omega), idx_wpt]
  have : 0 < rem j + 2 ^ lev j := by positivity
  exact if_neg (by rw [Nat.zero_mod]; omega)

/-- If node `j` lies on a lower level than node `i`, then `bvec j` takes the same value at the
points `tpt i` and `spt i`: they agree on the first `lev j + 1` coordinates. -/
lemma bvec_apply_tpt_eq_bvec_apply_spt {i j : ℕ} (hj : j ≠ 0) (h : lev j < lev i) :
    bvec j (tpt i) = bvec j (spt i) := by
  rw [bvec_apply hj, bvec_apply hj, tpt, spt, idx_wpt, idx_wpt,
    show min (lev j + 1) (lev i + 1) = lev j + 1 by omega,
    show min (lev j + 1) (lev i) = lev j + 1 by omega, Nat.add_mod,
    Nat.mod_eq_zero_of_dvd (Nat.pow_dvd_pow 2 h), add_zero, Nat.mod_mod]

/-- If node `i ≥ 1` lies on a level at most that of node `j ≥ 1`, then `bvec j` vanishes at
`spt i`. -/
lemma bvec_apply_spt_of_lev_le {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (h : lev i ≤ lev j) :
    bvec j (spt i) = 0 := by
  have hi2 := (eq_two_pow_add (Nat.one_le_iff_ne_zero.2 hi)).2
  have hp : 2 ^ lev i ≤ 2 ^ lev j := Nat.pow_le_pow_right (by norm_num) h
  rw [bvec_apply hj, spt, idx_wpt, show min (lev j + 1) (lev i) = lev i by omega,
    Nat.mod_eq_of_lt hi2, if_neg (by omega)]

/-- If node `i ≥ 1` lies on a level at most that of node `j ≥ 1`, then `bvec j` is `1` at
`tpt i` when `i = j` and `0` otherwise. -/
lemma bvec_apply_tpt_of_lev_le {i j : ℕ} (hi : i ≠ 0) (hj : j ≠ 0) (h : lev i ≤ lev j) :
    bvec j (tpt i) = if i = j then 1 else 0 := by
  obtain ⟨hi1, hi2⟩ := eq_two_pow_add (Nat.one_le_iff_ne_zero.2 hi)
  obtain ⟨hj1, hj2⟩ := eq_two_pow_add (Nat.one_le_iff_ne_zero.2 hj)
  have hp : 2 ^ lev i ≤ 2 ^ lev j := Nat.pow_le_pow_right (by norm_num) h
  rw [bvec_apply hj, tpt, idx_wpt, show min (lev j + 1) (lev i + 1) = lev i + 1 by omega,
    Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
  by_cases hij : i = j
  · rw [if_pos (by omega), if_pos hij]
  · rw [if_neg (by omega), if_neg hij]

lemma ortho (i j : ℕ) : cvec i (bvec j) = (Pi.single j (1 : ℝ) : ℕ → ℝ) i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact cvec_zero_apply_bvec j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [cvec_apply (by omega)]
    simp [bvec, show i ≠ 0 by omega]
  rw [cvec_apply (by omega), Pi.single_apply]
  by_cases hk : lev j < lev i
  · rw [bvec_apply_tpt_eq_bvec_apply_spt (by omega) hk, sub_self, if_neg]
    rintro rfl
    exact lt_irrefl _ hk
  · rw [bvec_apply_tpt_of_lev_le (by omega) (by omega) (by omega),
      bvec_apply_spt_of_lev_le (by omega) (by omega) (by omega), sub_zero]

/-- One step of the partial sums: adding the term of node `n ≥ 1` to `f (π_n x)` gives
`f (π_{n+1} x)`. -/
lemma apply_piN_add_cvec_mul_bvec (f : C(ℕ → Bool, ℝ)) {n : ℕ} (hn : 1 ≤ n) (x : ℕ → Bool) :
    f (piN n x) + cvec n f * bvec n x = f (piN (n + 1) x) := by
  obtain ⟨hn1, hn2⟩ := eq_two_pow_add hn
  rw [cvec_apply (by omega), bvec_apply (by omega), tpt, spt]
  set k := lev n
  set q := rem n
  have hpn : piN n x = cut (if idx k x < q then k + 1 else k) x := by rw [hn1, piN_eq hn2.le]
  have hpn1 : piN (n + 1) x = cut (if idx k x < q + 1 then k + 1 else k) x := by
    rw [hn1, add_assoc, piN_eq (by omega)]
  have hs := idx_succ k x
  have hlt := idx_lt k x
  rw [hpn, hpn1]
  rcases lt_trichotomy (idx k x) q with h | h | h
  · have e : idx (k + 1) x ≠ q + 2 ^ k := by rw [hs]; split_ifs <;> omega
    rw [if_pos h, if_pos (show idx k x < q + 1 by omega), if_neg e, mul_zero, add_zero]
  · rw [if_neg (show ¬ idx k x < q by omega), if_pos (show idx k x < q + 1 by omega),
      cut_eq_wpt k, cut_eq_wpt (k + 1), h, hs]
    by_cases hx : x k
    · rw [if_pos hx, h, if_pos rfl]; ring
    · rw [if_neg hx, h, add_zero, if_neg (by omega), wpt_succ_of_lt hn2]; ring
  · have e : idx (k + 1) x ≠ q + 2 ^ k := by rw [hs]; split_ifs <;> omega
    rw [if_neg (show ¬ idx k x < q by omega), if_neg (show ¬ idx k x < q + 1 by omega), if_neg e,
      mul_zero, add_zero]

/-- Partial sums are `f ∘ π_n`. -/
lemma partial_sum (f : C(ℕ → Bool, ℝ)) {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ range n, cvec i f • bvec i = f.comp ⟨piN n, continuous_piN n⟩ := by
  induction n, hn using Nat.le_induction with
  | base =>
    ext x
    simp [cvec, bvec, wpt_zero, piN_one]
  | succ n hn ih =>
    rw [sum_range_succ, ih]
    ext x
    simpa using apply_piN_add_cvec_mul_bvec f hn x

lemma tendsto_partial_sum (f : C(ℕ → Bool, ℝ)) :
    Tendsto (fun n ↦ ∑ i ∈ range n, cvec i f • bvec i) atTop (𝓝 f) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_cylinder_dist_lt f (half_pos hε)
  refine ⟨2 ^ K, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans Nat.one_le_two_pow hn
  have hlev : K ≤ lev n := Nat.le_log_of_pow_le (by norm_num) hn
  rw [partial_sum f hn1]
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 fun x ↦ ?_) (half_lt_self hε)
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  exact (hK _ _ fun j hj ↦ piN_apply_of_lt x (by omega)).le

/-- **A Schauder basis of `C(ℕ → Bool, ℝ)`** (the Schauder system of the Cantor space). -/
noncomputable def cantorBasis : SchauderBasis ℝ C(ℕ → Bool, ℝ) where
  basis := bvec
  coord := cvec
  ortho i j := by rw [ortho i j]; simp [Pi.single_apply]
  expansion f := by
    unfold HasSum
    rw [SummationFilter.conditional_filter_eq_map_range, tendsto_map'_iff]
    exact tendsto_partial_sum f

/-- A space with a Schauder basis is separable. -/
lemma separableSpace_of_schauderBasis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (b : SchauderBasis ℝ E) : TopologicalSpace.SeparableSpace E := by
  set S : Set E := ⋃ n : ℕ, Set.range (fun c : Fin n → ℝ ↦ ∑ i : Fin n, c i • b i)
  have hS : TopologicalSpace.IsSeparable S :=
    TopologicalSpace.IsSeparable.iUnion fun n ↦ TopologicalSpace.isSeparable_range (by fun_prop)
  have hmem : ∀ x : E, x ∈ closure S := by
    intro x
    refine mem_closure_of_tendsto (b.tendsto_proj x) (Eventually.of_forall fun n ↦ ?_)
    refine Set.mem_iUnion.2 ⟨n, fun i ↦ b.coord i x, ?_⟩
    rw [SchauderBasis.proj_apply, ← Fin.sum_univ_eq_sum_range (fun i ↦ b.coord i x • b i)]
  rw [← TopologicalSpace.isSeparable_univ_iff]
  exact hS.closure.mono fun x _ ↦ hmem x

/-- **The closed unit ball of the dual of a separable space is a continuous image of the Cantor
space**, for the weak-* topology (Banach–Alaoglu, metrizability of the ball,
Hausdorff–Alexandroff). -/
lemma exists_continuous_range_eq_weakDual_closedBall (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace.SeparableSpace E] :
    ∃ g : (ℕ → Bool) → WeakDual ℝ E, Continuous g ∧
      Set.range g = WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1 := by
  set K : Set (WeakDual ℝ E) := WeakDual.toStrongDual ⁻¹' closedBall (0 : StrongDual ℝ E) 1
  have hK : IsCompact K := WeakDual.isCompact_closedBall 0 1
  have : TopologicalSpace.MetrizableSpace K := WeakDual.metrizable_of_isCompact ℝ E K hK
  let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have : Nonempty K := ⟨⟨0, by simp [K]⟩⟩
  obtain ⟨g, hg, hgs⟩ := exists_nat_bool_continuous_surjective_of_compact K
  refine ⟨fun t ↦ g t, continuous_subtype_val.comp hg, ?_⟩
  rw [Set.range_comp' Subtype.val g, hgs.range_eq, Set.image_univ, Subtype.range_coe]

/-- A weak-* continuous family `g` of functionals of norm at most `1` on a compact space `X` which
is norming (every `x` has some `t` with `g t x = ‖x‖`) gives a linear isometry
`x ↦ (t ↦ g t x)` from `E` into `C(X, ℝ)`. -/
lemma nonempty_linearIsometry_of_norming {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [CompactSpace X] (g : X → WeakDual ℝ E) (hg : Continuous g)
    (hle : ∀ t, ‖WeakDual.toStrongDual (g t)‖ ≤ 1) (hx : ∀ x : E, ∃ t, g t x = ‖x‖) :
    Nonempty (E →ₗᵢ[ℝ] C(X, ℝ)) := by
  let T : E → C(X, ℝ) := fun x ↦ ⟨fun t ↦ g t x, (WeakDual.eval_continuous x).comp hg⟩
  have hT : ∀ x t, T x t = g t x := fun _ _ ↦ rfl
  have hnorm : ∀ x, ‖T x‖ = ‖x‖ := by
    intro x
    apply le_antisymm
    · refine (ContinuousMap.norm_le _ (norm_nonneg x)).2 fun t ↦ ?_
      calc ‖T x t‖ = ‖WeakDual.toStrongDual (g t) x‖ := rfl
        _ ≤ ‖WeakDual.toStrongDual (g t)‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 1 * ‖x‖ := by gcongr; exact hle t
        _ = ‖x‖ := one_mul _
    · obtain ⟨t, ht⟩ := hx x
      calc ‖x‖ = ‖T x t‖ := by rw [hT, ht, Real.norm_of_nonneg (norm_nonneg x)]
        _ ≤ ‖T x‖ := (T x).norm_coe_le_norm t
  exact ⟨{ toFun := T
           map_add' := fun x y ↦ by ext t; simp [hT]
           map_smul' := fun c x ↦ by ext t; simp [hT]
           norm_map' := hnorm }⟩

/-- **The Cantor-space step of the Banach–Mazur theorem.** Every separable real normed space
(completeness is not needed) embeds isometrically into `C(ℕ → Bool, ℝ)`. -/
theorem exists_linearIsometry_cantor (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] : Nonempty (E →ₗᵢ[ℝ] C(ℕ → Bool, ℝ)) := by
  obtain ⟨g, hg, hrange⟩ := exists_continuous_range_eq_weakDual_closedBall E
  refine nonempty_linearIsometry_of_norming g hg (fun t ↦ ?_) (fun x ↦ ?_)
  · have ht : g t ∈ Set.range g := ⟨t, rfl⟩
    rw [hrange] at ht
    simpa using ht
  · obtain ⟨φ, hφ, hφx⟩ := exists_dual_vector'' ℝ x
    have hφK : StrongDual.toWeakDual φ ∈ Set.range g := by rw [hrange]; simpa using hφ
    obtain ⟨t, ht⟩ := hφK
    exact ⟨t, by rw [ht]; exact hφx⟩


end CantorUniversal
