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

public import FormalConjecturesForMathlib.Geometry.BoxPacking.NextFit
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Packing boxes into cubes

A countable family of half-open boxes `[t, t + r) ⊆ ℝᵏ` with all sides in `[0, s]` and total volume
at most `V` can be moved by translations, disjointly, into the cubes `[0, 2s)ᵏ` with indices `0, …,
⌊A · V + B⌋`, where `A` and `B` depend only on `k` and `s`. The proof is by induction on `k`: the
boxes are sorted into dyadic classes by their first side, the cross sections of each class are
packed by induction, and the resulting slabs are stacked by next fit (`BoxPacking.exists_nextFit`).

## Main statements

* `BoxPacking.exists_cubePacking`: the packing into cubes `[0, 2s)ᵏ` with indices `≤ A · V + B`.
* `BoxPacking.exists_cube`: the packing into one cube `[0, c]ᵏ` with `c` depending on `k, s, V`.

The height of the stacked slabs (`BoxPacking.tsum_layers_le`) is bounded layer by layer
(`BoxPacking.mul_mul_inv_two_pow_le`) and then summed against a geometric series
(`BoxPacking.tsum_ofReal_le_mul_add_two_mul`).

The induction step `BoxPacking.cubePacking_succ` counts the slabs of each class
(`BoxPacking.exists_lt_and_le_add_one`), stacks them (`BoxPacking.exists_stack_slabs`), bounds the
cube indices (`BoxPacking.le_div_mul_add_of_mul_le`) and places every box on the slab of its class
(`BoxPacking.exists_packing_cons_of_slabs`). The placement bounds the positions
(`BoxPacking.cons_nonneg_and_add_le`), checks disjointness (`BoxPacking.disjoint_box_cons_of_le`)
and puts the empty boxes anywhere (`BoxPacking.exists_packing_of_pos`,
`BoxPacking.disjoint_box_of_pos`).

The cubes are then placed side by side along one axis (`BoxPacking.disjoint_box_add`,
`BoxPacking.add_single_mul_nonneg_and_add_le`, `BoxPacking.disjoint_box_add_single_of_ne`).
-/

@[expose] public section

open Finset Set ENNReal

namespace BoxPacking

/-- The half-open box `[t, t + r)` in `ℝᵏ`. -/
def box {k : ℕ} (t r : Fin k → ℝ) : Set (Fin k → ℝ) :=
  Set.pi univ fun j ↦ Ico (t j) (t j + r j)

theorem mem_box {k : ℕ} {t r x : Fin k → ℝ} : x ∈ box t r ↔ ∀ j, t j ≤ x j ∧ x j < t j + r j := by
  simp [box, Set.mem_pi]

theorem box_eq_empty {k : ℕ} {t r : Fin k → ℝ} {j : Fin k} (hj : r j ≤ 0) : box t r = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx ↦ by
    have := mem_box.1 hx j; linarith [this.1, this.2]

/-- Partial sums are bounded by a bound on the `ENNReal` sum. -/
theorem sum_range_le_of_tsum_ofReal_le {h : ℕ → ℝ} {H : ℝ} (h0 : ∀ n, 0 ≤ h n) (hH : 0 ≤ H)
    (hs : ∑' n, ENNReal.ofReal (h n) ≤ ENNReal.ofReal H) (N : ℕ) : ∑ i ∈ range N, h i ≤ H := by
  rw [← ENNReal.ofReal_le_ofReal_iff hH, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ h0 i]
  exact (ENNReal.sum_le_tsum _).trans hs

/-- The dyadic class of `x > 0` relative to `s`: the least `j` with `s · 2⁻⁽ʲ⁺¹⁾ < x`. -/
noncomputable def dyadicClass (s x : ℝ) : ℕ :=
  open Classical in if h : ∃ j : ℕ, s * (2⁻¹ : ℝ) ^ (j + 1) < x then Nat.find h else 0

theorem exists_mul_inv_two_pow_succ_lt (s : ℝ) {x : ℝ} (hx : 0 < x) :
    ∃ j : ℕ, s * (2⁻¹ : ℝ) ^ (j + 1) < x := by
  have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2⁻¹ : ℝ)) (by norm_num)
    (by norm_num)).comp (Filter.tendsto_add_atTop_nat 1)).const_mul s
  rw [mul_zero] at this
  exact (this.eventually (gt_mem_nhds hx)).exists

theorem mul_inv_two_pow_dyadicClass_succ_lt {s x : ℝ} (hx : 0 < x) :
    s * (2⁻¹ : ℝ) ^ (dyadicClass s x + 1) < x := by
  classical
  have h := exists_mul_inv_two_pow_succ_lt s hx
  simp only [dyadicClass, h, dite_true]
  convert Nat.find_spec h

theorem le_mul_inv_two_pow_dyadicClass {s x : ℝ} (hx : 0 < x) (hxs : x ≤ s) :
    x ≤ s * (2⁻¹ : ℝ) ^ dyadicClass s x := by
  classical
  have h := exists_mul_inv_two_pow_succ_lt s hx
  have hd : dyadicClass s x = Nat.find h := by simp only [dyadicClass, h, dite_true]
  rcases hj : dyadicClass s x with _ | j
  · simpa using hxs
  · have := Nat.find_min h (show j < Nat.find h by omega)
    exact not_lt.1 this

theorem head_mem_box {k : ℕ} {x r : Fin (k + 1) → ℝ} {a : ℝ} {τ : Fin k → ℝ}
    (hx : x ∈ box (Fin.cons a τ) r) : a ≤ x 0 ∧ x 0 < a + r 0 := by
  simpa using mem_box.1 hx 0

theorem tail_mem_box {k : ℕ} {x r : Fin (k + 1) → ℝ} {a : ℝ} {τ ρ : Fin k → ℝ}
    (hρ : ∀ i, ρ i = r i.succ) (hx : x ∈ box (Fin.cons a τ) r) : Fin.tail x ∈ box τ ρ :=
  mem_box.2 fun i ↦ by simpa [hρ, Fin.tail] using mem_box.1 hx i.succ

/-- The packing statement in dimension `k`: boxes with sides in `[0, s]` and total volume `≤ V` fit
disjointly into cubes `[0, 2s)ᵏ` with indices at most `A · V + B` (`bin n` is the index of the cube
of box `n`). -/
def CubePacking (k : ℕ) (s A B : ℝ) : Prop :=
  ∀ V : ℝ, 0 ≤ V → ∀ r : ℕ → Fin k → ℝ, (∀ n j, 0 ≤ r n j ∧ r n j ≤ s) →
    ∑' n, ENNReal.ofReal (∏ j, r n j) ≤ ENNReal.ofReal V →
    ∃ (bin : ℕ → ℕ) (t : ℕ → Fin k → ℝ), (∀ n, (bin n : ℝ) ≤ A * V + B) ∧
      (∀ n j, 0 ≤ t n j ∧ t n j + r n j ≤ 2 * s) ∧
      ∀ m n, m ≠ n → bin m = bin n → Disjoint (box (t m) (r m)) (box (t n) (r n))

theorem cubePacking_one {s : ℝ} (hs : 0 < s) : CubePacking 1 s s⁻¹ 0 := by
  intro V hV r hr hsum
  have hsum' : ∀ N, ∑ i ∈ range N, r i 0 ≤ V :=
    sum_range_le_of_tsum_ofReal_le (fun n ↦ (hr n 0).1) hV (by simpa using hsum)
  obtain ⟨bin, pos, hbin, hpos, hdisj⟩ :=
    exists_nextFit (fun n ↦ (hr n 0).1) (fun n ↦ (hr n 0).2) hsum'
  refine ⟨bin, fun n _ ↦ pos n, fun n ↦ ?_, fun n j ↦ ?_, fun m n hmn he ↦ ?_⟩
  · rw [add_zero, inv_mul_eq_div, le_div_iff₀ hs]; linarith [hbin n]
  · rw [Fin.fin_one_eq_zero j]; exact hpos n
  · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
    have h1 := mem_box.1 hx 0
    have h2 := mem_box.1 hx' 0
    exact Set.disjoint_left.1 (hdisj m n hmn he) ⟨h1.1, h1.2⟩ ⟨h2.1, h2.2⟩

/-- Summing the classes `c n = j` of an `ℝ≥0∞`-valued series over all `j` gives back the series
(compare `ENNReal.tsum_fiberwise`, stated with subtypes). -/
theorem _root_.ENNReal.tsum_tsum_ite_eq {α β : Type*} [DecidableEq β] (f : α → ℝ≥0∞)
    (c : α → β) : ∑' j, ∑' n, (if c n = j then f n else 0) = ∑' n, f n := by
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun n ↦ by simp_rw [eq_comm (a := c n)]; exact tsum_ite_eq (c n) fun _ ↦ f n

/-- A box in `ℝᵏ⁺¹` whose first side exceeds `s 2⁻⁽ʲ⁺¹⁾` has a cross section of volume at most
`2ʲ⁺¹ / s` times its own volume. -/
theorem prod_tail_le {k : ℕ} {r : Fin (k + 1) → ℝ} (hr : ∀ i, 0 ≤ r i) {s : ℝ} (hs : 0 < s)
    {j : ℕ} (h : s * (2⁻¹ : ℝ) ^ (j + 1) < r 0) :
    ∏ i, Fin.tail r i ≤ 2 ^ (j + 1) / s * ∏ i, r i := by
  rw [inv_pow, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)] at h
  have key : 1 ≤ 2 ^ (j + 1) / s * r 0 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs]; linarith
  have hP : 0 ≤ ∏ i : Fin k, r i.succ := prod_nonneg fun i _ ↦ hr i.succ
  rw [Fin.prod_univ_succ]
  calc ∏ i, Fin.tail r i = 1 * ∏ i : Fin k, r i.succ := by simp [Fin.tail]
    _ ≤ (2 ^ (j + 1) / s * r 0) * ∏ i : Fin k, r i.succ := mul_le_mul_of_nonneg_right key hP
    _ = _ := by ring

/-- The pieces `Nat.pair j b` with `b < N j`, each of size `h j`, have total size
`∑ⱼ N j · h j`. -/
theorem tsum_ofReal_ite_unpair (N : ℕ → ℕ) (h : ℕ → ℝ) :
    ∑' p, ENNReal.ofReal (if (Nat.unpair p).2 < N (Nat.unpair p).1 then h (Nat.unpair p).1
      else 0) = ∑' j, (N j : ℝ≥0∞) * ENNReal.ofReal (h j) := by
  rw [← Nat.pairEquiv.tsum_eq]
  simp only [Nat.pairEquiv_apply, Function.uncurry_def, Nat.unpair_pair]
  rw [show (∑' c : ℕ × ℕ, ENNReal.ofReal (if c.2 < N c.1 then h c.1 else 0)) =
      ∑' j, ∑' b, ENNReal.ofReal (if b < N j then h j else 0) from
      ENNReal.tsum_prod (f := fun j b ↦ ENNReal.ofReal (if b < N j then h j else 0))]
  refine tsum_congr fun j ↦ ?_
  rw [tsum_eq_sum (s := range (N j)) fun b hb ↦ by
    rw [Finset.mem_range, not_lt] at hb; rw [if_neg (not_lt.2 hb)]; simp]
  rw [sum_congr rfl fun b hb ↦ by rw [if_pos (Finset.mem_range.1 hb)]]
  simp [nsmul_eq_mul]

/-- A series of terms `a j ≤ c W j + d 2⁻ʲ` with `c, d ≥ 0`, `W ≥ 0` and `∑ W ≤ V` has
sum at most `c V + 2 d` in `ℝ≥0∞`. -/
theorem tsum_ofReal_le_mul_add_two_mul {a W : ℕ → ℝ} {c d V : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hV : 0 ≤ V) (hW0 : ∀ j, 0 ≤ W j) (ha : ∀ j, a j ≤ c * W j + d * 2⁻¹ ^ j)
    (hW : ∑' j, ENNReal.ofReal (W j) ≤ ENNReal.ofReal V) :
    ∑' j, ENNReal.ofReal (a j) ≤ ENNReal.ofReal (c * V + 2 * d) := by
  calc ∑' j, ENNReal.ofReal (a j)
      ≤ ∑' j, (ENNReal.ofReal c * ENNReal.ofReal (W j) + ENNReal.ofReal d * 2⁻¹ ^ j) := by
        refine ENNReal.tsum_le_tsum fun j ↦ ?_
        have e2 : (2⁻¹ : ℝ≥0∞) ^ j = ENNReal.ofReal (2⁻¹ ^ j) := by
          rw [ENNReal.ofReal_pow (by norm_num)]; simp
        rw [← ENNReal.ofReal_mul hc, e2, ← ENNReal.ofReal_mul hd,
          ← ENNReal.ofReal_add (mul_nonneg hc (hW0 j)) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (ha j)
    _ = ENNReal.ofReal c * ∑' j, ENNReal.ofReal (W j) + ENNReal.ofReal d * 2 := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
          ENNReal.tsum_geometric_two]
    _ ≤ ENNReal.ofReal c * ENNReal.ofReal V + ENNReal.ofReal d * 2 := by gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_mul hc, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
          ← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring

/-- A layer of `n ≤ A (2ʲ⁺¹ / s) W + B + 1` slabs of height `s 2⁻ʲ` has height at most
`2 A W + (B + 1) s 2⁻ʲ`. -/
theorem mul_mul_inv_two_pow_le {s A B W n : ℝ} (hs : 0 < s) {j : ℕ}
    (hn : n ≤ A * (2 ^ (j + 1) / s * W) + B + 1) :
    n * (s * 2⁻¹ ^ j) ≤ 2 * A * W + (B + 1) * s * 2⁻¹ ^ j :=
  calc n * (s * 2⁻¹ ^ j)
      ≤ (A * (2 ^ (j + 1) / s * W) + B + 1) * (s * 2⁻¹ ^ j) :=
        mul_le_mul_of_nonneg_right hn (by positivity)
    _ = 2 * A * W + (B + 1) * s * 2⁻¹ ^ j := by rw [inv_pow, pow_succ]; field_simp; ring

/-- The height of the stacked slabs: if `N j ≤ A (2ʲ⁺¹ / s) W j + B + 1` and `∑ W ≤ V`, then
`∑ⱼ N j · s 2⁻ʲ ≤ 2 A V + 2 (B + 1) s`. -/
theorem tsum_layers_le {s A B V : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B) (hV : 0 ≤ V)
    {N : ℕ → ℕ} {W : ℕ → ℝ} (hW0 : ∀ j, 0 ≤ W j)
    (hN : ∀ j, (N j : ℝ) ≤ A * (2 ^ (j + 1) / s * W j) + B + 1)
    (hW : ∑' j, ENNReal.ofReal (W j) ≤ ENNReal.ofReal V) :
    ∑' j, (N j : ℝ≥0∞) * ENNReal.ofReal (s * 2⁻¹ ^ j) ≤
      ENNReal.ofReal (2 * A * V + 2 * (B + 1) * s) := by
  have e : ∀ j, (N j : ℝ≥0∞) * ENNReal.ofReal (s * 2⁻¹ ^ j) =
      ENNReal.ofReal ((N j : ℝ) * (s * 2⁻¹ ^ j)) := fun j ↦ by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [tsum_congr e]
  exact (tsum_ofReal_le_mul_add_two_mul (a := fun j ↦ (N j : ℝ) * (s * 2⁻¹ ^ j))
    (by positivity) (by positivity) hV hW0 (fun j ↦ mul_mul_inv_two_pow_le hs (hN j)) hW).trans_eq
    (congrArg ENNReal.ofReal (by ring))

/-- Two boxes in `ℝᵏ⁺¹` are disjoint if their first sides are disjoint intervals or their cross
sections are disjoint boxes. -/
theorem disjoint_box_cons {k : ℕ} {a b : ℝ} {τ σ : Fin k → ℝ} {r r' : Fin (k + 1) → ℝ}
    (h : Disjoint (Ico a (a + r 0)) (Ico b (b + r' 0)) ∨
      Disjoint (box τ (Fin.tail r)) (box σ (Fin.tail r'))) :
    Disjoint (box (Fin.cons a τ) r) (box (Fin.cons b σ) r') := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ h.elim (fun h ↦ ?_) fun h ↦ ?_
  · exact Set.disjoint_left.1 h (head_mem_box hx) (head_mem_box hx')
  · exact Set.disjoint_left.1 h (tail_mem_box (fun _ ↦ rfl) hx) (tail_mem_box (fun _ ↦ rfl) hx')

/-- The cross sections of the boxes `r n ⊆ ℝᵏ⁺¹` whose first side is positive and lies in the
dyadic class `j` relative to `s`; all other boxes give `0`. -/
noncomputable def crossSection {k : ℕ} (s : ℝ) (r : ℕ → Fin (k + 1) → ℝ) (j n : ℕ) : Fin k → ℝ :=
  if 0 < r n 0 ∧ dyadicClass s (r n 0) = j then Fin.tail (r n) else 0

theorem crossSection_of_pos {k : ℕ} {s : ℝ} {r : ℕ → Fin (k + 1) → ℝ} {n : ℕ} (hn : 0 < r n 0) :
    crossSection s r (dyadicClass s (r n 0)) n = Fin.tail (r n) := by
  rw [crossSection, if_pos ⟨hn, rfl⟩]

theorem crossSection_mem_Icc {k : ℕ} {s : ℝ} (hs : 0 ≤ s) {r : ℕ → Fin (k + 1) → ℝ}
    (hr : ∀ n j, 0 ≤ r n j ∧ r n j ≤ s) (j n : ℕ) (i : Fin k) :
    0 ≤ crossSection s r j n i ∧ crossSection s r j n i ≤ s := by
  rw [crossSection]; split_ifs
  · exact hr n i.succ
  · exact ⟨le_rfl, hs⟩

/-- If boxes in `ℝᵏ⁺¹` have total volume `≤ V`, then the dyadic classes of their first sides have
volumes `W j` with `∑ W j ≤ V`, and the cross sections of class `j` have total volume
`≤ (2ʲ⁺¹ / s) W j`. -/
theorem exists_tsum_crossSection_le {k : ℕ} (hk : 1 ≤ k) {s V : ℝ} (hs : 0 < s)
    {r : ℕ → Fin (k + 1) → ℝ} (hr : ∀ n j, 0 ≤ r n j)
    (hsum : ∑' n, ENNReal.ofReal (∏ j, r n j) ≤ ENNReal.ofReal V) :
    ∃ W : ℕ → ℝ, (∀ j, 0 ≤ W j) ∧ ∑' j, ENNReal.ofReal (W j) ≤ ENNReal.ofReal V ∧
      ∀ j, ∑' n, ENNReal.ofReal (∏ i, crossSection s r j n i) ≤
        ENNReal.ofReal (2 ^ (j + 1) / s * W j) := by
  obtain ⟨Wₑ, hWₑ⟩ : ∃ Wₑ : ℕ → ℝ≥0∞, ∀ j, Wₑ j = ∑' n, if dyadicClass s (r n 0) = j then
      (if 0 < r n 0 then ENNReal.ofReal (∏ i, r n i) else 0) else 0 := ⟨_, fun _ ↦ rfl⟩
  have hWₑsum : ∑' j, Wₑ j ≤ ENNReal.ofReal V := by
    simp_rw [hWₑ]; rw [ENNReal.tsum_tsum_ite_eq]
    exact (ENNReal.tsum_le_tsum fun n ↦ by split_ifs <;> simp).trans hsum
  have hWofReal : ∀ j, ENNReal.ofReal (Wₑ j).toReal = Wₑ j := fun j ↦ ENNReal.ofReal_toReal
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((ENNReal.le_tsum j).trans hWₑsum))
  refine ⟨fun j ↦ (Wₑ j).toReal, fun j ↦ ENNReal.toReal_nonneg,
    by simpa only [hWofReal] using hWₑsum, fun j ↦ ?_⟩
  rw [ENNReal.ofReal_mul (by positivity), hWofReal, hWₑ, ← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n ↦ ?_
  by_cases hn : 0 < r n 0 ∧ dyadicClass s (r n 0) = j
  · rw [crossSection, if_pos hn, if_pos hn.2, if_pos hn.1, ← ENNReal.ofReal_mul (by positivity)]
    have hpos := mul_inv_two_pow_dyadicClass_succ_lt (s := s) hn.1
    rw [hn.2] at hpos
    exact ENNReal.ofReal_le_ofReal (prod_tail_le (hr n) hs hpos)
  · have : ∏ i, crossSection s r j n i = 0 := by
      rw [crossSection, if_neg hn]; exact prod_eq_zero (i := ⟨0, hk⟩) (mem_univ _) rfl
    rw [this]; simp

/- ### Auxiliary lemmas for the induction step -/

/-- If `b j n ≤ X j` with `X j ≥ 0`, then `N j = ⌊X j⌋₊ + 1` is a strict upper bound of every
`b j n` and is at most `X j + 1`. -/
theorem exists_lt_and_le_add_one {ι κ : Type*} {X : ι → ℝ} (hX : ∀ j, 0 ≤ X j)
    {b : ι → κ → ℕ} (hb : ∀ j n, (b j n : ℝ) ≤ X j) :
    ∃ N : ι → ℕ, (∀ j n, b j n < N j) ∧ ∀ j, (N j : ℝ) ≤ X j + 1 :=
  ⟨fun j ↦ ⌊X j⌋₊ + 1, fun j n ↦ Nat.lt_succ_of_le (Nat.le_floor (hb j n)),
    fun j ↦ by push_cast; linarith [Nat.floor_le (hX j)]⟩

/-- **Stacking slabs.** For `s > 0`, the slabs `b < N j` of height `s 2⁻ʲ`, of total height at most
`H`, can be stacked by next fit into columns `[0, 2s)` with indices at most `H / s`: slab `(j, b)`
goes to the column `col j b` at the height `z j b`. -/
theorem exists_stack_slabs {s H : ℝ} (hs : 0 < s) (hH : 0 ≤ H) {N : ℕ → ℕ}
    (hN : ∑' j, (N j : ℝ≥0∞) * ENNReal.ofReal (s * 2⁻¹ ^ j) ≤ ENNReal.ofReal H) :
    ∃ (col : ℕ → ℕ → ℕ) (z : ℕ → ℕ → ℝ), (∀ j b, s * col j b ≤ H) ∧
      (∀ j b, b < N j → 0 ≤ z j b ∧ z j b + s * 2⁻¹ ^ j ≤ 2 * s) ∧
      ∀ j b j' b', b < N j → b' < N j' → (j, b) ≠ (j', b') → col j b = col j' b' →
        Disjoint (Ico (z j b) (z j b + s * 2⁻¹ ^ j)) (Ico (z j' b') (z j' b' + s * 2⁻¹ ^ j')) := by
  obtain ⟨ht, hht⟩ : ∃ ht : ℕ → ℝ, ∀ p, ht p = if (Nat.unpair p).2 < N (Nat.unpair p).1 then
      s * 2⁻¹ ^ (Nat.unpair p).1 else 0 := ⟨_, fun _ ↦ rfl⟩
  have hht0 : ∀ p, 0 ≤ ht p := fun p ↦ by rw [hht]; split_ifs <;> positivity
  have hhts : ∀ p, ht p ≤ s := fun p ↦ by
    rw [hht]; split_ifs
    · exact mul_le_of_le_one_right hs.le (pow_le_one₀ (by norm_num) (by norm_num))
    · exact hs.le
  have hhtsum : ∑' p, ENNReal.ofReal (ht p) ≤ ENNReal.ofReal H := by
    simp only [hht]; exact (tsum_ofReal_ite_unpair N fun j ↦ s * 2⁻¹ ^ j).trans_le hN
  obtain ⟨col, z, hcol, hz, hzdisj⟩ :=
    exists_nextFit hht0 hhts (sum_range_le_of_tsum_ofReal_le hht0 hH hhtsum)
  have hhtp : ∀ j b, b < N j → ht (Nat.pair j b) = s * 2⁻¹ ^ j := fun j b hb ↦ by
    rw [hht, Nat.unpair_pair, if_pos hb]
  refine ⟨fun j b ↦ col (Nat.pair j b), fun j b ↦ z (Nat.pair j b), fun j b ↦ hcol _,
    fun j b hb ↦ hhtp j b hb ▸ hz _, fun j b j' b' hb hb' hne he ↦ ?_⟩
  have := hzdisj _ _ (fun h ↦ hne (Prod.mk_inj.2 (Nat.pair_eq_pair.1 h))) he
  rwa [hhtp j b hb, hhtp j' b' hb'] at this

/-- Dividing a bound `s x ≤ a V + b s` by `s > 0`. -/
theorem le_div_mul_add_of_mul_le {s x a b V : ℝ} (hs : 0 < s) (h : s * x ≤ a * V + b * s) :
    x ≤ a / s * V + b := by
  rw [show a / s * V + b = (a * V + b * s) / s by field_simp, le_div_iff₀ hs]
  linarith

/-- The point `Fin.cons a τ` places a box with sides `r` inside `[0, c]ᵏ⁺¹` if `[a, a + h]` lies
in `[0, c]` with `r 0 ≤ h` and `τ` places the cross section `Fin.tail r` inside `[0, c]ᵏ`. -/
theorem cons_nonneg_and_add_le {k : ℕ} {a h c : ℝ} {τ : Fin k → ℝ} {r : Fin (k + 1) → ℝ}
    (ha : 0 ≤ a ∧ a + h ≤ c) (hr : r 0 ≤ h) (hτ : ∀ i, 0 ≤ τ i ∧ τ i + Fin.tail r i ≤ c)
    (j : Fin (k + 1)) :
    0 ≤ (Fin.cons a τ : Fin (k + 1) → ℝ) j ∧ (Fin.cons a τ : Fin (k + 1) → ℝ) j + r j ≤ c := by
  refine Fin.cases ?_ (fun i ↦ ?_) j
  · simp only [Fin.cons_zero]; exact ⟨ha.1, by linarith [ha.2]⟩
  · simpa only [Fin.cons_succ, Fin.tail] using hτ i

/-- Boxes in `ℝᵏ⁺¹` at the heights `a, b` along the first axis are disjoint if their first sides
fit into disjoint intervals `[a, a + h)`, `[b, b + h')` or their cross sections are disjoint. -/
theorem disjoint_box_cons_of_le {k : ℕ} {a b h h' : ℝ} {τ σ : Fin k → ℝ}
    {r r' : Fin (k + 1) → ℝ} (hr : r 0 ≤ h) (hr' : r' 0 ≤ h')
    (H : Disjoint (Ico a (a + h)) (Ico b (b + h')) ∨
      Disjoint (box τ (Fin.tail r)) (box σ (Fin.tail r'))) :
    Disjoint (box (Fin.cons a τ) r) (box (Fin.cons b σ) r') :=
  disjoint_box_cons (H.imp_left fun H ↦ H.mono (Ico_subset_Ico_right (by linarith))
    (Ico_subset_Ico_right (by linarith)))

/-- Two boxes are disjoint if they are disjoint whenever both have a positive `j`-th side
(otherwise one of them is empty). -/
theorem disjoint_box_of_pos {k : ℕ} {t t' r r' : Fin k → ℝ} (j : Fin k)
    (h : 0 < r j → 0 < r' j → Disjoint (box t r) (box t' r')) :
    Disjoint (box t r) (box t' r') := by
  by_cases hm : 0 < r j
  · by_cases hn : 0 < r' j
    · exact h hm hn
    · rw [box_eq_empty (not_lt.1 hn)]; exact Set.disjoint_empty _
  · rw [box_eq_empty (not_lt.1 hm)]; exact Set.empty_disjoint _

/-- **Ignoring empty boxes.** A box with a nonpositive `j₀`-th side is empty, so it suffices to
pack the boxes with a positive `j₀`-th side: the other boxes go to the cube `0` at the origin. -/
theorem exists_packing_of_pos {k : ℕ} {r : ℕ → Fin k → ℝ} {c M : ℝ} (j₀ : Fin k)
    (hr : ∀ n j, r n j ≤ c) (hM : 0 ≤ M) {b : ℕ → ℕ} {p : ℕ → Fin k → ℝ}
    (hb : ∀ n, 0 < r n j₀ → (b n : ℝ) ≤ M)
    (hp : ∀ n, 0 < r n j₀ → ∀ j, 0 ≤ p n j ∧ p n j + r n j ≤ c)
    (hdisj : ∀ m n, m ≠ n → 0 < r m j₀ → 0 < r n j₀ → b m = b n →
      Disjoint (box (p m) (r m)) (box (p n) (r n))) :
    ∃ (bin : ℕ → ℕ) (t : ℕ → Fin k → ℝ), (∀ n, (bin n : ℝ) ≤ M) ∧
      (∀ n j, 0 ≤ t n j ∧ t n j + r n j ≤ c) ∧
      ∀ m n, m ≠ n → bin m = bin n → Disjoint (box (t m) (r m)) (box (t n) (r n)) := by
  classical
  refine ⟨fun n ↦ if 0 < r n j₀ then b n else 0, fun n ↦ if 0 < r n j₀ then p n else 0,
    fun n ↦ ?_, fun n j ↦ ?_, fun m n hmn he ↦ disjoint_box_of_pos j₀ fun hm hn ↦ ?_⟩
  · dsimp only; split_ifs with hn
    · exact hb n hn
    · rw [Nat.cast_zero]; exact hM
  · dsimp only; split_ifs with hn
    · exact hp n hn j
    · simpa using hr n j
  · simp only [hm, hn, if_true] at he ⊢
    exact hdisj m n hmn hm hn he

/-- **Placing boxes on stacked slabs.** Let the boxes `r n ⊆ ℝᵏ⁺¹` with sides at most `c` be sorted
into classes `cls n`, where a box with a positive first side has its first side at most
`h (cls n)` and the cross section `Fin.tail (r n) = ρ (cls n) n`. Suppose that for every class `j`
the cross sections `ρ j` are packed at the positions `τ j` into the cubes `[0, c]ᵏ` with indices
`bin j < N j`, and that the slab `(j, b)` with `b < N j` and height `h j` lies at the height `z j b`
inside `[0, c]` in the column `col j b ≤ M`, disjointly from the other slabs of its column. Then
the boxes, placed at `Fin.cons (z j (bin j n)) (τ j n)` with `j = cls n`, are packed into the
cubes `[0, c]ᵏ⁺¹` with indices at most `M`. -/
theorem exists_packing_cons_of_slabs {k : ℕ} {r : ℕ → Fin (k + 1) → ℝ} {c M : ℝ} {cls : ℕ → ℕ}
    {h : ℕ → ℝ} {ρ τ : ℕ → ℕ → Fin k → ℝ} {bin : ℕ → ℕ → ℕ} {N : ℕ → ℕ} {col : ℕ → ℕ → ℕ}
    {z : ℕ → ℕ → ℝ} (hM : 0 ≤ M) (hr : ∀ n j, r n j ≤ c)
    (hle : ∀ n, 0 < r n 0 → r n 0 ≤ h (cls n))
    (hρ : ∀ n, 0 < r n 0 → ρ (cls n) n = Fin.tail (r n))
    (hτ : ∀ j n i, 0 ≤ τ j n i ∧ τ j n i + ρ j n i ≤ c)
    (hdisj : ∀ j m n, m ≠ n → bin j m = bin j n →
      Disjoint (box (τ j m) (ρ j m)) (box (τ j n) (ρ j n)))
    (hcol : ∀ j b, (col j b : ℝ) ≤ M) (hbin : ∀ j n, bin j n < N j)
    (hz : ∀ j b, b < N j → 0 ≤ z j b ∧ z j b + h j ≤ c)
    (hzdisj : ∀ j b j' b', b < N j → b' < N j' → (j, b) ≠ (j', b') → col j b = col j' b' →
      Disjoint (Ico (z j b) (z j b + h j)) (Ico (z j' b') (z j' b' + h j'))) :
    ∃ (b : ℕ → ℕ) (t : ℕ → Fin (k + 1) → ℝ), (∀ n, (b n : ℝ) ≤ M) ∧
      (∀ n j, 0 ≤ t n j ∧ t n j + r n j ≤ c) ∧
      ∀ m n, m ≠ n → b m = b n → Disjoint (box (t m) (r m)) (box (t n) (r n)) := by
  refine exists_packing_of_pos 0 hr hM (b := fun n ↦ col (cls n) (bin (cls n) n))
    (p := fun n ↦ Fin.cons (z (cls n) (bin (cls n) n)) (τ (cls n) n)) (fun n _ ↦ hcol _ _)
    (fun n hn ↦ cons_nonneg_and_add_le (hz _ _ (hbin _ _)) (hle n hn)
      fun i ↦ by simpa only [hρ n hn] using hτ (cls n) n i)
    fun m n hmn hm hn he ↦ disjoint_box_cons_of_le (hle m hm) (hle n hn) ?_
  by_cases hq : (cls m, bin (cls m) m) = (cls n, bin (cls n) n)
  · obtain ⟨hc, hb⟩ := Prod.mk_inj.1 hq
    rw [← hρ n hn, ← hρ m hm, hc]
    exact .inr (hdisj (cls n) m n hmn (by rwa [hc] at hb))
  · exact .inl (hzdisj _ _ _ _ (hbin _ _) (hbin _ _) hq he)

/-- The induction step: sort the boxes into dyadic classes by their first side, pack the cross
sections of each class by `ih`, and stack the resulting slabs of height `s 2⁻ʲ` by next fit. -/
theorem cubePacking_succ {k : ℕ} (hk : 1 ≤ k) {s A B : ℝ} (hs : 0 < s) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ih : CubePacking k s A B) : CubePacking (k + 1) s (2 * A / s) (2 * (B + 1)) := by
  intro V hV r hr hsum
  obtain ⟨W, hW0, hWsum, hρvol⟩ := exists_tsum_crossSection_le hk hs (fun n j ↦ (hr n j).1) hsum
  -- pack the cross sections of each dyadic class by induction
  have := fun j ↦ ih (2 ^ (j + 1) / s * W j) (mul_nonneg (by positivity) (hW0 j))
    (crossSection s r j) (crossSection_mem_Icc hs.le hr j) (hρvol j)
  choose binJ τ hbinJ hτ hdisjJ using this
  obtain ⟨N, hbinN, hNle⟩ := exists_lt_and_le_add_one (X := fun j ↦ A * (2 ^ (j + 1) / s * W j) + B)
    (fun j ↦ add_nonneg (mul_nonneg hA (mul_nonneg (by positivity) (hW0 j))) hB) hbinJ
  -- stack the slabs: `N j` slabs of height `s 2⁻ʲ` for the class `j`
  obtain ⟨col, z, hcol, hz, hzdisj⟩ :=
    exists_stack_slabs hs (by positivity) (tsum_layers_le hs hA hB hV hW0 hNle hWsum)
  -- place every box on the slab of its class
  exact exists_packing_cons_of_slabs (cls := fun n ↦ dyadicClass s (r n 0))
    (h := fun j ↦ s * 2⁻¹ ^ j) (by positivity) (fun n j ↦ (hr n j).2.trans (by linarith))
    (fun n hn ↦ le_mul_inv_two_pow_dyadicClass hn (hr n 0).2) (fun n hn ↦ crossSection_of_pos hn)
    hτ hdisjJ (fun j b ↦ le_div_mul_add_of_mul_le hs (hcol j b)) hbinN hz hzdisj

/-- **Packing into cubes.** In every dimension `k ≥ 1` there are `A, B ≥ 0` such that boxes with
sides in `[0, s]` and total volume `≤ V` fit disjointly into cubes `[0, 2s)ᵏ` with indices at most
`A · V + B`. -/
theorem exists_cubePacking (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ CubePacking k s A B := by
  induction k, hk using Nat.le_induction with
  | base => exact ⟨s⁻¹, 0, by positivity, le_rfl, cubePacking_one hs⟩
  | succ k hk ih =>
    obtain ⟨A, B, hA, hB, h⟩ := ih
    exact ⟨_, _, by positivity, by positivity, cubePacking_succ hk hs hA hB h⟩

theorem mem_box_add {k : ℕ} {t r c x : Fin k → ℝ} : x ∈ box (t + c) r ↔ x - c ∈ box t r := by
  simp only [mem_box, Pi.add_apply, Pi.sub_apply, le_sub_iff_add_le, sub_lt_iff_lt_add,
    add_right_comm _ (c _)]

/-- Translating boxes by the same vector preserves disjointness. -/
theorem disjoint_box_add {k : ℕ} {t t' r r' : Fin k → ℝ}
    (h : Disjoint (box t r) (box t' r')) (c : Fin k → ℝ) :
    Disjoint (box (t + c) r) (box (t' + c) r') :=
  Set.disjoint_left.2 fun _ hx hx' ↦ Set.disjoint_left.1 h (mem_box_add.1 hx) (mem_box_add.1 hx')

/-- A box `[t, t + r)` inside `[0, a]ᵏ` translated by `a b` along the axis `j₀`, with
`0 ≤ b ≤ M`, lies in `[0, a (M + 1)]ᵏ`. -/
theorem add_single_mul_nonneg_and_add_le {k : ℕ} {t r : Fin k → ℝ} {a b M : ℝ}
    (ht : ∀ j, 0 ≤ t j ∧ t j + r j ≤ a) (ha : 0 ≤ a) (hb : 0 ≤ b) (hbM : b ≤ M) {j₀ : Fin k}
    (j : Fin k) :
    0 ≤ (t + Pi.single j₀ (a * b) : Fin k → ℝ) j ∧
      (t + Pi.single j₀ (a * b) : Fin k → ℝ) j + r j ≤ a * (M + 1) := by
  have h1 := ht j
  have h2 : a * b ≤ a * M := mul_le_mul_of_nonneg_left hbM ha
  simp only [Pi.add_apply]
  by_cases hj : j = j₀
  · subst hj
    simp only [Pi.single_eq_same]
    exact ⟨by have := h1.1; positivity, by nlinarith⟩
  · simp only [Pi.single_eq_of_ne hj, add_zero]
    exact ⟨h1.1, by nlinarith⟩

/-- Boxes inside `[0, a]` along the axis `j₀`, translated by `a b` and `a b'` along `j₀` with
distinct natural numbers `b ≠ b'`, are disjoint. -/
theorem disjoint_box_add_single_of_ne {k : ℕ} {t t' r r' : Fin k → ℝ} {a : ℝ} (j₀ : Fin k)
    {b b' : ℕ} (hbb : b ≠ b') (ht : 0 ≤ t j₀ ∧ t j₀ + r j₀ ≤ a)
    (ht' : 0 ≤ t' j₀ ∧ t' j₀ + r' j₀ ≤ a) :
    Disjoint (box (t + Pi.single j₀ (a * b)) r) (box (t' + Pi.single j₀ (a * b')) r') := by
  refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
  rw [mem_box_add] at hx hx'
  have e1 := mem_box.1 hx j₀
  have e2 := mem_box.1 hx' j₀
  simp only [Pi.sub_apply, Pi.single_eq_same] at e1 e2
  have ha : 0 ≤ a := by linarith [ht.1, ht.2, e1.1, e1.2]
  rcases lt_or_gt_of_ne hbb with hlt | hlt
  · have : (b : ℝ) + 1 ≤ b' := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left this ha]
  · have : (b' : ℝ) + 1 ≤ b := by exact_mod_cast hlt
    nlinarith [mul_le_mul_of_nonneg_left this ha]

/-- **Packing into one cube.** In every dimension `k ≥ 1`, for `s > 0` and `V ≥ 0` there is `c`
such that every sequence of boxes with sides in `[0, s]` and total volume `≤ V` can be translated
into the cube `[0, c]ᵏ` with pairwise disjoint (half-open) images. -/
theorem exists_cube (k : ℕ) (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) {V : ℝ} (hV : 0 ≤ V) :
    ∃ c : ℝ, ∀ r : ℕ → Fin k → ℝ, (∀ n j, 0 ≤ r n j ∧ r n j ≤ s) →
      ∑' n, ENNReal.ofReal (∏ j, r n j) ≤ ENNReal.ofReal V →
      ∃ t : ℕ → Fin k → ℝ, (∀ n j, 0 ≤ t n j ∧ t n j + r n j ≤ c) ∧
        Pairwise fun m n ↦ Disjoint (box (t m) (r m)) (box (t n) (r n)) := by
  obtain ⟨A, B, hA, hB, h⟩ := exists_cubePacking k hk hs
  refine ⟨2 * s * (A * V + B + 1), fun r hr hsum ↦ ?_⟩
  obtain ⟨bin, t, hbin, ht, hdisj⟩ := h V hV r hr hsum
  set j₀ : Fin k := ⟨0, hk⟩
  refine ⟨fun n ↦ t n + Pi.single j₀ (2 * s * bin n), fun n j ↦ ?_, fun m n hmn ↦ ?_⟩
  · exact add_single_mul_nonneg_and_add_le (ht n) (by positivity) (Nat.cast_nonneg _) (hbin n) j
  · by_cases hb : bin m = bin n
    · dsimp only; rw [hb]; exact disjoint_box_add (hdisj m n hmn hb) _
    · exact disjoint_box_add_single_of_ne j₀ hb (ht m j₀) (ht n j₀)

end BoxPacking
