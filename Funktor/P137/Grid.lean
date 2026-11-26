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
import Funktor.P137.TwoSegments
import FormalConjecturesForMathlib.Topology.MetricSpace.DisjointOpenCover
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Floor

/-!
# The density step for Scottish Book 137 (square case)

Grid squares `gridSquare N s = [s.1/N, (s.1+1)/N] × [s.2/N, (s.2+1)/N]` cover the unit square;
distinct grid squares meet only in boundary points (`eq_of_mem_interior_gridSquare`). In every
grid square, two disjoint segments (`Funktor.P137.exists_disjoint_segments`) through a minimum
and a maximum point of `F` cover the image of the square, each meeting the boundary of the square
at most in its endpoint (`exists_pieces_gridSquare`). For a compact `A` in the unit square, the
pieces of the squares meeting `A` form a set `B` at Hausdorff distance at most `1 / N` from `A`,
with `F '' B` containing the image of the unit square; two distinct pieces meet at most in their
common endpoint, so "meets" is transitive and `Metric.exists_open_cover_of_inter_trans` gives the
disjoint open cover (`exists_dense_step`). This is the density step of the proof of Theorem 7.2 of
J. L. Kelley, *Hyperspaces of a continuum*, Trans. Amer. Math. Soc. 52 (1942), 22–36, written out
with our own segments.
-/

open Set Metric

namespace Funktor.P137

/-- The closed grid square `[s.1/N, (s.1+1)/N] × [s.2/N, (s.2+1)/N]`. -/
def gridSquare (N : ℕ) (s : ℕ × ℕ) : Set (ℝ × ℝ) :=
  Icc ((s.1 : ℝ) / N) ((s.1 + 1) / N) ×ˢ Icc ((s.2 : ℝ) / N) ((s.2 + 1) / N)

/-- Grid squares are convex. -/
lemma convex_gridSquare (N : ℕ) (s : ℕ × ℕ) : Convex ℝ (gridSquare N s) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- Grid squares are compact. -/
lemma isCompact_gridSquare (N : ℕ) (s : ℕ × ℕ) : IsCompact (gridSquare N s) :=
  isCompact_Icc.prod isCompact_Icc

/-- The interior of a grid square is the product of the open intervals. -/
lemma interior_gridSquare (N : ℕ) (s : ℕ × ℕ) :
    interior (gridSquare N s) =
      Ioo ((s.1 : ℝ) / N) ((s.1 + 1) / N) ×ˢ Ioo ((s.2 : ℝ) / N) ((s.2 + 1) / N) := by
  rw [gridSquare, interior_prod_eq, interior_Icc, interior_Icc]

/-- The center of a grid square lies in its interior. -/
lemma center_mem_interior_gridSquare {N : ℕ} (hN : 0 < N) (s : ℕ × ℕ) :
    (((s.1 : ℝ) + 1 / 2) / N, ((s.2 : ℝ) + 1 / 2) / N) ∈ interior (gridSquare N s) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [interior_gridSquare]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> apply div_lt_div_of_pos_right _ hN' <;> linarith

/-- Two points of a grid square of side `1 / N` are at distance at most `1 / N` (sup metric). -/
lemma dist_le_of_mem_gridSquare {N : ℕ} {s : ℕ × ℕ} {x y : ℝ × ℝ} (hx : x ∈ gridSquare N s)
    (hy : y ∈ gridSquare N s) : dist x y ≤ 1 / N := by
  obtain ⟨⟨hx1, hx2⟩, hx3, hx4⟩ := hx
  obtain ⟨⟨hy1, hy2⟩, hy3, hy4⟩ := hy
  have e : ((s.1 : ℝ) + 1) / N - s.1 / N = 1 / N := by ring
  have e' : ((s.2 : ℝ) + 1) / N - s.2 / N = 1 / N := by ring
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_le_iff, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

/-- A point of a grid square of index `s'` in the interior of the square of index `s` forces
`s = s'`. -/
lemma eq_of_mem_interior_gridSquare {N : ℕ} (hN : 0 < N) {s s' : ℕ × ℕ} {x : ℝ × ℝ}
    (hx : x ∈ interior (gridSquare N s)) (hx' : x ∈ gridSquare N s') : s = s' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [interior_gridSquare] at hx
  obtain ⟨⟨a1, a2⟩, a3, a4⟩ := hx
  obtain ⟨⟨b1, b2⟩, b3, b4⟩ := hx'
  have k (a b : ℕ) (u : ℝ) (h1 : (a : ℝ) / N < u) (h2 : u ≤ ((b : ℝ) + 1) / N) : a ≤ b := by
    have := (div_lt_div_iff_of_pos_right hN').1 (h1.trans_le h2)
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  have k' (a b : ℕ) (u : ℝ) (h1 : (a : ℝ) / N ≤ u) (h2 : u < ((b : ℝ) + 1) / N) : a ≤ b := by
    have := (div_lt_div_iff_of_pos_right hN').1 (h1.trans_lt h2)
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  exact Prod.ext (le_antisymm (k _ _ _ a1 b2) (k' _ _ _ b1 a2))
    (le_antisymm (k _ _ _ a3 b4) (k' _ _ _ b3 a4))

/-- Every point of `[0, 1]` lies in some interval `[i / N, (i + 1) / N]` with `i < N`. -/
lemma exists_index_mem_Icc {N : ℕ} (hN : 0 < N) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ i < N, x ∈ Icc ((i : ℝ) / N) ((i + 1) / N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  by_cases h : ⌊N * x⌋₊ < N
  · refine ⟨⌊N * x⌋₊, h, ?_, ?_⟩
    · rw [div_le_iff₀ hN', mul_comm]
      exact Nat.floor_le (by nlinarith [hx.1])
    · rw [le_div_iff₀ hN', mul_comm]
      exact (Nat.lt_floor_add_one _).le
  · refine ⟨N - 1, Nat.sub_lt hN one_pos, ?_, ?_⟩
    · rw [div_le_iff₀ hN']
      have : (N : ℝ) ≤ N * x + 1 := by
        have := Nat.floor_le (show 0 ≤ (N : ℝ) * x by nlinarith [hx.1])
        have h' : (N : ℝ) ≤ ⌊N * x⌋₊ := by exact_mod_cast not_lt.1 h
        linarith
      rw [Nat.cast_sub (by omega)]
      push_cast
      nlinarith
    · rw [le_div_iff₀ hN', Nat.cast_sub (by omega)]
      push_cast
      nlinarith [hx.2]

/-- The unit square is covered by the grid squares of index `< N`. -/
lemma exists_gridSquare_mem {N : ℕ} (hN : 0 < N) {x : ℝ × ℝ}
    (hx : x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    ∃ s : ℕ × ℕ, s.1 < N ∧ s.2 < N ∧ x ∈ gridSquare N s := by
  obtain ⟨i, hi, hxi⟩ := exists_index_mem_Icc hN hx.1
  obtain ⟨j, hj, hxj⟩ := exists_index_mem_Icc hN hx.2
  exact ⟨(i, j), hi, hj, hxi, hxj⟩

/-- Grid squares of index `< N` lie in the unit square. -/
lemma gridSquare_subset {N : ℕ} (hN : 0 < N) {s : ℕ × ℕ} (h1 : s.1 < N) (h2 : s.2 < N) :
    gridSquare N s ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1' : (s.1 : ℝ) + 1 ≤ N := by exact_mod_cast h1
  have h2' : (s.2 : ℝ) + 1 ≤ N := by exact_mod_cast h2
  rintro x ⟨⟨a1, a2⟩, a3, a4⟩
  refine ⟨⟨(by positivity : (0 : ℝ) ≤ s.1 / N).trans a1, a2.trans ?_⟩,
    (by positivity : (0 : ℝ) ≤ s.2 / N).trans a3, a4.trans ?_⟩ <;>
  rwa [div_le_one hN']

/-- Two disjoint pieces in a grid square whose images cover the image of the square. -/
lemma exists_pieces_gridSquare {F : ℝ × ℝ → ℝ} (hF : Continuous F) {N : ℕ} (hN : 0 < N)
    (s : ℕ × ℕ) :
    ∃ (P : Bool → Set (ℝ × ℝ)) (e : Bool → ℝ × ℝ), (∀ b, IsCompact (P b)) ∧
      (∀ b, P b ⊆ gridSquare N s) ∧ (∀ b, e b ∈ P b) ∧
      (∀ b, P b \ {e b} ⊆ interior (gridSquare N s)) ∧
      Disjoint (P true) (P false) ∧ F '' gridSquare N s ⊆ F '' P true ∪ F '' P false := by
  set S := gridSquare N s
  have hc := center_mem_interior_gridSquare hN s
  have hne : S.Nonempty := ⟨_, interior_subset hc⟩
  obtain ⟨a, haS, ha⟩ := (isCompact_gridSquare N s).exists_isMinOn hne hF.continuousOn
  obtain ⟨d, hdS, hd⟩ := (isCompact_gridSquare N s).exists_isMaxOn hne hF.continuousOn
  obtain ⟨d', hd'S, had', hbound⟩ : ∃ d' ∈ S, a ≠ d' ∧ ∀ y ∈ S, F a ≤ F y ∧ F y ≤ F d' := by
    by_cases had : a = d
    · subst had
      have hcorner : ((s.1 : ℝ) / N, (s.2 : ℝ) / N) ∈ S := by
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        refine ⟨⟨le_rfl, ?_⟩, le_rfl, ?_⟩ <;> apply div_le_div_of_nonneg_right _ hN'.le <;> linarith
      have hcc : (((s.1 : ℝ) + 1 / 2) / N, ((s.2 : ℝ) + 1 / 2) / N) ≠
          ((s.1 : ℝ) / N, (s.2 : ℝ) / N) := by
        have hN' : (0 : ℝ) < N := by exact_mod_cast hN
        intro h
        have := congrArg Prod.fst h
        simp only at this
        rw [div_left_inj' hN'.ne'] at this
        linarith
      by_cases hac : a = (((s.1 : ℝ) + 1 / 2) / N, ((s.2 : ℝ) + 1 / 2) / N)
      · refine ⟨_, hcorner, fun h ↦ hcc (hac ▸ h), fun y hy ↦ ⟨ha hy, (hd hy).trans (ha hcorner)⟩⟩
      · exact ⟨_, interior_subset hc, hac,
          fun y hy ↦ ⟨ha hy, (hd hy).trans (ha (interior_subset hc))⟩⟩
    · exact ⟨d, hdS, had, fun y hy ↦ ⟨ha hy, hd hy⟩⟩
  obtain ⟨P₁, P₂, hc₁, hc₂, hk₁, hk₂, hdisj, hs₁, hs₂, ha₁, hd₂, hi₁, hi₂, x₁, hx₁, x₂, hx₂, hx⟩ :=
    exists_disjoint_segments (convex_gridSquare N s) hc F haS hd'S had'
  refine ⟨fun b ↦ if b then P₁ else P₂, fun b ↦ if b then a else d', fun b ↦ ?_, fun b ↦ ?_,
    fun b ↦ ?_, fun b ↦ ?_, hdisj, ?_⟩
  · cases b <;> simpa
  · cases b <;> simpa
  · cases b <;> simpa
  · cases b
    · exact hi₂
    · exact hi₁
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hbound y hy
    simp only [if_true, Bool.false_eq_true, if_false]
    rcases le_or_gt (F y) (F x₁) with h | h
    · exact Or.inl (hk₁.isPreconnected.intermediate_value ha₁ hx₁ hF.continuousOn ⟨h1, h⟩)
    · exact Or.inr (hk₂.isPreconnected.intermediate_value hx₂ hd₂ hF.continuousOn
        ⟨hx.trans h.le, h2⟩)

/-- **Density step** (Kelley, proof of Theorem 7.2). A nonempty set `A` in the unit square `Q`
with `F '' Q ⊆ F '' A` is approximated in the Hausdorff distance by a compact `B ⊆ Q` with the
same property, covered by finitely many open sets, any two points of each at distance less than
`ε`, any two of the open sets equal or disjoint. -/
theorem exists_dense_step {F : ℝ × ℝ → ℝ} (hF : Continuous F) {A : Set (ℝ × ℝ)}
    (hAne : A.Nonempty) (hAQ : A ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)
    (hFA : F '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ F '' A) {ε : ℝ} (hε : 0 < ε) :
    ∃ B ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, IsCompact B ∧ B.Nonempty ∧
      F '' (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ⊆ F '' B ∧ hausdorffDist A B < ε ∧
      ∃ (ι : Type) (_ : Finite ι) (U : ι → Set (ℝ × ℝ)), (∀ i, IsOpen (U i)) ∧ B ⊆ ⋃ i, U i ∧
        (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧ ∀ i j, U i = U j ∨ Disjoint (U i) (U j) := by
  obtain ⟨N, hN4⟩ := exists_nat_gt (4 / ε)
  have hN' : (0 : ℝ) < N := lt_trans (by positivity) hN4
  have hN : 0 < N := by exact_mod_cast hN'
  have h4 : 4 / (N : ℝ) < ε := by rw [div_lt_iff₀ hN']; rwa [div_lt_iff₀ hε, mul_comm] at hN4
  have h1 : 1 / (N : ℝ) < ε := lt_of_le_of_lt (by gcongr; norm_num) h4
  set T : Set (ℕ × ℕ) := {s | s.1 < N ∧ s.2 < N ∧ (gridSquare N s ∩ A).Nonempty} with hT
  have hTf : T.Finite := ((Set.finite_Iio N).prod (Set.finite_Iio N)).subset fun s hs ↦
    ⟨hs.1, hs.2.1⟩
  have : Finite T := hTf.to_subtype
  choose P e hPc hPS heP hPi hPd hPF using fun s ↦ exists_pieces_gridSquare hF hN s
  let K : T × Bool → Set (ℝ × ℝ) := fun p ↦ P p.1 p.2
  have hK : ∀ p, K p ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun p ↦
    (hPS _ _).trans (gridSquare_subset hN p.1.2.1 p.1.2.2.1)
  -- two distinct pieces meet only in the endpoint of each
  have key : ∀ p q : T × Bool, p ≠ q → ∀ x ∈ K p, x ∈ K q → x = e q.1 q.2 := by
    rintro ⟨s, b⟩ ⟨s', b'⟩ hpq x hxp hxq
    by_cases hss : s = s'
    · subst hss
      have hbb : b ≠ b' := fun h ↦ hpq (by rw [h])
      exfalso
      cases b <;> cases b'
      · exact hbb rfl
      · exact Set.disjoint_left.1 (hPd s) hxq hxp
      · exact Set.disjoint_left.1 (hPd s) hxp hxq
      · exact hbb rfl
    · by_contra hx
      exact hss (Subtype.ext
        (eq_of_mem_interior_gridSquare hN (hPi _ _ ⟨hxq, hx⟩) (hPS _ _ hxp))).symm
  have htrans : ∀ i j l, (K i ∩ K j).Nonempty → (K j ∩ K l).Nonempty → (K i ∩ K l).Nonempty := by
    intro i j l hij hjl
    by_cases h1 : i = j
    · subst h1; exact hjl
    by_cases h2 : j = l
    · subst h2; exact hij
    obtain ⟨x, hxi, hxj⟩ := hij
    obtain ⟨y, hyj, hyl⟩ := hjl
    have hx := key i j h1 x hxi hxj
    have hy := key l j (Ne.symm h2) y hyl hyj
    exact ⟨x, hxi, hx.trans hy.symm ▸ hyl⟩
  obtain ⟨U, hUo, hKU, hUd, hUe⟩ := Metric.exists_open_cover_of_inter_trans (fun p ↦ hPc _ _)
    (one_div_pos.2 hN') (fun p x hx y hy ↦ dist_le_of_mem_gridSquare (hPS _ _ hx) (hPS _ _ hy))
    htrans
  obtain ⟨a₀, ha₀⟩ := hAne
  obtain ⟨s₀, hs₀1, hs₀2, ha₀s⟩ := exists_gridSquare_mem hN (hAQ ha₀)
  have hs₀ : s₀ ∈ T := ⟨hs₀1, hs₀2, a₀, ha₀s, ha₀⟩
  refine ⟨⋃ p, K p, iUnion_subset hK, isCompact_iUnion fun p ↦ hPc _ _,
    ⟨e s₀ true, mem_iUnion.2 ⟨(⟨s₀, hs₀⟩, true), heP _ _⟩⟩, ?_, ?_, T × Bool, inferInstance, U,
    hUo, iUnion_mono hKU, fun i x hx y hy ↦ (hUd i x hx y hy).trans (by rwa [mul_one_div]), hUe⟩
  · intro t ht
    obtain ⟨x, hxA, rfl⟩ := hFA ht
    obtain ⟨s, hs1, hs2, hxs⟩ := exists_gridSquare_mem hN (hAQ hxA)
    have hsT : s ∈ T := ⟨hs1, hs2, x, hxs, hxA⟩
    rcases hPF s ⟨x, hxs, rfl⟩ with ⟨y, hy, hyx⟩ | ⟨y, hy, hyx⟩
    · exact ⟨y, mem_iUnion.2 ⟨(⟨s, hsT⟩, true), hy⟩, hyx⟩
    · exact ⟨y, mem_iUnion.2 ⟨(⟨s, hsT⟩, false), hy⟩, hyx⟩
  · refine lt_of_le_of_lt (hausdorffDist_le_of_mem_dist (one_div_pos.2 hN').le ?_ ?_) h1
    · intro x hxA
      obtain ⟨s, hs1, hs2, hxs⟩ := exists_gridSquare_mem hN (hAQ hxA)
      have hsT : s ∈ T := ⟨hs1, hs2, x, hxs, hxA⟩
      exact ⟨e s true, mem_iUnion.2 ⟨(⟨s, hsT⟩, true), heP _ _⟩,
        dist_le_of_mem_gridSquare hxs (hPS _ _ (heP _ _))⟩
    · intro x hx
      obtain ⟨⟨⟨s, hsT⟩, b⟩, hxK⟩ := mem_iUnion.1 hx
      obtain ⟨y, hys, hyA⟩ := hsT.2.2
      exact ⟨y, hyA, dist_le_of_mem_gridSquare (hPS _ _ hxK) hys⟩

end Funktor.P137
