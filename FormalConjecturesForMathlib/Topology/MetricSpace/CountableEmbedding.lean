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

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.Perfect

/-!
# Countable sets of reals embed in every nonempty set without isolated points

A classical fact behind Sierpiński's characterisation of the rationals: a nonempty metric space
without isolated points contains a homeomorphic copy of every countable metric space. We prove it
for countable sets of reals as the source.

## Main statement

* `Set.Countable.exists_isEmbedding_of_preperfect`: if `X` is a countable set of reals and `D` is a
  nonempty preperfect subset of a metric space `Y`, there is a topological embedding of `X` in `Y`
  with values in `D`.

## Proof

Choose a dense sequence of cut points `c 0, c 1, …` outside `X`. Two points of `X` *agree to level
`n`* if they lie on the same side of the first `n` cut points; the classes of this relation are
open, there are finitely many of them at each level, and the classes of a point form a basis of
its neighbourhoods. Fix an injection of `X` in `ℕ`; the *designated point* of a class is its point
of least index. By recursion on `n` we choose a map `F n : X → D`, constant on the classes of level
`n` and injective on the set of classes, and a radius `r n`, such that the balls of radius `r n`
around the values of `F n` are disjoint and nested. When a class splits, the half containing the
designated point keeps its value and the other half gets a new point of `D` close to the old one.
Every point is eventually the designated point of its class, so `F n x` is eventually constant, and
the eventual value defines the embedding: it lies within `r n` of `F n x`
(`Real.CountableEmbedding.dist_apx_lt_rad`), and two points agree to level `n` exactly when the
eventual value at one of them lies within `r n` of `F n` at the other
(`Real.CountableEmbedding.agree_iff_dist_apx_lt`).

The radius of the next level exists because the maps of two consecutive levels take finitely many
pairs of values (`Real.CountableEmbedding.finite_range_apx_succ_prod`), and a finite range gives a
positive lower bound on the distances between distinct values
(`Real.CountableEmbedding.exists_pos_le_dist_of_finite_range`) and on positive functions
(`Real.CountableEmbedding.exists_pos_le_of_finite_range`); together these give a valid radius
(`Real.CountableEmbedding.exists_radSpec_of_finite_range`).
-/

@[expose] public section

open Set Filter Topology

namespace Real.CountableEmbedding

variable {X : Set ℝ} {Y : Type*} [MetricSpace Y]

/-- A finite set of positive reals is bounded below by a positive number. -/
theorem exists_pos_le_of_finite {S : Set ℝ} (hS : S.Finite) (hpos : ∀ s ∈ S, 0 < s) :
    ∃ ε > 0, ∀ s ∈ S, ε ≤ s := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, by simp⟩
  · obtain ⟨a, ha, hmin⟩ := Set.exists_min_image S id hS hne
    exact ⟨a, hpos a ha, fun s hs ↦ hmin s hs⟩

/-- A positive real function with finite range is bounded below by a positive number. -/
theorem exists_pos_le_of_finite_range {α : Type*} {f : α → ℝ} (hf : (range f).Finite)
    (hpos : ∀ a, 0 < f a) : ∃ ε > 0, ∀ a, ε ≤ f a := by
  obtain ⟨ε, hε, h⟩ := exists_pos_le_of_finite hf (by rintro _ ⟨a, rfl⟩; exact hpos a)
  exact ⟨ε, hε, fun a ↦ h _ ⟨a, rfl⟩⟩

/-- The distinct values of a map with finite range to a metric space are at distance at least
some positive number from each other. -/
theorem exists_pos_le_dist_of_finite_range {α : Type*} {G : α → Y} (hG : (range G).Finite) :
    ∃ ε > 0, ∀ a a', G a ≠ G a' → ε ≤ dist (G a) (G a') := by
  have hS : ((fun p : Y × Y ↦ dist p.1 p.2) '' (range G ×ˢ range G) ∩ {t | 0 < t}).Finite :=
    ((hG.prod hG).image _).subset inter_subset_left
  obtain ⟨ε, hε, h⟩ := exists_pos_le_of_finite hS fun _ hs ↦ hs.2
  exact ⟨ε, hε, fun a a' hne ↦
    h _ ⟨⟨(G a, G a'), ⟨mem_range_self a, mem_range_self a'⟩, rfl⟩, dist_pos.mpr hne⟩⟩

/-- A map which factors through a finite type has finite range. -/
theorem finite_range_of_factor {α β γ : Type*} [Finite γ] (G : α → β) (p : α → γ)
    (h : ∀ a a', p a = p a' → G a = G a') : (Set.range G).Finite := by
  have hf : ∀ b : Set.range G, ∃ a, G a = b.1 := fun b ↦ b.2
  choose a ha using hf
  have hinj : Function.Injective (fun b : Set.range G ↦ p (a b)) := by
    intro b b' hbb'
    apply Subtype.ext
    rw [← ha b, ← ha b']
    exact h _ _ hbb'
  exact Set.finite_coe_iff.mp (Finite.of_injective _ hinj)

/-- `x` and `x'` lie on the same side of each of the first `n` cut points. -/
def Agree (c : ℕ → ℝ) (n : ℕ) (x x' : ℝ) : Prop := ∀ i < n, (c i < x ↔ c i < x')

theorem Agree.refl (c : ℕ → ℝ) (n : ℕ) (x : ℝ) : Agree c n x x := fun _ _ ↦ Iff.rfl

theorem Agree.symm {c : ℕ → ℝ} {n : ℕ} {x x' : ℝ} (h : Agree c n x x') : Agree c n x' x :=
  fun i hi ↦ (h i hi).symm

theorem Agree.trans {c : ℕ → ℝ} {n : ℕ} {x x' x'' : ℝ} (h : Agree c n x x')
    (h' : Agree c n x' x'') : Agree c n x x'' := fun i hi ↦ (h i hi).trans (h' i hi)

theorem Agree.mono {c : ℕ → ℝ} {m n : ℕ} {x x' : ℝ} (h : Agree c n x x') (hm : m ≤ n) :
    Agree c m x x' := fun i hi ↦ h i (hi.trans_le hm)

theorem agree_succ {c : ℕ → ℝ} {n : ℕ} {x x' : ℝ} :
    Agree c (n + 1) x x' ↔ Agree c n x x' ∧ (c n < x ↔ c n < x') := by
  constructor
  · exact fun h ↦ ⟨h.mono (Nat.le_succ n), h n (Nat.lt_succ_self n)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
    · exact h1 i h
    · exact h2

/-- The point of least index among the points of `X` agreeing with `x` to level `n`. -/
noncomputable def desig (c : ℕ → ℝ) (ι : X → ℕ) (n : ℕ) (x : X) : X :=
  Function.argminOn ι {x' : X | Agree c n x' x} ⟨x, Agree.refl c n x⟩

theorem desig_agree (c : ℕ → ℝ) (ι : X → ℕ) (n : ℕ) (x : X) : Agree c n (desig c ι n x) x :=
  Function.argminOn_mem ι {x' : X | Agree c n x' x} ⟨x, Agree.refl c n x⟩

theorem desig_le {c : ℕ → ℝ} (ι : X → ℕ) {n : ℕ} {x x' : X} (h : Agree c n x' x) :
    ι (desig c ι n x) ≤ ι x' :=
  Function.argminOn_le ι {x' : X | Agree c n x' x} h

theorem desig_congr {c : ℕ → ℝ} (ι : X → ℕ) {n : ℕ} {x x' : X} (h : Agree c n x x') :
    desig c ι n x = desig c ι n x' := by
  have hs : {y : X | Agree c n y x} = {y : X | Agree c n y x'} := by
    ext y
    exact ⟨fun hy ↦ hy.trans h, fun hy ↦ hy.trans h.symm⟩
  simp only [desig, hs]

/-- Every point is eventually the designated point of its class. -/
theorem exists_desig_eq {c : ℕ → ℝ} {ι : X → ℕ} (hι : Function.Injective ι)
    (hsep : ∀ x x' : X, x ≠ x' → ∃ n, ¬ (c n < (x : ℝ) ↔ c n < (x' : ℝ))) (x : X) :
    ∃ N, ∀ n, N ≤ n → desig c ι n x = x := by
  have hfin : {x' : X | ι x' < ι x}.Finite := (Set.finite_lt_nat (ι x)).preimage hι.injOn
  choose! s hs using fun (x' : X) (h : x' ≠ x) ↦ hsep x' x h
  obtain ⟨N, hN⟩ := (hfin.image s).bddAbove
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  by_contra hne
  have hle : ι (desig c ι n x) ≤ ι x := desig_le ι (Agree.refl c n x)
  have hlt : ι (desig c ι n x) < ι x := lt_of_le_of_ne hle fun h ↦ hne (hι h)
  have hsN : s (desig c ι n x) ≤ N := hN ⟨_, hlt, rfl⟩
  exact hs _ hne (desig_agree c ι n x (s _) (by omega))

/-- Two different reals lie on different sides of some term of a dense sequence. -/
theorem exists_not_iff_of_ne {c : ℕ → ℝ} (hdense : ∀ a b : ℝ, a < b → ∃ n, a < c n ∧ c n < b)
    {x x' : ℝ} (hne : x ≠ x') : ∃ n, ¬ (c n < x ↔ c n < x') := by
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨n, h1, h2⟩ := hdense _ _ hlt
    exact ⟨n, fun h ↦ absurd (h.mpr h2) (not_lt.mpr h1.le)⟩
  · obtain ⟨n, h1, h2⟩ := hdense _ _ hlt
    exact ⟨n, fun h ↦ absurd (h.mp h2) (not_lt.mpr h1.le)⟩

/-- If no cut point lies in `X`, the points of `X` agreeing with `x` to level `n` form an open
set. -/
theorem isOpen_setOf_agree {c : ℕ → ℝ} (hcX : ∀ n, c n ∉ X) (n : ℕ) (x : ℝ) :
    IsOpen {x' : X | Agree c n x x'} := by
  have hset : {x' : X | Agree c n x x'} =
      ⋂ i ∈ Finset.range n, {x' : X | c i < x ↔ c i < (x' : ℝ)} := by
    ext x'
    simp [Agree]
  rw [hset]
  refine isOpen_biInter_finset fun i _ ↦ ?_
  by_cases hi : c i < x
  · have hs : {x' : X | c i < x ↔ c i < (x' : ℝ)} = Subtype.val ⁻¹' Ioi (c i) := by
      ext x'
      simp [hi]
    rw [hs]
    exact isOpen_Ioi.preimage continuous_subtype_val
  · have hs : {x' : X | c i < x ↔ c i < (x' : ℝ)} = Subtype.val ⁻¹' Iio (c i) := by
      ext x'
      simp only [Set.mem_ofPred_eq, mem_preimage, mem_Iio, hi, false_iff, not_lt]
      exact ⟨fun h ↦ lt_of_le_of_ne h fun h' ↦ hcX i (h' ▸ x'.2), le_of_lt⟩
    rw [hs]
    exact isOpen_Iio.preimage continuous_subtype_val

/-- For a dense sequence of cut points, the classes of `x` form a basis of its neighbourhoods. -/
theorem exists_setOf_agree_subset {c : ℕ → ℝ}
    (hdense : ∀ a b : ℝ, a < b → ∃ n, a < c n ∧ c n < b) {x : X} {U : Set X} (hU : U ∈ 𝓝 x) :
    ∃ n, {x' : X | Agree c n x x'} ⊆ U := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨i, hi1, hi2⟩ := hdense (x - ε) x (by linarith)
  obtain ⟨j, hj1, hj2⟩ := hdense x (x + ε) (by linarith)
  refine ⟨max i j + 1, fun x' hx' ↦ hball ?_⟩
  have h1 : c i < (x' : ℝ) :=
    (hx' i (lt_of_le_of_lt (le_max_left i j) (Nat.lt_succ_self _))).mp hi2
  have h2 : ¬ c j < (x' : ℝ) := fun h ↦ absurd
    ((hx' j (lt_of_le_of_lt (le_max_right i j) (Nat.lt_succ_self _))).mpr h) (not_lt.mpr hj1.le)
  rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, abs_lt]
  constructor <;> linarith [not_lt.mp h2]

open Classical in
/-- A point of `D` different from `y` at distance less than `r` from `y` (if there is one). -/
noncomputable def step (D : Set Y) (r : ℝ) (y : Y) : Y :=
  if h : ∃ z ∈ D, z ≠ y ∧ dist z y < r then h.choose else y

theorem step_spec {D : Set Y} (hD : Preperfect D) {r : ℝ} (hr : 0 < r) {y : Y} (hy : y ∈ D) :
    step D r y ∈ D ∧ step D r y ≠ y ∧ dist (step D r y) y < r := by
  have h : ∃ z ∈ D, z ≠ y ∧ dist z y < r := by
    obtain ⟨z, ⟨hz1, hz2⟩, hz3⟩ := preperfect_iff_nhds.mp hD y hy _ (Metric.ball_mem_nhds y hr)
    exact ⟨z, hz2, hz3, hz1⟩
  rw [step, dif_pos h]
  exact h.choose_spec

/-- The conditions on the radius `ρ` of the next level: the balls of radius `ρ` around the values
of the new map `F'` are disjoint and contained in the balls of radius `r` around the values of the
old map `F`. -/
def RadSpec (F' F : X → Y) (r ρ : ℝ) : Prop :=
  0 < ρ ∧ ρ ≤ r / 2 ∧ (∀ x x', F' x ≠ F' x' → 2 * ρ ≤ dist (F' x) (F' x')) ∧
    ∀ x, dist (F' x) (F x) + ρ ≤ r

/-- If the pairs of values of `F'` and `F` take finitely many values and `F'` stays within `r` of
`F`, then some radius satisfies the conditions `RadSpec F' F r`. -/
theorem exists_radSpec_of_finite_range {F' F : X → Y} {r : ℝ}
    (hfin : (range fun x ↦ (F' x, F x)).Finite) (hr : 0 < r) (hlt : ∀ x, dist (F' x) (F x) < r) :
    ∃ ρ, RadSpec F' F r ρ := by
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_le_dist_of_finite_range (G := F')
    ((hfin.image Prod.fst).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩))
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_le_of_finite_range (f := fun x ↦ r - dist (F' x) (F x))
    ((hfin.image fun p ↦ r - dist p.1 p.2).subset (by rintro _ ⟨x, rfl⟩; exact ⟨_, ⟨x, rfl⟩, rfl⟩))
    fun x ↦ sub_pos.mpr (hlt x)
  refine ⟨min (r / 2) (min (ε₁ / 2) ε₂), lt_min (half_pos hr) (lt_min (half_pos hε₁) hε₂),
    min_le_left _ _, fun x x' hne ↦ ?_, fun x ↦ ?_⟩
  · have hm : min (r / 2) (min (ε₁ / 2) ε₂) ≤ ε₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [h1 x x' hne]
  · have hm : min (r / 2) (min (ε₁ / 2) ε₂) ≤ ε₂ := (min_le_right _ _).trans (min_le_right _ _)
    linarith [h2 x]

open Classical in
/-- The approximating maps and radii, by recursion on the level. -/
noncomputable def approx (c : ℕ → ℝ) (ι : X → ℕ) (D : Set Y) (y₀ : Y) : ℕ → (X → Y) × ℝ
  | 0 => (fun _ ↦ y₀, 1)
  | n + 1 =>
    let F' : X → Y := fun x ↦
      if (c n < (x : ℝ) ↔ c n < (desig c ι n x : ℝ)) then (approx c ι D y₀ n).1 x
      else step D (approx c ι D y₀ n).2 ((approx c ι D y₀ n).1 x)
    (F', if h : ∃ ρ, RadSpec F' (approx c ι D y₀ n).1 (approx c ι D y₀ n).2 ρ then h.choose
      else (approx c ι D y₀ n).2 / 2)

section construction

variable (c : ℕ → ℝ) (ι : X → ℕ) (D : Set Y) (y₀ : Y)

/-- The approximating map of level `n`. -/
noncomputable def apx (n : ℕ) (x : X) : Y := (approx c ι D y₀ n).1 x

/-- The radius of level `n`. -/
noncomputable def rad (n : ℕ) : ℝ := (approx c ι D y₀ n).2

local notation "F" => apx c ι D y₀
local notation "r" => rad c ι D y₀

theorem apx_zero (x : X) : F 0 x = y₀ := rfl

theorem rad_zero : r 0 = 1 := rfl

open Classical in
theorem apx_succ (n : ℕ) (x : X) :
    F (n + 1) x = if (c n < (x : ℝ) ↔ c n < (desig c ι n x : ℝ)) then F n x
      else step D (r n) (F n x) := rfl

open Classical in
theorem rad_succ_spec (n : ℕ) (h : ∃ ρ, RadSpec (F (n + 1)) (F n) (r n) ρ) :
    RadSpec (F (n + 1)) (F n) (r n) (r (n + 1)) := by
  have he : r (n + 1) = h.choose := dif_pos h
  rw [he]
  exact h.choose_spec

/-- The invariant of the construction at level `n`. -/
def Inv (n : ℕ) : Prop :=
  0 < r n ∧ (∀ x, F n x ∈ D) ∧ (∀ x x' : X, Agree c n x x' → F n x = F n x') ∧
    (∀ x x' : X, F n x = F n x' → Agree c n x x') ∧
    ∀ x x' : X, F n x ≠ F n x' → 2 * r n ≤ dist (F n x) (F n x')

variable {c ι D y₀}

theorem dist_apx_succ_lt (hD : Preperfect D) {n : ℕ} (h : Inv c ι D y₀ n) (x : X) :
    dist (F (n + 1) x) (F n x) < r n := by
  rw [apx_succ]
  split_ifs
  · rw [dist_self]
    exact h.1
  · exact (step_spec hD h.1 (h.2.1 x)).2.2

theorem apx_succ_mem (hD : Preperfect D) {n : ℕ} (h : Inv c ι D y₀ n) (x : X) :
    F (n + 1) x ∈ D := by
  rw [apx_succ]
  split_ifs
  · exact h.2.1 x
  · exact (step_spec hD h.1 (h.2.1 x)).1

theorem apx_succ_congr {n : ℕ} (h : Inv c ι D y₀ n) {x x' : X} (ha : Agree c (n + 1) x x') :
    F (n + 1) x = F (n + 1) x' := by
  obtain ⟨ha1, ha2⟩ := agree_succ.mp ha
  have hcond : (c n < (x : ℝ) ↔ c n < (desig c ι n x : ℝ)) ↔
      (c n < (x' : ℝ) ↔ c n < (desig c ι n x' : ℝ)) := by
    rw [desig_congr ι ha1, ha2]
  rw [apx_succ, apx_succ, h.2.2.1 x x' ha1]
  by_cases hc : (c n < (x : ℝ) ↔ c n < (desig c ι n x : ℝ))
  · rw [if_pos hc, if_pos (hcond.mp hc)]
  · rw [if_neg hc, if_neg fun h' ↦ hc (hcond.mpr h')]

theorem apx_succ_inj (hD : Preperfect D) {n : ℕ} (h : Inv c ι D y₀ n) {x x' : X}
    (he : F (n + 1) x = F (n + 1) x') : Agree c (n + 1) x x' := by
  have h0 : F n x = F n x' := by
    by_contra hne
    have h1 := h.2.2.2.2 x x' hne
    have h2 := dist_apx_succ_lt hD h x
    have h3 := dist_apx_succ_lt hD h x'
    rw [he] at h2
    have h4 : dist (F n x) (F n x') ≤
        dist (F n x) (F (n + 1) x') + dist (F (n + 1) x') (F n x') := dist_triangle _ _ _
    rw [dist_comm (F n x) (F (n + 1) x')] at h4
    linarith
  have ha1 := h.2.2.2.1 x x' h0
  refine agree_succ.mpr ⟨ha1, ?_⟩
  by_contra hside
  have hd := desig_congr ι ha1
  rw [apx_succ, apx_succ, ← h0, ← hd] at he
  by_cases hc : (c n < (x : ℝ) ↔ c n < (desig c ι n x : ℝ))
  · have hc' : ¬ (c n < (x' : ℝ) ↔ c n < (desig c ι n x : ℝ)) :=
      fun h' ↦ hside (hc.trans h'.symm)
    rw [if_pos hc, if_neg hc'] at he
    exact (step_spec hD h.1 (h.2.1 x)).2.1 he.symm
  · have hc' : (c n < (x' : ℝ) ↔ c n < (desig c ι n x : ℝ)) := by tauto
    rw [if_neg hc, if_pos hc'] at he
    exact (step_spec hD h.1 (h.2.1 x)).2.1 he

/-- The values of the maps of levels `n + 1` and `n` depend only on the sides of the first `n + 1`
cut points, so the pairs of these values take finitely many values. -/
theorem finite_range_apx_succ_prod {n : ℕ} (h : Inv c ι D y₀ n) :
    (range fun x ↦ (F (n + 1) x, F n x)).Finite := by
  refine finite_range_of_factor _ (fun x : X ↦ fun i : Fin (n + 1) ↦ c i < (x : ℝ)) ?_
  intro x x' hp
  have ha : Agree c (n + 1) x x' := fun i hi ↦ Iff.of_eq (congrFun hp ⟨i, hi⟩)
  rw [apx_succ_congr h ha, h.2.2.1 x x' (ha.mono (Nat.le_succ n))]

theorem exists_radSpec (hD : Preperfect D) {n : ℕ} (h : Inv c ι D y₀ n) :
    ∃ ρ, RadSpec (F (n + 1)) (F n) (r n) ρ := by
  exact exists_radSpec_of_finite_range (finite_range_apx_succ_prod h) h.1 (dist_apx_succ_lt hD h)

theorem inv_zero (hy₀ : y₀ ∈ D) : Inv c ι D y₀ 0 :=
  ⟨one_pos, fun _ ↦ hy₀, fun _ _ _ ↦ rfl, fun _ _ _ i hi ↦ absurd hi (Nat.not_lt_zero i),
    fun _ _ hne ↦ absurd rfl hne⟩

theorem inv_succ (hD : Preperfect D) {n : ℕ} (h : Inv c ι D y₀ n) : Inv c ι D y₀ (n + 1) := by
  obtain ⟨h1, -, h3, -⟩ := rad_succ_spec c ι D y₀ n (exists_radSpec hD h)
  exact ⟨h1, apx_succ_mem hD h, fun x x' ha ↦ apx_succ_congr h ha,
    fun x x' he ↦ apx_succ_inj hD h he, h3⟩

theorem inv (hD : Preperfect D) (hy₀ : y₀ ∈ D) : ∀ n, Inv c ι D y₀ n
  | 0 => inv_zero hy₀
  | n + 1 => inv_succ hD (inv hD hy₀ n)

theorem rad_succ_le (hD : Preperfect D) (hy₀ : y₀ ∈ D) (n : ℕ) : r (n + 1) ≤ r n / 2 :=
  (rad_succ_spec c ι D y₀ n (exists_radSpec hD (inv hD hy₀ n))).2.1

theorem dist_apx_succ_add (hD : Preperfect D) (hy₀ : y₀ ∈ D) (n : ℕ) (x : X) :
    dist (F (n + 1) x) (F n x) + r (n + 1) ≤ r n :=
  (rad_succ_spec c ι D y₀ n (exists_radSpec hD (inv hD hy₀ n))).2.2.2 x

theorem rad_le_pow (hD : Preperfect D) (hy₀ : y₀ ∈ D) : ∀ n, r n ≤ (1 / 2 : ℝ) ^ n
  | 0 => by rw [rad_zero, pow_zero]
  | n + 1 => by
    have h1 := rad_succ_le (c := c) (ι := ι) hD hy₀ n
    have h2 := rad_le_pow hD hy₀ n
    rw [pow_succ]
    linarith

theorem dist_apx_le (hD : Preperfect D) (hy₀ : y₀ ∈ D) {n m : ℕ} (hnm : n ≤ m) (x : X) :
    dist (F m x) (F n x) ≤ r n - r m := by
  induction m, hnm using Nat.le_induction with
  | base => rw [dist_self, sub_self]
  | succ m hnm ih =>
    have h1 := dist_apx_succ_add (c := c) (ι := ι) hD hy₀ m x
    have h2 : dist (F (m + 1) x) (F n x) ≤ dist (F (m + 1) x) (F m x) + dist (F m x) (F n x) :=
      dist_triangle _ _ _
    linarith

theorem exists_rad_lt (hD : Preperfect D) (hy₀ : y₀ ∈ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ n, r n < ε := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  exact ⟨n, (rad_le_pow hD hy₀ n).trans_lt hn⟩

/-- The approximating maps are eventually constant at every point. -/
theorem exists_forall_ge_apx_eq (hι : Function.Injective ι)
    (hdense : ∀ a b : ℝ, a < b → ∃ n, a < c n ∧ c n < b) (x : X) :
    ∃ N, ∀ n, N ≤ n → F n x = F N x := by
  obtain ⟨N, hN⟩ := exists_desig_eq hι
    (fun x x' h ↦ exists_not_iff_of_ne hdense fun e ↦ h (Subtype.ext e)) x
  refine ⟨N, fun n hn ↦ ?_⟩
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    rw [apx_succ, if_pos (by rw [hN n hn]), ih]

/-- If the approximating maps are constant at `x` from level `N` on, then the value of level `N`
lies within `r n` of the value of level `n`, for every `n`. -/
theorem dist_apx_lt_rad (hD : Preperfect D) (hy₀ : y₀ ∈ D) {x : X} {N : ℕ}
    (hN : ∀ n, N ≤ n → F n x = F N x) (n : ℕ) : dist (F N x) (F n x) < r n := by
  rw [← hN _ (le_max_right n N)]
  have h1 := dist_apx_le (c := c) (ι := ι) hD hy₀ (le_max_left n N) x
  linarith [(inv (c := c) (ι := ι) hD hy₀ (max n N)).1]

/-- If the approximating maps are constant at `x'` from level `N` on, then `x` and `x'` agree to
level `n` if and only if the value of level `N` at `x'` lies within `r n` of `F n x`. -/
theorem agree_iff_dist_apx_lt (hD : Preperfect D) (hy₀ : y₀ ∈ D) {x x' : X} {N : ℕ}
    (hN : ∀ n, N ≤ n → F n x' = F N x') (n : ℕ) :
    Agree c n x x' ↔ dist (F N x') (F n x) < r n := by
  have hI := inv (c := c) (ι := ι) hD hy₀ n
  refine ⟨fun ha ↦ ?_, fun hd ↦ ?_⟩
  · rw [hI.2.2.1 x x' ha]
    exact dist_apx_lt_rad hD hy₀ hN n
  · by_contra hna
    have h1 := hI.2.2.2.2 x x' fun he ↦ hna (hI.2.2.2.1 x x' he)
    linarith [dist_apx_lt_rad hD hy₀ hN n, dist_triangle_left (F n x) (F n x') (F N x')]

/-- The construction gives an embedding. -/
theorem exists_isEmbedding_of_cuts (hD : Preperfect D) (hy₀ : y₀ ∈ D)
    (hι : Function.Injective ι) (hcX : ∀ n, c n ∉ X)
    (hdense : ∀ a b : ℝ, a < b → ∃ n, a < c n ∧ c n < b) :
    ∃ f : X → Y, IsEmbedding f ∧ ∀ x, f x ∈ D := by
  choose N hN using exists_forall_ge_apx_eq (D := D) (y₀ := y₀) hι hdense
  have hlt := fun x ↦ dist_apx_lt_rad hD hy₀ (hN x)
  have hkey := fun n x x' ↦ agree_iff_dist_apx_lt (x := x) hD hy₀ (hN x') n
  refine ⟨fun x ↦ F (N x) x, ⟨isInducing_iff_nhds.mpr fun x ↦ le_antisymm ?_ ?_, ?_⟩,
    fun x ↦ (inv (c := c) (ι := ι) hD hy₀ (N x)).2.1 x⟩
  · rw [← tendsto_iff_comap, Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨n, hn⟩ := exists_rad_lt (c := c) (ι := ι) hD hy₀ (half_pos hε)
    filter_upwards [(isOpen_setOf_agree hcX n x).mem_nhds (Agree.refl c n x)] with x' hx'
    linarith [(hkey n x x').mp hx', hlt x n,
      dist_triangle_right (F (N x') x') (F (N x) x) (F n x)]
  · intro U hU
    obtain ⟨n, hn⟩ := exists_setOf_agree_subset hdense hU
    exact mem_comap.mpr ⟨Metric.ball (F n x) (r n), Metric.isOpen_ball.mem_nhds (hlt x n),
      fun x' hx' ↦ hn ((hkey n x x').mpr hx')⟩
  · intro x x' hxx'
    by_contra hne
    obtain ⟨n, hn⟩ := exists_not_iff_of_ne hdense fun h ↦ hne (Subtype.ext h)
    refine hn ((hkey (n + 1) x x').mpr ?_ n (Nat.lt_succ_self n))
    rw [show F (N x') x' = F (N x) x from hxx'.symm]
    exact hlt x (n + 1)

end construction

/-- A countable set of reals misses a dense sequence of reals. -/
theorem exists_cuts (hX : X.Countable) :
    ∃ c : ℕ → ℝ, (∀ n, c n ∉ X) ∧ ∀ a b : ℝ, a < b → ∃ n, a < c n ∧ c n < b := by
  have hT : (Set.image2 (fun (x : ℝ) (q : ℚ) ↦ x - q) X Set.univ).Countable :=
    hX.image2 Set.countable_univ _
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t ∉ Set.image2 (fun (x : ℝ) (q : ℚ) ↦ x - q) X Set.univ := by
    by_contra hall
    push Not at hall
    exact Cardinal.not_countable_real (hT.mono fun t _ ↦ hall t)
  obtain ⟨q, hq⟩ := exists_surjective_nat ℚ
  refine ⟨fun n ↦ (q n : ℝ) + t, fun n hn ↦ ht ⟨_, hn, q n, Set.mem_univ _, by simp⟩,
    fun a b hab ↦ ?_⟩
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (sub_lt_sub_right hab t)
  obtain ⟨n, rfl⟩ := hq p
  exact ⟨n, by linarith, by linarith⟩

end Real.CountableEmbedding

open Real.CountableEmbedding in
/-- A countable set of reals embeds in every nonempty preperfect subset of a metric space (a set
in which no point is isolated). -/
theorem Set.Countable.exists_isEmbedding_of_preperfect {X : Set ℝ} (hX : X.Countable)
    {Y : Type*} [MetricSpace Y] {D : Set Y} (hD : Preperfect D) (hne : D.Nonempty) :
    ∃ f : X → Y, IsEmbedding f ∧ ∀ x, f x ∈ D := by
  obtain ⟨y₀, hy₀⟩ := hne
  have := hX.to_subtype
  obtain ⟨ι, hι⟩ := exists_injective_nat X
  obtain ⟨c, hc1, hc2⟩ := exists_cuts hX
  exact exists_isEmbedding_of_cuts hD hy₀ hι hc1 hc2
