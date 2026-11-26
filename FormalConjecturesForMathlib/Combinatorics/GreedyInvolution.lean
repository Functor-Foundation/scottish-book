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

public import Mathlib.Data.Set.Finite.Lattice
public import Mathlib.Algebra.Group.End
public import Mathlib.Logic.Denumerable

/-!
# Involutions avoiding a locally finite relation

Let `R` be an irreflexive relation on a countably infinite type in which every point has finitely
many `R`-successors and finitely many `R`-predecessors. Then some involutive permutation `g` maps no
`R`-related pair to an `R`-related pair.

## Main results

* `Equiv.Perm.exists_involutive_forall_not_rel_nat`: the statement on `ℕ`.
* `Equiv.Perm.exists_involutive_forall_not_rel`: the statement on a countably infinite type.

## Proof

The involution is built greedily: going through `0, 1, 2, …`, a point `n` that is still unpaired is
swapped with a fresh point unrelated (in either direction) to `n` and to every point paired so far.
The stages agree on the points already paired, and the limit is an involution, hence a bijection;
no back-and-forth argument is needed. One step of the construction
(`Equiv.Perm.GreedyInvolution.good_extend`) uses the general facts that composing an involution
with the swap of two of its fixed points is an involution (`Equiv.Perm.involutive_swap_mul`), that
such a composite agrees with `g` on a `g`-invariant set avoiding the two points
(`Equiv.Perm.swap_mul_apply_of_mapsTo`) and maps the enlarged set into itself
(`Equiv.Perm.swap_mul_mapsTo_insert`), and that the new pair keeps related pairs apart
(`Equiv.Perm.GreedyInvolution.Good.avoid_insert`).
-/

@[expose] public section

namespace Equiv.Perm

/-- Composing an involution `g` with the swap of two of its fixed points gives an involution. -/
theorem involutive_swap_mul {α : Type*} [DecidableEq α] {g : Perm α} (hg : Function.Involutive g)
    {a b : α} (ha : g a = a) (hb : g b = b) : Function.Involutive (swap a b * g) := by
  have h : g * swap a b = swap a b * g := by rw [mul_swap_eq_swap_mul, ha, hb]
  intro x
  rw [← Perm.mul_apply, mul_assoc, ← mul_assoc g, h, mul_assoc, swap_mul_self_mul, Perm.mul_apply,
    hg x]

/-- If `g` maps `D` into itself and `a, b ∉ D`, then `swap a b * g` agrees with `g` on `D`. -/
theorem swap_mul_apply_of_mapsTo {α : Type*} [DecidableEq α] {g : Perm α} {D : Set α}
    (hg : Set.MapsTo g D D) {a b x : α} (ha : a ∉ D) (hb : b ∉ D) (hx : x ∈ D) :
    (swap a b * g) x = g x := by
  rw [Perm.mul_apply, swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem (hg hx) ha)
    (ne_of_mem_of_not_mem (hg hx) hb)]

/-- If `g` maps `D` into itself and fixes `a` and `b`, then `swap a b * g` maps `D ∪ {a, b}` into
itself. -/
theorem swap_mul_mapsTo_insert {α : Type*} [DecidableEq α] {g : Perm α} {D : Set α}
    (hg : Set.MapsTo g D D) {a b : α} (ha : g a = a) (hb : g b = b) :
    Set.MapsTo (swap a b * g) (insert b (insert a D)) (insert b (insert a D)) := by
  intro x hx
  simp only [Set.mem_insert_iff] at hx ⊢
  rcases hx with rfl | rfl | hx
  · simp [hb]
  · simp [ha]
  · by_cases hxa : g x = a
    · simp [hxa]
    by_cases hxb : g x = b
    · simp [hxb]
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hxa hxb]
    exact Or.inr (Or.inr (hg hx))

namespace GreedyInvolution

variable (R : ℕ → ℕ → Prop)

/-- The set `D` together with every point related to a point of `D`, in either direction. -/
def nbhd (D : Set ℕ) : Set ℕ := D ∪ {y | ∃ x ∈ D, R x y ∨ R y x}

variable {R}

lemma nbhd_finite (hF : ∀ x, {y | R x y}.Finite) (hB : ∀ y, {x | R x y}.Finite) {D : Set ℕ}
    (hD : D.Finite) : (nbhd R D).Finite := by
  refine hD.union ?_
  have : {y | ∃ x ∈ D, R x y ∨ R y x} = ⋃ x ∈ D, ({y | R x y} ∪ {y | R y x}) := by
    ext y; simp
  rw [this]
  exact hD.biUnion fun x _ ↦ (hF x).union (hB x)

open Classical in
/-- A natural number outside `S`, if `S` is finite. -/
noncomputable def fresh (S : Set ℕ) : ℕ :=
  if h : S.Finite then h.infinite_compl.nonempty.some else 0

lemma fresh_notMem {S : Set ℕ} (h : S.Finite) : fresh S ∉ S := by
  rw [fresh, dif_pos h]
  exact h.infinite_compl.nonempty.some_mem

variable (R) in
open Classical in
/-- Stage `n` of the greedy construction: a finite set `D` and an involution of `ℕ` which pairs
off the points of `D` and fixes the others. At stage `n + 1` the point `n`, if still unpaired,
is paired with a point unrelated to `n` and to everything paired so far. -/
noncomputable def stage : ℕ → Set ℕ × Perm ℕ
  | 0 => (∅, 1)
  | n + 1 =>
    if n ∈ (stage n).1 then stage n
    else (insert (fresh (nbhd R (insert n (stage n).1))) (insert n (stage n).1),
      swap n (fresh (nbhd R (insert n (stage n).1))) * (stage n).2)

/-- The invariant of the greedy construction. -/
structure Good (R : ℕ → ℕ → Prop) (p : Set ℕ × Perm ℕ) : Prop where
  finite : p.1.Finite
  fix : ∀ x ∉ p.1, p.2 x = x
  maps : ∀ x ∈ p.1, p.2 x ∈ p.1
  invol : ∀ x, p.2 (p.2 x) = x
  avoid : ∀ z ∈ p.1, ∀ y ∈ p.1, R z y → ¬ R (p.2 z) (p.2 y)

/-- Pairing a fresh `n` with a point `b` unrelated to `n` and to `D` keeps related pairs apart. -/
lemma Good.avoid_insert (hirr : ∀ x, ¬ R x x) {D : Set ℕ} {g : Perm ℕ} (hg : Good R (D, g))
    {n b : ℕ} (hn : n ∉ D) (hbD : b ∉ D) (hR : ∀ x ∈ insert n D, ¬ R x b ∧ ¬ R b x) :
    ∀ z ∈ insert b (insert n D), ∀ y ∈ insert b (insert n D), R z y →
      ¬ R ((swap n b * g) z) ((swap n b * g) y) := by
  have hD := fun x (hx : x ∈ D) ↦ swap_mul_apply_of_mapsTo hg.maps hn hbD hx
  have hn' : (swap n b * g) n = b := by rw [Perm.mul_apply, hg.fix n hn, swap_apply_left]
  have hb' : (swap n b * g) b = n := by rw [Perm.mul_apply, hg.fix b hbD, swap_apply_right]
  intro z hz y hy hzy
  simp only [Set.mem_insert_iff] at hz hy
  rcases hz with rfl | rfl | hz <;> rcases hy with rfl | rfl | hy
  · exact absurd hzy (hirr _)
  · exact absurd hzy (hR _ (Set.mem_insert _ _)).2
  · exact absurd hzy (hR _ (Set.mem_insert_of_mem _ hy)).2
  · exact absurd hzy (hR _ (Set.mem_insert _ _)).1
  · exact absurd hzy (hirr _)
  · rw [hn', hD y hy]
    exact (hR _ (Set.mem_insert_of_mem _ (hg.maps y hy))).2
  · exact absurd hzy (hR _ (Set.mem_insert_of_mem _ hz)).1
  · rw [hn', hD z hz]
    exact (hR _ (Set.mem_insert_of_mem _ (hg.maps z hz))).1
  · rw [hD z hz, hD y hy]
    exact hg.avoid z hz y hy hzy

lemma good_extend (hirr : ∀ x, ¬ R x x) {D : Set ℕ} {g : Perm ℕ} (hg : Good R (D, g)) {n b : ℕ}
    (hn : n ∉ D) (hb : b ∉ nbhd R (insert n D)) :
    Good R (insert b (insert n D), swap n b * g) ∧ ∀ x ∈ D, (swap n b * g) x = g x := by
  simp only [nbhd, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_and] at hb
  obtain ⟨hbD, hbR⟩ := hb
  have hbD' : b ∉ D := fun h ↦ hbD (Set.mem_insert_of_mem _ h)
  refine ⟨⟨(hg.finite.insert n).insert b, fun x hx ↦ ?_,
    swap_mul_mapsTo_insert hg.maps (hg.fix n hn) (hg.fix b hbD'),
    involutive_swap_mul hg.invol (hg.fix n hn) (hg.fix b hbD'),
    hg.avoid_insert hirr hn hbD' hbR⟩,
    fun x hx ↦ swap_mul_apply_of_mapsTo hg.maps hn hbD' hx⟩
  simp only [Set.mem_insert_iff, not_or] at hx
  rw [Perm.mul_apply, hg.fix x hx.2.2, swap_apply_of_ne_of_ne hx.2.1 hx.1]

variable (hF : ∀ x, {y | R x y}.Finite) (hB : ∀ y, {x | R x y}.Finite) (hirr : ∀ x, ¬ R x x)
include hF hB hirr

lemma good_stage (n : ℕ) : Good R (stage R n) := by
  induction n with
  | zero => exact ⟨Set.finite_empty, fun _ _ ↦ rfl, fun _ h ↦ h, fun _ ↦ rfl, fun _ h ↦ h.elim⟩
  | succ n ih =>
    rw [stage]
    split_ifs with hn
    · exact ih
    · exact (good_extend hirr ih hn (fresh_notMem (nbhd_finite hF hB (ih.finite.insert n)))).1

lemma stage_succ_spec (n : ℕ) :
    n ∈ (stage R (n + 1)).1 ∧ (stage R n).1 ⊆ (stage R (n + 1)).1 ∧
      ∀ x ∈ (stage R n).1, (stage R (n + 1)).2 x = (stage R n).2 x := by
  have hg := good_stage hF hB hirr n
  simp only [stage]
  split_ifs with hn
  · exact ⟨hn, subset_rfl, fun _ _ ↦ rfl⟩
  · exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _),
      fun x hx ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hx),
      (good_extend hirr hg hn (fresh_notMem (nbhd_finite hF hB (hg.finite.insert _)))).2⟩

lemma stage_le_spec {n m : ℕ} (hnm : n ≤ m) :
    (stage R n).1 ⊆ (stage R m).1 ∧ ∀ x ∈ (stage R n).1, (stage R m).2 x = (stage R n).2 x := by
  induction m, hnm using Nat.le_induction with
  | base => exact ⟨subset_rfl, fun _ _ ↦ rfl⟩
  | succ m _ ih =>
    obtain ⟨-, h1, h2⟩ := stage_succ_spec hF hB hirr m
    exact ⟨ih.1.trans h1, fun x hx ↦ (h2 x (ih.1 hx)).trans (ih.2 x hx)⟩

omit hF hB hirr in
variable (R) in
/-- The limit of the stages. -/
noncomputable def limitFun (x : ℕ) : ℕ := (stage R (x + 1)).2 x

lemma limitFun_eq {x m : ℕ} (hm : x + 1 ≤ m) : limitFun R x = (stage R m).2 x :=
  ((stage_le_spec hF hB hirr hm).2 x (stage_succ_spec hF hB hirr x).1).symm

lemma mem_stage {x m : ℕ} (hm : x + 1 ≤ m) : x ∈ (stage R m).1 :=
  (stage_le_spec hF hB hirr hm).1 (stage_succ_spec hF hB hirr x).1

lemma involutive_limitFun : Function.Involutive (limitFun R) := by
  intro x
  set m := max (x + 1) (limitFun R x + 1)
  rw [limitFun_eq hF hB hirr (le_max_left _ _ : x + 1 ≤ m),
    limitFun_eq hF hB hirr (m := m) ?_, (good_stage hF hB hirr m).invol]
  rw [← limitFun_eq hF hB hirr (le_max_left _ _ : x + 1 ≤ m)]
  exact le_max_right _ _

lemma limitFun_not_rel {z y : ℕ} (hzy : R z y) : ¬ R (limitFun R z) (limitFun R y) := by
  set m := max (z + 1) (y + 1)
  rw [limitFun_eq hF hB hirr (le_max_left _ _ : z + 1 ≤ m),
    limitFun_eq hF hB hirr (le_max_right _ _ : y + 1 ≤ m)]
  exact (good_stage hF hB hirr m).avoid z (mem_stage hF hB hirr (le_max_left _ _)) y
    (mem_stage hF hB hirr (le_max_right _ _)) hzy

end GreedyInvolution

open GreedyInvolution in
/-- For an irreflexive relation on `ℕ` in which every point has finitely many successors and
finitely many predecessors, some involutive permutation maps no related pair to a related pair. -/
theorem exists_involutive_forall_not_rel_nat {R : ℕ → ℕ → Prop} (hF : ∀ x, {y | R x y}.Finite)
    (hB : ∀ y, {x | R x y}.Finite) (hirr : ∀ x, ¬ R x x) :
    ∃ g : Perm ℕ, Function.Involutive g ∧ ∀ z y, R z y → ¬ R (g z) (g y) :=
  ⟨(involutive_limitFun hF hB hirr).toPerm, involutive_limitFun hF hB hirr,
    fun _ _ ↦ limitFun_not_rel hF hB hirr⟩

/-- For an irreflexive relation on a countably infinite type in which every point has finitely many
successors and finitely many predecessors, some involutive permutation maps no related pair to a
related pair. -/
theorem exists_involutive_forall_not_rel {α : Type*} [Countable α] [Infinite α] {R : α → α → Prop}
    (hF : ∀ x, {y | R x y}.Finite) (hB : ∀ y, {x | R x y}.Finite) (hirr : ∀ x, ¬ R x x) :
    ∃ g : Perm α, Function.Involutive g ∧ ∀ z y, R z y → ¬ R (g z) (g y) := by
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := α) (β := ℕ)
  let R' : ℕ → ℕ → Prop := fun a b ↦ R (e.symm a) (e.symm b)
  have hF' : ∀ a, {b | R' a b}.Finite := fun a ↦ by
    have : {b | R' a b} = e '' {y | R (e.symm a) y} := by
      ext b; simp [R', e.image_eq_preimage_symm]
    rw [this]; exact (hF _).image e
  have hB' : ∀ b, {a | R' a b}.Finite := fun b ↦ by
    have : {a | R' a b} = e '' {x | R x (e.symm b)} := by
      ext a; simp [R', e.image_eq_preimage_symm]
    rw [this]; exact (hB _).image e
  obtain ⟨g, hg, hR⟩ := exists_involutive_forall_not_rel_nat hF' hB' fun a ↦ hirr _
  refine ⟨e.symm.permCongr g, fun x ↦ by simp [permCongr_apply, hg (e x)], fun z y hzy ↦ ?_⟩
  have := hR (e z) (e y) (by simpa [R'] using hzy)
  simpa [R', permCongr_apply] using this

end Equiv.Perm
