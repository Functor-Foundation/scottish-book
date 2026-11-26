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

public import FormalConjecturesForMathlib.Combinatorics.Tucker.Labels
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Algebra.Order.Pi

/-!
# Tucker's lemma for the Kuhn triangulation of a cube

A simplex `σ` of the grid is *happy* if its sign set is contained in its set of labels. Two happy
simplices are adjacent if one is the other plus a point and the sign set of the larger one is
contained in the labels of the smaller one, or if they are antipodal, lie on the outer boundary and
have as many points as signs. Without complementary labels the origin has degree one and every other
happy simplex has degree two, which contradicts the handshake lemma.

The antipodal neighbour of a happy simplex on an outer facet is happy by
`Tucker.image_lab_image_neg` and `Tucker.image_neg_mem_happy`.

The up neighbours of a happy simplex `σ` are the simplices `insert p σ`
(`Tucker.filter_up_eq_image`), and distinct points give distinct simplices
(`Finset.card_image_insert_of_disjoint`), which counts them (`Tucker.card_up`).

The degree of a happy simplex splits into up-, down- and antipodal neighbours
(`Tucker.card_adj`), since these have one point more, one point less and as many points
(`Tucker.Up.card_eq`, `Tucker.Ant.card_eq`, `Finset.card_filter_or_or_of_rank`,
`Finset.card_filter_or_or`). The down neighbours are `σ` minus one point (`Tucker.card_down`,
`Tucker.up_iff_exists_erase`, `Tucker.erase_mem_happy`).

## Main statements

* `Tucker.tucker` (Tucker's lemma): a labelling of the grid `{-m, …, m}ⁿ` by `Fin n × Bool` that is
  antipodal on the boundary has a Kuhn simplex in the grid containing two points with
  complementary labels.

## References

* A. W. Tucker, *Some topological properties of disk and sphere*, Proc. First Canadian Math.
  Congress, Montreal 1945, 285–309 (1946).
* R. M. Freund, M. J. Todd, *A constructive proof of Tucker's combinatorial lemma*,
  J. Combin. Theory Ser. A 30 (1981), 321–325.
* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003.
-/

@[expose] public section

namespace Tucker

open Finset

variable {n : ℕ}

lemma IsKSimplex.mono {σ τ : Finset (Fin n → ℤ)} (h : IsKSimplex σ) (hτ : τ ⊆ σ)
    (hne : τ.Nonempty) : IsKSimplex τ :=
  ⟨hne, fun x hx y hy ↦ h.chain x (hτ hx) y (hτ hy), fun x hx y hy ↦ h.spread x (hτ hx) y (hτ hy)⟩

lemma IsKSimplex.neg {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ) :
    IsKSimplex (σ.image Neg.neg) := by
  refine ⟨h.nonempty.image _, fun x hx y hy ↦ ?_, fun x hx y hy i ↦ ?_⟩
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    rcases h.chain x' hx' y' hy' with h1 | h1
    · exact Or.inr (neg_le_neg h1)
    · exact Or.inl (neg_le_neg h1)
  · obtain ⟨x', hx', rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.1 hy
    have := h.spread y' hy' x' hx' i
    simp only [Pi.neg_apply]
    omega

lemma sgnSet_mono {σ τ : Finset (Fin n → ℤ)} (h : τ ⊆ σ) : sgnSet τ ⊆ sgnSet σ :=
  Finset.biUnion_subset_biUnion_of_subset_left _ h

lemma flipL_flipL (l : Fin n × Bool) : flipL (flipL l) = l := by
  obtain ⟨i, b⟩ := l
  simp [flipL]

lemma flipL_injective : Function.Injective (flipL (n := n)) := fun a b h ↦ by
  rw [← flipL_flipL a, h, flipL_flipL]

lemma sgnSet_neg (σ : Finset (Fin n → ℤ)) :
    sgnSet (σ.image Neg.neg) = (sgnSet σ).image flipL := by
  ext ⟨i, b⟩
  simp only [mem_sgnSet, Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨x, hx, rfl⟩, h0, hb⟩
    refine ⟨(i, !b), mem_sgnSet.2 ⟨x, hx, by simpa using h0, ?_⟩, by simp [flipL]⟩
    simp only [Pi.neg_apply] at hb h0
    subst hb
    have : x i ≠ 0 := by simpa using h0
    rcases lt_or_gt_of_ne this with h1 | h1
    · simp [h1, show ¬ 0 < x i by omega]
    · simp [h1, h1.le]
  · rintro ⟨⟨j, c⟩, hl, hjc⟩
    simp only [flipL, Prod.mk.injEq] at hjc
    obtain ⟨rfl, rfl⟩ := hjc
    obtain ⟨x, hx, h0, hc⟩ := mem_sgnSet.1 hl
    refine ⟨-x, ⟨x, hx, rfl⟩, by simpa using h0, ?_⟩
    subst hc
    rcases lt_or_gt_of_ne h0 with h1 | h1
    · simp [h1, show ¬ 0 < x j by omega]
    · simp [h1, h1.le]

lemma card_sgnSet_neg (σ : Finset (Fin n → ℤ)) :
    (sgnSet (σ.image Neg.neg)).card = (sgnSet σ).card := by
  rw [sgnSet_neg, Finset.card_image_of_injective _ flipL_injective]

lemma card_image_neg (σ : Finset (Fin n → ℤ)) : (σ.image Neg.neg).card = σ.card :=
  Finset.card_image_of_injective _ neg_injective

lemma image_neg_image_neg (σ : Finset (Fin n → ℤ)) : (σ.image Neg.neg).image Neg.neg = σ := by
  rw [Finset.image_image]
  simp

lemma neg_mem_grid {m : ℕ} {x : Fin n → ℤ} (hx : x ∈ grid m) : -x ∈ grid m := by
  rw [mem_grid] at hx ⊢
  intro i
  have := hx i
  simp only [Pi.neg_apply]
  omega

section Graph

variable (m : ℕ) (lab : (Fin n → ℤ) → Fin n × Bool)

open Classical in
/-- Happy simplices of the grid: their sign set is contained in their labels. -/
noncomputable def happy : Finset (Finset (Fin n → ℤ)) :=
  (grid m).powerset.filter fun σ ↦ IsKSimplex σ ∧ sgnSet σ ⊆ σ.image lab

/-- `τ` is `σ` plus one point, and the signs of `τ` are among the labels of `σ`. -/
def Up (σ τ : Finset (Fin n → ℤ)) : Prop :=
  ∃ p, p ∉ σ ∧ τ = insert p σ ∧ sgnSet τ ⊆ σ.image lab

/-- `τ = -σ`, where `σ` lies on the outer boundary and has as many points as signs. -/
def Ant (σ τ : Finset (Fin n → ℤ)) : Prop :=
  τ = σ.image Neg.neg ∧ (∃ i, (∀ x ∈ σ, x i = m) ∨ (∀ x ∈ σ, x i = -(m : ℤ))) ∧
    σ.card = (sgnSet σ).card

/-- Adjacency of happy simplices. -/
def Adj (σ τ : Finset (Fin n → ℤ)) : Prop := Up lab σ τ ∨ Up lab τ σ ∨ Ant m σ τ

variable {m lab}

lemma mem_happy {σ : Finset (Fin n → ℤ)} :
    σ ∈ happy m lab ↔ σ ⊆ grid m ∧ IsKSimplex σ ∧ sgnSet σ ⊆ σ.image lab := by
  classical
  simp [happy]

/-- Inserting the points of `t` one at a time into a finset `s` disjoint from `t` gives `#t`
distinct finsets. -/
lemma _root_.Finset.card_image_insert_of_disjoint {α : Type*} [DecidableEq α]
    {s t : Finset α} (h : Disjoint t s) : (t.image fun p ↦ insert p s).card = t.card :=
  Finset.card_image_of_injOn fun _ hp _ _ hpq ↦
    (Finset.insert_inj (Finset.disjoint_left.1 h hp)).1 hpq

open Classical in
/-- The up neighbours of a simplex `σ` of the grid are the simplices `insert p σ` for the grid
points `p ∉ σ` for which `insert p σ` is a Kuhn simplex whose signs are among the labels of `σ`. -/
lemma filter_up_eq_image {σ : Finset (Fin n → ℤ)} (hσ : σ ⊆ grid m) :
    (happy m lab).filter (Up lab σ) =
      ((grid m).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) ∧
        sgnSet (insert p σ) ⊆ σ.image lab).image fun p ↦ insert p σ := by
  ext τ
  simp only [Finset.mem_filter, Finset.mem_image, Up]
  constructor
  · rintro ⟨hτ, p, hpσ, rfl, hsub⟩
    obtain ⟨hτg, hτs, -⟩ := mem_happy.1 hτ
    exact ⟨p, ⟨hτg (Finset.mem_insert_self p σ), hpσ, hτs, hsub⟩, rfl⟩
  · rintro ⟨p, ⟨hpg, hpσ, hps, hsub⟩, rfl⟩
    refine ⟨mem_happy.2 ⟨Finset.insert_subset hpg hσ, hps, hsub.trans ?_⟩, p, hpσ, rfl, hsub⟩
    exact Finset.image_subset_image (Finset.subset_insert p σ)

open Classical in
lemma card_up {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) :
    ((happy m lab).filter (Up lab σ)).card =
      ((grid m).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) ∧
        sgnSet (insert p σ) ⊆ σ.image lab).card := by
  rw [filter_up_eq_image (mem_happy.1 hσ).1, Finset.card_image_insert_of_disjoint]
  exact Finset.disjoint_left.2 fun p hp ↦ (Finset.mem_filter.1 hp).2.1

/-- `τ` is a down neighbour of `σ` exactly when it is `σ` minus one of its points whose removal
keeps the signs of `σ` among the labels. -/
lemma up_iff_exists_erase {σ τ : Finset (Fin n → ℤ)} :
    Up lab τ σ ↔ ∃ v ∈ σ, τ = σ.erase v ∧ sgnSet σ ⊆ (σ.erase v).image lab := by
  constructor
  · rintro ⟨p, hpτ, rfl, hsub⟩
    exact ⟨p, mem_insert_self p τ, (erase_insert hpτ).symm, by rwa [erase_insert hpτ]⟩
  · rintro ⟨v, hv, rfl, hsub⟩
    exact ⟨v, notMem_erase v σ, (insert_erase hv).symm, hsub⟩

/-- Removing a point from a happy simplex gives a happy simplex, provided something is left and the
signs of the whole simplex are still among the labels of the rest. -/
lemma erase_mem_happy {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) {v : Fin n → ℤ}
    (hne : (σ.erase v).Nonempty) (hsub : sgnSet σ ⊆ (σ.erase v).image lab) :
    σ.erase v ∈ happy m lab := by
  obtain ⟨hσg, hσs, -⟩ := mem_happy.1 hσ
  exact mem_happy.2 ⟨(erase_subset v σ).trans hσg, hσs.mono (erase_subset v σ) hne,
    (sgnSet_mono (erase_subset v σ)).trans hsub⟩

open Classical in
lemma card_down {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) :
    ((happy m lab).filter fun τ ↦ Up lab τ σ).card =
      (σ.filter fun v ↦ (σ.erase v).Nonempty ∧ sgnSet σ ⊆ (σ.erase v).image lab).card := by
  have heq : ((happy m lab).filter fun τ ↦ Up lab τ σ) =
      (σ.filter fun v ↦ (σ.erase v).Nonempty ∧ sgnSet σ ⊆ (σ.erase v).image lab).image
        fun v ↦ σ.erase v := by
    ext τ
    simp only [mem_filter, mem_image, up_iff_exists_erase]
    constructor
    · rintro ⟨hτ, v, hv, rfl, hsub⟩
      exact ⟨v, ⟨hv, (mem_happy.1 hτ).2.1.nonempty, hsub⟩, rfl⟩
    · rintro ⟨v, ⟨hv, hne, hsub⟩, rfl⟩
      exact ⟨erase_mem_happy hσ hne hsub, v, hv, rfl, hsub⟩
  rw [heq, card_image_of_injOn (σ.erase_injOn.mono (coe_subset.2 (filter_subset _ _)))]

/-- On a simplex lying in an outer facet of the grid, a labelling that is antipodal on the boundary
sends the negated simplex to the flipped labels. -/
lemma image_lab_image_neg
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσg : σ ⊆ grid m)
    (hb : ∃ i, (∀ x ∈ σ, x i = m) ∨ (∀ x ∈ σ, x i = -(m : ℤ))) :
    (σ.image Neg.neg).image lab = (σ.image lab).image flipL := by
  rw [Finset.image_image, Finset.image_image]
  refine Finset.image_congr fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := hb
  exact hanti x (hσg hx) ⟨i, hi.imp (· x hx) (· x hx)⟩

/-- The negation of a happy simplex lying in an outer facet of the grid is happy, for a labelling
that is antipodal on the boundary. -/
lemma image_neg_mem_happy
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab)
    (hb : ∃ i, (∀ x ∈ σ, x i = m) ∨ (∀ x ∈ σ, x i = -(m : ℤ))) :
    σ.image Neg.neg ∈ happy m lab := by
  obtain ⟨hσg, hσs, hhap⟩ := mem_happy.1 hσ
  refine mem_happy.2 ⟨fun y hy ↦ ?_, hσs.neg, ?_⟩
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    exact neg_mem_grid (hσg hx)
  · rw [sgnSet_neg, image_lab_image_neg hanti hσg hb]
    exact Finset.image_subset_image hhap

open Classical in
lemma card_ant
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) :
    ((happy m lab).filter (Ant m σ)).card =
      if (∃ i, (∀ x ∈ σ, x i = m) ∨ (∀ x ∈ σ, x i = -(m : ℤ))) ∧ σ.card = (sgnSet σ).card
      then 1 else 0 := by
  split_ifs with hc
  · rw [Finset.card_eq_one]
    refine ⟨σ.image Neg.neg, Finset.ext fun τ ↦ ?_⟩
    simp only [Finset.mem_filter, Finset.mem_singleton, Ant]
    constructor
    · rintro ⟨-, rfl, -⟩
      rfl
    · rintro rfl
      exact ⟨image_neg_mem_happy hanti hσ hc.1, rfl, hc⟩
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro τ - ⟨-, h1, h2⟩
    exact hc ⟨h1, h2⟩

end Graph

section Degree

variable {m : ℕ} {lab : (Fin n → ℤ) → Fin n × Bool}

lemma eq_zero_of_sgnSet_eq_empty {σ : Finset (Fin n → ℤ)} (h : sgnSet σ = ∅) {x : Fin n → ℤ}
    (hx : x ∈ σ) : x = 0 := by
  funext i
  by_contra h0
  have : (i, decide (0 < x i)) ∈ sgnSet σ := mem_sgnSet.2 ⟨x, hx, h0, rfl⟩
  rw [h] at this
  exact Finset.notMem_empty _ this

lemma sgnSet_zero : sgnSet ({0} : Finset (Fin n → ℤ)) = ∅ := by
  ext ⟨i, b⟩
  simp [mem_sgnSet]

/-- A Kuhn simplex other than `{0}` has a nonempty sign set. -/
lemma IsKSimplex.one_le_card_sgnSet {σ : Finset (Fin n → ℤ)} (h : IsKSimplex σ) (hne : σ ≠ {0}) :
    1 ≤ (sgnSet σ).card := by
  by_contra h0
  have hS0 : sgnSet σ = ∅ := Finset.card_eq_zero.1 (by omega)
  apply hne
  obtain ⟨x, hx⟩ := h.nonempty
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨?_, fun y hy ↦ eq_zero_of_sgnSet_eq_empty hS0 hy⟩
  rw [← eq_zero_of_sgnSet_eq_empty hS0 hx]
  exact hx

/-- A label of a consistent set `L ⊇ S` that is not in `S` has neither sign in `S`. -/
lemma forall_notMem_of_consistent {S L : Finset (Fin n × Bool)} (hL : Consistent L) (hSL : S ⊆ L)
    {l : Fin n × Bool} (hlL : l ∈ L) (hlS : l ∉ S) : ∀ c, (l.1, c) ∉ S := by
  intro c hc
  have hcL : (l.1, c) ∈ L := hSL hc
  obtain ⟨i, b⟩ := l
  simp only at hc hcL
  cases b <;> cases c
  · exact hlS hc
  · exact hL i ⟨hcL, hlL⟩
  · exact hL i ⟨hlL, hcL⟩
  · exact hlS hc

/-- The image of `s.erase v` under a map injective on `s` is the image of `s` without `f v`. -/
lemma _root_.Finset.image_erase_of_injOn {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} {s : Finset α} (hf : Set.InjOn f s) {v : α} (hv : v ∈ s) :
    (s.erase v).image f = (s.image f).erase (f v) := by
  ext b
  simp only [Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨u, ⟨huv, hu⟩, rfl⟩
    exact ⟨fun h ↦ huv (hf hu hv h), u, hu, rfl⟩
  · rintro ⟨hb, u, hu, rfl⟩
    exact ⟨u, ⟨fun h ↦ hb (by rw [h]), hu⟩, rfl⟩

/-- If `s` has at most `#A` points, dropping a point of `s` cannot keep `A` inside the image. -/
lemma _root_.Finset.filter_erase_image_superset_eq_empty {α β : Type*} [DecidableEq α]
    [DecidableEq β] {f : α → β} {s : Finset α} {A : Finset β} (hc : s.card ≤ A.card) :
    s.filter (fun v ↦ (s.erase v).Nonempty ∧ A ⊆ (s.erase v).image f) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  rintro v hv ⟨-, hsub⟩
  have h1 := Finset.card_le_card hsub
  have h2 : ((s.erase v).image f).card ≤ (s.erase v).card := Finset.card_image_le
  have h3 := Finset.card_erase_add_one hv
  omega

/-- (Injective labels.) For `f` injective on `s` with `#s ≥ 2`, a point can be dropped keeping
`A ⊆ f(s)` inside the image iff its value is outside `A`. -/
lemma _root_.Finset.filter_erase_image_superset_eq_of_injOn {α β : Type*} [DecidableEq α]
    [DecidableEq β] {f : α → β} {s : Finset α} (hf : Set.InjOn f s) {A : Finset β}
    (hA : A ⊆ s.image f) (h2 : 2 ≤ s.card) :
    s.filter (fun v ↦ (s.erase v).Nonempty ∧ A ⊆ (s.erase v).image f) =
      s.filter fun v ↦ f v ∉ A := by
  refine Finset.filter_congr fun v hv ↦ ?_
  have hne : (s.erase v).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem hv]
    omega
  rw [Finset.image_erase_of_injOn hf hv]
  constructor
  · rintro ⟨-, hsub⟩ hvA
    exact (Finset.mem_erase.1 (hsub hvA)).1 rfl
  · intro hvA
    exact ⟨hne, fun b hb ↦ Finset.mem_erase.2 ⟨fun h ↦ hvA (h ▸ hb), hA hb⟩⟩

/-- (Repeated value.) When `f(s) = A`, a point can be dropped keeping `A` inside the image iff
another point of `s` has the same value. -/
lemma _root_.Finset.filter_erase_image_superset_eq_of_image_eq {α β : Type*} [DecidableEq α]
    [DecidableEq β] {f : α → β} {s : Finset α} {A : Finset β} (hA : s.image f = A) :
    s.filter (fun v ↦ (s.erase v).Nonempty ∧ A ⊆ (s.erase v).image f) =
      s.filter fun v ↦ ∃ w ∈ s, w ≠ v ∧ f w = f v := by
  subst hA
  refine Finset.filter_congr fun v hv ↦ ?_
  constructor
  · rintro ⟨-, hsub⟩
    obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (hsub (Finset.mem_image_of_mem f hv))
    exact ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, hwv⟩
  · rintro ⟨w, hw, hwv, hf⟩
    refine ⟨⟨w, Finset.mem_erase.2 ⟨hwv, hw⟩⟩, fun b hb ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hb
    by_cases huv : u = v
    · subst huv
      exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwv, hw⟩, hf⟩
    · exact Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨huv, hu⟩, rfl⟩

/-- Without complementary labels in any simplex of the grid, the labels of a simplex form a
consistent set. -/
lemma consistent_image_lab
    (hno : ∀ σ ⊆ grid m, IsKSimplex σ → ∀ x ∈ σ, ∀ y ∈ σ, lab y ≠ flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) : Consistent (σ.image lab) := by
  obtain ⟨hσg, hσs, -⟩ := mem_happy.1 hσ
  rintro i ⟨h1, h2⟩
  obtain ⟨x, hx, hxl⟩ := Finset.mem_image.1 h1
  obtain ⟨y, hy, hyl⟩ := Finset.mem_image.1 h2
  exact hno σ hσg hσs x hx y hy (by rw [hxl, hyl]; rfl)

/- ### Counting neighbours by size -/

/-- The filter by `p ∨ q ∨ r` of a finset on which the three predicates are pairwise exclusive
has the sum of the three cardinalities. -/
lemma _root_.Finset.card_filter_or_or {α : Type*} [DecidableEq α] (s : Finset α)
    (p q r : α → Prop) [DecidablePred p] [DecidablePred q] [DecidablePred r]
    (hpq : ∀ x ∈ s, p x → ¬q x) (hpr : ∀ x ∈ s, p x → ¬r x) (hqr : ∀ x ∈ s, q x → ¬r x) :
    (s.filter fun x ↦ p x ∨ q x ∨ r x).card =
      (s.filter p).card + (s.filter q).card + (s.filter r).card := by
  rw [Finset.filter_or, Finset.card_union_of_disjoint, Finset.filter_or,
    Finset.card_union_of_disjoint (Finset.disjoint_filter.2 hqr), add_assoc]
  exact Finset.disjoint_filter.2 fun x hx hp h ↦ h.elim (hpq x hx hp) (hpr x hx hp)

/-- If the elements of `s` satisfying `p`, `q`, `r` have rank `k + 1`, `k - 1` and `k`
respectively, the filter by `p ∨ q ∨ r` has the sum of the three cardinalities. -/
lemma _root_.Finset.card_filter_or_or_of_rank {α : Type*} [DecidableEq α] {s : Finset α}
    {p q r : α → Prop} [DecidablePred p] [DecidablePred q] [DecidablePred r] (f : α → ℕ) (k : ℕ)
    (hp : ∀ x ∈ s, p x → f x = k + 1) (hq : ∀ x ∈ s, q x → f x + 1 = k)
    (hr : ∀ x ∈ s, r x → f x = k) :
    (s.filter fun x ↦ p x ∨ q x ∨ r x).card =
      (s.filter p).card + (s.filter q).card + (s.filter r).card :=
  Finset.card_filter_or_or s p q r
    (fun x hx h1 h2 ↦ by have := hp x hx h1; have := hq x hx h2; omega)
    (fun x hx h1 h2 ↦ by have := hp x hx h1; have := hr x hx h2; omega)
    (fun x hx h1 h2 ↦ by have := hq x hx h1; have := hr x hx h2; omega)

/-- An up neighbour of `σ` has one point more than `σ`. -/
lemma Up.card_eq {σ τ : Finset (Fin n → ℤ)} (h : Up lab σ τ) : τ.card = σ.card + 1 := by
  obtain ⟨p, hp, rfl, -⟩ := h
  exact Finset.card_insert_of_notMem hp

/-- An antipodal neighbour of `σ` has as many points as `σ`. -/
lemma Ant.card_eq {σ τ : Finset (Fin n → ℤ)} (h : Ant m σ τ) : τ.card = σ.card := by
  obtain ⟨rfl, -⟩ := h
  exact card_image_neg σ

open Classical in
/-- The degree of a happy simplex is the number of its up-, down- and antipodal neighbours. -/
lemma card_adj (σ : Finset (Fin n → ℤ)) :
    ((happy m lab).filter (Adj m lab σ)).card =
      ((happy m lab).filter (Up lab σ)).card + ((happy m lab).filter fun τ ↦ Up lab τ σ).card +
        ((happy m lab).filter (Ant m σ)).card := by
  have hsplit : (happy m lab).filter (Adj m lab σ) =
      (happy m lab).filter fun τ ↦ Up lab σ τ ∨ Up lab τ σ ∨ Ant m σ τ := by
    ext τ
    simp only [Finset.mem_filter, Adj]
  rw [hsplit]
  exact Finset.card_filter_or_or_of_rank Finset.card σ.card (fun _ _ h ↦ h.card_eq)
    (fun _ _ h ↦ h.card_eq.symm) fun _ _ h ↦ h.card_eq

open Classical in
/-- A happy simplex with as many points as signs has degree two: an up neighbour if it is not a
facet of the outer boundary, an antipodal neighbour if it is, and no down neighbour. -/
lemma degree_eq_two_of_card_eq (hm : 1 ≤ m)
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    (hno : ∀ σ ⊆ grid m, IsKSimplex σ → ∀ x ∈ σ, ∀ y ∈ σ, lab y ≠ flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) (hc : σ.card = (sgnSet σ).card) :
    ((happy m lab).filter (Adj m lab σ)).card = 2 := by
  obtain ⟨hσg, hσs, hhap⟩ := mem_happy.1 hσ
  have hLcons := consistent_image_lab hno hσ
  have hLc : (σ.image lab).card ≤ σ.card := Finset.card_image_le
  have hSL : (sgnSet σ).card ≤ (σ.image lab).card := Finset.card_le_card hhap
  have hLS : σ.image lab = sgnSet σ := (Finset.eq_of_subset_of_card_le hhap (by omega)).symm
  have hfac := facet_iff_outer hm hσs.nonempty hσs.consistent (m := m)
  rw [card_adj, card_up hσ, card_down hσ, card_ant hanti hσ,
    card_ext hm hσs hσg hLcons hhap (by omega), Finset.filter_erase_image_superset_eq_empty hc.le,
    Finset.card_empty, hLS]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd ⟨hfac.1 h1, hc⟩ h2
  · exact absurd (hfac.2 h2.1) h1
  · rfl

open Classical in
/-- A happy simplex with one point more than signs and injective labels has one up neighbour and,
unless it is the origin, one down neighbour. -/
lemma degree_eq_of_injOn (hm : 1 ≤ m)
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    (hno : ∀ σ ⊆ grid m, IsKSimplex σ → ∀ x ∈ σ, ∀ y ∈ σ, lab y ≠ flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) (hc : σ.card = (sgnSet σ).card + 1)
    (hLc : (σ.image lab).card = σ.card) :
    ((happy m lab).filter (Adj m lab σ)).card = if σ = {0} then 1 else 2 := by
  obtain ⟨hσg, hσs, hhap⟩ := mem_happy.1 hσ
  have hLcons := consistent_image_lab hno hσ
  have hinj : Set.InjOn lab σ := Finset.injOn_of_card_image_eq hLc
  have hd : ((σ.image lab) \ (sgnSet σ)).card = 1 := by
    rw [Finset.card_sdiff_of_subset hhap]; omega
  obtain ⟨l, hl⟩ := Finset.card_eq_one.1 hd
  have hlmem : l ∈ (σ.image lab) \ (sgnSet σ) := by rw [hl]; exact Finset.mem_singleton_self l
  obtain ⟨hlL, hlS⟩ := Finset.mem_sdiff.1 hlmem
  rw [card_adj, card_up hσ, card_down hσ, card_ant hanti hσ,
    if_neg (fun h ↦ by have := h.2; omega), add_zero, card_ext hm hσs hσg hLcons hhap hLc.symm,
    if_pos (facet_of_insert (m := m) hlL hLcons (forall_notMem_of_consistent hLcons hhap hlL hlS))]
  by_cases hσ0 : σ = {0}
  · subst hσ0
    rw [if_pos rfl, Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v hv h ↦ ?_)]
    rw [Finset.mem_singleton.1 hv, Finset.erase_singleton] at h
    exact Finset.not_nonempty_empty h.1
  · have h2 : 2 ≤ σ.card := by have := hσs.one_le_card_sgnSet hσ0; omega
    rw [if_neg hσ0, Finset.filter_erase_image_superset_eq_of_injOn hinj hhap h2,
      Finset.card_filter_notMem_eq_one hinj hhap (by omega)]

open Classical in
/-- A happy simplex with one point more than signs and a repeated label has two down neighbours:
the two points carrying the repeated label. -/
lemma degree_eq_two_of_image_eq (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) →
      lab (-x) = flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) (hc : σ.card = (sgnSet σ).card + 1)
    (hLc : (σ.image lab).card = (sgnSet σ).card) :
    ((happy m lab).filter (Adj m lab σ)).card = 2 := by
  obtain ⟨-, -, hhap⟩ := mem_happy.1 hσ
  have hLS : σ.image lab = sgnSet σ := (Finset.eq_of_subset_of_card_le hhap (by omega)).symm
  have hP : ((grid m).filter fun p ↦ p ∉ σ ∧ IsKSimplex (insert p σ) ∧
      sgnSet (insert p σ) ⊆ (σ.image lab)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p - ⟨hp, hps, hsub⟩
    have := hps.card_le_of_sgnSet_subset hsub
    rw [Finset.card_insert_of_notMem hp] at this
    omega
  rw [card_adj, card_up hσ, card_down hσ, card_ant hanti hσ,
    if_neg (fun h ↦ by have := h.2; omega), add_zero, hP,
    Finset.filter_erase_image_superset_eq_of_image_eq hLS,
    Finset.card_filter_exists_ne_eq_eq_two (by omega)]

open Classical in
/-- **Degrees in the graph of happy simplices.** Without complementary labels in any simplex, the
origin has degree one and every other happy simplex has degree two. -/
lemma degree_eq (hm : 1 ≤ m)
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x))
    (hno : ∀ σ ⊆ grid m, IsKSimplex σ → ∀ x ∈ σ, ∀ y ∈ σ, lab y ≠ flipL (lab x))
    {σ : Finset (Fin n → ℤ)} (hσ : σ ∈ happy m lab) :
    ((happy m lab).filter (Adj m lab σ)).card = if σ = {0} then 1 else 2 := by
  obtain ⟨-, hσs, hhap⟩ := mem_happy.1 hσ
  have hLc : (σ.image lab).card ≤ σ.card := Finset.card_image_le
  have hcS : σ.card ≤ (sgnSet σ).card + 1 := hσs.card_le_sgnSet
  have hSL : (sgnSet σ).card ≤ (σ.image lab).card := Finset.card_le_card hhap
  rcases (by omega : σ.card = (sgnSet σ).card ∨ σ.card = (sgnSet σ).card + 1) with hc | hc
  · rw [degree_eq_two_of_card_eq hm hanti hno hσ hc, if_neg]
    rintro rfl
    simp [sgnSet_zero] at hc
  rcases (by omega : (σ.image lab).card = σ.card ∨ (σ.image lab).card = (sgnSet σ).card)
      with hLc' | hLc'
  · exact degree_eq_of_injOn hm hanti hno hσ hc hLc'
  · rw [degree_eq_two_of_image_eq hanti hσ hc hLc', if_neg]
    rintro rfl
    rw [Finset.image_singleton, Finset.card_singleton, sgnSet_zero, Finset.card_empty] at hLc'
    omega

end Degree

section Tucker

variable {m : ℕ}

lemma ant_symm {σ τ : Finset (Fin n → ℤ)} (h : Ant m σ τ) : Ant m τ σ := by
  obtain ⟨rfl, ⟨i, hi⟩, hc⟩ := h
  refine ⟨(image_neg_image_neg σ).symm, ⟨i, ?_⟩, ?_⟩
  · rcases hi with hi | hi
    · right
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp [hi x hx]
    · left
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
      simp [hi x hx]
  · rw [card_image_neg, card_sgnSet_neg]
    exact hc

/-- Adjacency of happy simplices is symmetric. -/
lemma adj_symm {lab : (Fin n → ℤ) → Fin n × Bool} {σ τ : Finset (Fin n → ℤ)}
    (h : Adj m lab σ τ) : Adj m lab τ σ := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr (ant_symm h))

/-- For `m ≥ 1` no happy simplex is adjacent to itself. -/
lemma not_adj_self (hm : 1 ≤ m) {lab : (Fin n → ℤ) → Fin n × Bool} {σ : Finset (Fin n → ℤ)}
    (hσ : σ ∈ happy m lab) : ¬ Adj m lab σ σ := by
  intro h
  obtain ⟨-, hs, -⟩ := mem_happy.1 hσ
  rcases h with ⟨p, hp, heq, -⟩ | ⟨p, hp, heq, -⟩ | ⟨heq, ⟨i, hi⟩, -⟩
  · exact hp (heq ▸ Finset.mem_insert_self p σ)
  · exact hp (heq ▸ Finset.mem_insert_self p σ)
  · obtain ⟨x, hx⟩ := hs.nonempty
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (heq ▸ hx : x ∈ σ.image Neg.neg)
    rcases hi with hi | hi
    · have h1 := hi x hx
      have h2 := hi y hy
      rw [← hyx] at h1
      simp only [Pi.neg_apply] at h1
      omega
    · have h1 := hi x hx
      have h2 := hi y hy
      rw [← hyx] at h1
      simp only [Pi.neg_apply] at h1
      omega

/-- The origin is a happy simplex. -/
lemma zero_mem_happy {lab : (Fin n → ℤ) → Fin n × Bool} :
    ({0} : Finset (Fin n → ℤ)) ∈ happy m lab := by
  refine mem_happy.2 ⟨?_, ⟨Finset.singleton_nonempty 0, ?_, ?_⟩, ?_⟩
  · rw [Finset.singleton_subset_iff, mem_grid]
    intro i
    simp only [Pi.zero_apply]
    omega
  · simp
  · simp
  · rw [sgnSet_zero]
    exact Finset.empty_subset _

lemma card_filter_univ_subtype {α : Type*} {s : Finset α} (p : α → Prop) [DecidablePred p] :
    (univ.filter fun a : s ↦ p a.1).card = (s.filter p).card := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp [and_comm]

open Classical in
/-- Tucker's lemma for a nondegenerate grid (`1 ≤ m`); see `Tucker.tucker` for all `m`. -/
theorem tucker_of_one_le (hm : 1 ≤ m) (lab : (Fin n → ℤ) → Fin n × Bool)
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x)) :
    ∃ σ ⊆ grid m, IsKSimplex σ ∧ ∃ x ∈ σ, ∃ y ∈ σ, lab y = flipL (lab x) := by
  by_contra hcon
  have hno : ∀ σ ⊆ grid m, IsKSimplex σ → ∀ x ∈ σ, ∀ y ∈ σ, lab y ≠ flipL (lab x) :=
    fun σ hσ hs x hx y hy h ↦ hcon ⟨σ, hσ, hs, x, hx, y, hy, h⟩
  let G : SimpleGraph {σ // σ ∈ happy m lab} :=
    { Adj := fun a b ↦ Adj m lab a.1 b.1
      symm := ⟨fun _ _ h ↦ adj_symm h⟩
      loopless := ⟨fun a h ↦ not_adj_self hm a.2 h⟩ }
  have hdeg : ∀ a, G.degree a = if a.1 = {0} then 1 else 2 := by
    intro a
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
      ← degree_eq hm hanti hno a.2]
    exact card_filter_univ_subtype (s := happy m lab) (Adj m lab a.1)
  obtain ⟨w, hw, hodd⟩ :=
    G.exists_ne_odd_degree_of_exists_odd_degree ⟨{0}, zero_mem_happy⟩ (by rw [hdeg]; simp)
  rw [hdeg, if_neg fun h ↦ hw (Subtype.ext h)] at hodd
  exact Nat.not_odd_iff_even.2 even_two hodd

/-- **Tucker's lemma** for the Kuhn triangulation of the cube `[-m, m]ⁿ`: if antipodal boundary
points carry complementary labels, some Kuhn simplex of the grid contains two points with
complementary labels. For `m = 0` the hypothesis is contradictory: the origin is its own antipode
and lies on the boundary, so its label would equal its complement. -/
theorem tucker (lab : (Fin n → ℤ) → Fin n × Bool)
    (hanti : ∀ x ∈ grid m, (∃ i, x i = m ∨ x i = -(m : ℤ)) → lab (-x) = flipL (lab x)) :
    ∃ σ ⊆ grid m, IsKSimplex σ ∧ ∃ x ∈ σ, ∃ y ∈ σ, lab y = flipL (lab x) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h := hanti 0 (mem_grid.2 fun j ↦ by simp) ⟨(lab 0).1, Or.inl (by simp)⟩
    rw [neg_zero] at h
    exact absurd (congrArg Prod.snd h) (by simp [flipL])
  · exact tucker_of_one_le hm lab hanti

end Tucker

end Tucker
