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
import FormalConjectures.ScottishBook.«67»

/-!
# Scottish Book Problem 67: both games on an arbitrary infinite set

Proofs of `ScottishBook67.scottish_book_67.parts.one` and `.parts.two` (positive answers of the
statement file), with our own strategy generalising the countable one in `ScottishBook67.lean`.
Well-order `α`. For a set `X` and `x ∈ X`, let `blockPos X x` be the number of elements `y < x`
of `X` with only finitely many elements of `X` between `y` and `x` (always finite). Player `A`
keeps the elements with odd `blockPos` (game 1) or even `blockPos` (game 2); both parts have the
cardinality of `X`, because the successor in `X` changes the parity of `blockPos` and is
injective. A point `x` with `blockPos X x ≥ 1` has a predecessor `z` in `X` with nothing of `X`
between `z` and `x` and `blockPos X z = blockPos X x - 1`. In game 1 a point surviving all moves
would give, at each move of `A`, a predecessor `z` that `A` discards, and these predecessors
decrease strictly; in game 2 a point never covered gives predecessors that `A`
covers, again strictly decreasing. Both contradict the well-ordering.
-/

open ScottishBook67 Cardinal Set

namespace Funktor.ScottishBook67General

section Order

variable {α : Type} [LinearOrder α] [WellFoundedLT α]

/-- The elements of `X` below `x` with finitely many elements of `X` in between. -/
def blockPred (X : Set α) (x : α) : Set α := {y | y ∈ X ∧ y < x ∧ (X ∩ Ioo y x).Finite}

/-- The number of such elements. -/
noncomputable def blockPos (X : Set α) (x : α) : ℕ := (blockPred X x).ncard

lemma fb_finite (X : Set α) (x : α) : (blockPred X x).Finite := by
  by_contra h
  obtain ⟨y₀, hy₀, hmin⟩ := wellFounded_lt.has_min (blockPred X x) (Set.Infinite.nonempty h)
  apply h
  refine (hy₀.2.2.union (finite_singleton y₀)).subset fun y hy ↦ ?_
  rcases eq_or_ne y y₀ with rfl | hne
  · exact Or.inr rfl
  · exact Or.inl ⟨hy.1, lt_of_le_of_ne (not_lt.mp (hmin y hy)) (Ne.symm hne), hy.2.1⟩

/-- A point with `blockPos ≥ 1` has an immediate predecessor in `X`, with `blockPos` one less. -/
lemma exists_pred {X : Set α} {x : α} (hm : 0 < blockPos X x) :
    ∃ z ∈ X, z < x ∧ X ∩ Ioo z x = ∅ ∧ blockPos X z + 1 = blockPos X x := by
  have hfin := fb_finite X x
  have hne : (blockPred X x).Nonempty :=
    Set.nonempty_of_ncard_ne_zero (by unfold blockPos at hm; omega)
  set s := hfin.toFinset
  have hsne : s.Nonempty := by simpa [s] using hne
  set z := s.max' hsne
  have hz : z ∈ blockPred X x := by simpa [s] using s.max'_mem hsne
  have hzmax : ∀ y ∈ blockPred X x, y ≤ z := fun y hy ↦ s.le_max' y (by simpa [s] using hy)
  have hgap : X ∩ Ioo z x = ∅ := by
    ext w
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro hwX hzw hwx
    have hw : w ∈ blockPred X x :=
      ⟨hwX, hwx, hz.2.2.subset fun v hv ↦ ⟨hv.1, hzw.trans hv.2.1, hv.2.2⟩⟩
    exact absurd (hzmax w hw) (not_le.mpr hzw)
  have hfbz : blockPred X x = insert z (blockPred X z) := by
    ext y
    constructor
    · rintro ⟨hyX, hyx, hyfin⟩
      rcases eq_or_ne y z with rfl | hyz
      · exact mem_insert _ _
      · have hyz' : y < z := lt_of_le_of_ne (hzmax y ⟨hyX, hyx, hyfin⟩) hyz
        exact Or.inr ⟨hyX, hyz', hyfin.subset fun v hv ↦ ⟨hv.1, hv.2.1, hv.2.2.trans hz.2.1⟩⟩
    · rintro (rfl | ⟨hyX, hyz, hyfin⟩)
      · exact hz
      · refine ⟨hyX, hyz.trans hz.2.1, (hyfin.union (finite_singleton z)).subset fun v hv ↦ ?_⟩
        rcases lt_trichotomy v z with hvz | rfl | hvz
        · exact Or.inl ⟨hv.1, hv.2.1, hvz⟩
        · exact Or.inr rfl
        · have : v ∈ X ∩ Ioo z x := ⟨hv.1, hvz, hv.2.2⟩
          rw [hgap] at this
          exact this.elim
  have hznot : z ∉ blockPred X z := fun h ↦ lt_irrefl _ h.2.1
  refine ⟨z, hz.1, hz.2.1, hgap, ?_⟩
  unfold blockPos
  rw [hfbz, ncard_insert_of_notMem hznot (fb_finite X z)]

/-- A point of `X` that is not the largest has an immediate successor, with `blockPos` one more. -/
lemma exists_succ {X : Set α} {x : α} (hx : x ∈ X) (hne : (X ∩ Ioi x).Nonempty) :
    ∃ w ∈ X, x < w ∧ X ∩ Ioo x w = ∅ ∧ blockPos X w = blockPos X x + 1 := by
  obtain ⟨w, hw, hwmin⟩ := wellFounded_lt.has_min (X ∩ Ioi x) hne
  have hgap : X ∩ Ioo x w = ∅ := by
    ext v
    simp only [mem_inter_iff, mem_Ioo, mem_empty_iff_false, iff_false, not_and]
    intro hvX hxv hvw
    exact hwmin v ⟨hvX, hxv⟩ hvw
  have hfbw : blockPred X w = insert x (blockPred X x) := by
    ext y
    constructor
    · rintro ⟨hyX, hyw, hyfin⟩
      rcases eq_or_ne y x with rfl | hyx
      · exact mem_insert _ _
      · have hyx' : y < x := by
          rcases lt_trichotomy y x with h | h | h
          · exact h
          · exact absurd h hyx
          · exact absurd hyw (not_lt.mpr (not_lt.mp (hwmin y ⟨hyX, h⟩)))
        exact Or.inr ⟨hyX, hyx', hyfin.subset fun v hv ↦ ⟨hv.1, hv.2.1, hv.2.2.trans hw.2⟩⟩
    · rintro (rfl | ⟨hyX, hyx, hyfin⟩)
      · exact ⟨hx, hw.2, by rw [hgap]; exact finite_empty⟩
      · refine ⟨hyX, hyx.trans hw.2, (hyfin.union (finite_singleton x)).subset fun v hv ↦ ?_⟩
        rcases lt_trichotomy v x with hvx | rfl | hvx
        · exact Or.inl ⟨hv.1, hv.2.1, hvx⟩
        · exact Or.inr rfl
        · have : v ∈ X ∩ Ioo x w := ⟨hv.1, hvx, hv.2.2⟩
          rw [hgap] at this
          exact this.elim
  refine ⟨w, hw.1, hw.2, hgap, ?_⟩
  unfold blockPos
  rw [hfbw, ncard_insert_of_notMem (fun h ↦ lt_irrefl _ h.2.1) (fb_finite X x)]

/-- The elements of `X` with odd `blockPos`. -/
def oddPart (X : Set α) : Set α := {x | x ∈ X ∧ Odd (blockPos X x)}

/-- The elements of `X` with even `blockPos`. -/
def evenPart (X : Set α) : Set α := {x | x ∈ X ∧ Even (blockPos X x)}

/-- The part with a given parity is at most one larger than the other part. -/
lemma mk_part_le (X : Set α) (p : ℕ → Prop) (hp : ∀ n, p n → ¬ p (n + 1)) :
    #{x | x ∈ X ∧ p (blockPos X x)} ≤ #{x | x ∈ X ∧ ¬ p (blockPos X x)} + 1 := by
  set A := {x | x ∈ X ∧ p (blockPos X x)}
  set B := {x | x ∈ X ∧ ¬ p (blockPos X x)}
  set A' := {x | x ∈ A ∧ (X ∩ Ioi x).Nonempty}
  set M := {x | x ∈ X ∧ X ∩ Ioi x = ∅}
  have hsucc : ∀ x : A', ∃ w ∈ X, (x : α) < w ∧ X ∩ Ioo (x : α) w = ∅ ∧
      blockPos X w = blockPos X x + 1 :=
    fun x ↦ exists_succ x.2.1.1 x.2.2
  choose w hwX hxw hgap hm using hsucc
  have hf : ∀ x : A', w x ∈ B := fun x ↦ ⟨hwX x, by rw [hm x]; exact hp _ x.2.1.2⟩
  have hinj : Function.Injective fun x : A' ↦ (⟨w x, hf x⟩ : B) := by
    intro x x' h
    have hw : w x = w x' := congrArg Subtype.val h
    apply Subtype.ext
    rcases lt_trichotomy (x : α) x' with hlt | heq | hlt
    · have : (x' : α) ∈ X ∩ Ioo (x : α) (w x) := ⟨x'.2.1.1, hlt, hw ▸ hxw x'⟩
      rw [hgap x] at this
      exact this.elim
    · exact heq
    · have : (x : α) ∈ X ∩ Ioo (x' : α) (w x') := ⟨x.2.1.1, hlt, hw ▸ hxw x⟩
      rw [hgap x'] at this
      exact this.elim
  have hM : #M ≤ 1 := by
    rw [Cardinal.mk_le_one_iff_set_subsingleton]
    intro a ha b hb
    by_contra hab
    rcases lt_or_gt_of_ne hab with h | h
    · have : b ∈ X ∩ Ioi a := ⟨hb.1, h⟩
      rw [ha.2] at this
      exact this
    · have : a ∈ X ∩ Ioi b := ⟨ha.1, h⟩
      rw [hb.2] at this
      exact this
  have hsub : A ⊆ A' ∪ M := fun x hx ↦ by
    by_cases h : (X ∩ Ioi x).Nonempty
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx.1, not_nonempty_iff_eq_empty.mp h⟩
  calc #A ≤ #(A' ∪ M : Set α) := mk_le_mk_of_subset hsub
    _ ≤ #A' + #M := mk_union_le _ _
    _ ≤ #B + 1 := add_le_add (mk_le_of_injective hinj) hM

lemma isHalf_parts [Infinite α] {X : Set α} (hX : #X = #α) :
    IsHalf (oddPart X) X ∧ IsHalf (evenPart X) X := by
  have hκ : ℵ₀ ≤ #α := aleph0_le_mk α
  have hO := mk_part_le X Odd fun n h ↦ by rw [Nat.odd_add_one]; exact not_not.mpr h
  have hE := mk_part_le X Even fun n h ↦ by rw [Nat.even_add_one]; exact not_not.mpr h
  have hO' : {x | x ∈ X ∧ ¬ Odd (blockPos X x)} = evenPart X := by
    ext x; simp [evenPart, Nat.not_odd_iff_even]
  have hE' : {x | x ∈ X ∧ ¬ Even (blockPos X x)} = oddPart X := by
    ext x; simp [oddPart, Nat.not_even_iff_odd]
  rw [hO'] at hO
  rw [hE'] at hE
  have hdisj : Disjoint (oddPart X) (evenPart X) := by
    rw [Set.disjoint_left]
    rintro x ⟨-, ho⟩ ⟨-, he⟩
    exact Nat.not_even_iff_odd.mpr ho he
  have hunion : oddPart X ∪ evenPart X = X := by
    ext x
    constructor
    · rintro (h | h)
      · exact h.1
      · exact h.1
    · intro hx
      rcases Nat.even_or_odd (blockPos X x) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
  have hsum : #X = #(oddPart X) + #(evenPart X) := by
    rw [← mk_union_of_disjoint hdisj, hunion]
  -- a part of `X` whose complement in `X` is at most one larger has the cardinality of `X`
  have key : ∀ P Q : Set α, P ⊆ X → #X = #P + #Q → #Q ≤ #P + 1 → #P = #X := by
    intro P Q hPX hPQ hQ
    refine le_antisymm (mk_le_mk_of_subset hPX) ?_
    by_contra hlt
    rw [not_le, hX] at hlt
    have hQ' : #Q < #α := lt_of_le_of_lt hQ (add_lt_of_lt hκ hlt (one_lt_aleph0.trans_le hκ))
    have := add_lt_of_lt hκ hlt hQ'
    rw [← hPQ, hX] at this
    exact lt_irrefl _ this
  have h1 := key _ _ (fun x hx ↦ hx.1) hsum hE
  have h2 := key _ _ (fun x hx ↦ hx.1) (hsum.trans (add_comm _ _)) hO
  have hdiff1 : X \ oddPart X = evenPart X :=
    calc X \ oddPart X = (oddPart X ∪ evenPart X) \ oddPart X := by rw [hunion]
      _ = evenPart X := by rw [Set.union_sdiff_left, hdisj.symm.sdiff_eq_left]
  have hdiff2 : X \ evenPart X = oddPart X :=
    calc X \ evenPart X = (oddPart X ∪ evenPart X) \ evenPart X := by rw [hunion]
      _ = oddPart X := by rw [Set.union_sdiff_right, hdisj.sdiff_eq_left]
  exact ⟨⟨fun x hx ↦ hx.1, h1, by rw [hdiff1, h2]⟩, ⟨fun x hx ↦ hx.1, h2, by rw [hdiff2, h1]⟩⟩

/-- `A`'s strategy in game (1): keep the odd part of the last set. -/
noncomputable def σ₁ (l : List (Set α)) : Set α := oddPart (l.getLast?.getD univ)

/-- `A`'s strategy in game (2): take the even part of the uncovered set. -/
noncomputable def σ₂ (l : List (Set α)) : Set α := evenPart (l.getLast?.getD univ)

lemma odd_pred {X : Set α} {x : α} (hodd : Odd (blockPos X x)) :
    ∃ z ∈ X, z < x ∧ X ∩ Ioo z x = ∅ ∧ Even (blockPos X z) := by
  obtain ⟨z, hzX, hzx, hgap, hmz⟩ := exists_pred hodd.pos
  refine ⟨z, hzX, hzx, hgap, ?_⟩
  rw [← hmz, Nat.odd_add_one] at hodd
  exact Nat.not_odd_iff_even.mp hodd

lemma wins_one : WinsGameOne (σ₁ (α := α)) := by
  intro E _ hA hB
  by_contra hne
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hxk : ∀ k, x ∈ E k := mem_iInter.mp hx
  have hstep : ∀ k, Even k → E (k + 1) = oddPart (E k) := fun k hk ↦ by
    rw [hA k hk, σ₁, List.range_succ, List.map_append]
    simp
  have hpred : ∀ j, ∃ z ∈ E (2 * j), z < x ∧ E (2 * j) ∩ Ioo z x = ∅ ∧
      z ∉ oddPart (E (2 * j)) := by
    intro j
    have hodd : Odd (blockPos (E (2 * j)) x) := by
      have := hxk (2 * j + 1)
      rw [hstep (2 * j) (even_two_mul j)] at this
      exact this.2
    obtain ⟨z, hzX, hzx, hgap, hev⟩ := odd_pred hodd
    exact ⟨z, hzX, hzx, hgap, fun hz ↦ Nat.not_even_iff_odd.mpr hz.2 hev⟩
  choose z hz using hpred
  have hdec : ∀ j, z (j + 1) < z j := by
    intro j
    obtain ⟨-, -, hgap, hznot⟩ := hz j
    obtain ⟨hzX', hzx', -, -⟩ := hz (j + 1)
    have hin : z (j + 1) ∈ oddPart (E (2 * j)) := by
      rw [← hstep (2 * j) (even_two_mul j)]
      refine (hB (2 * j + 1) (by simp)).1 ?_
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
      exact hzX'
    rcases lt_trichotomy (z (j + 1)) (z j) with h | h | h
    · exact h
    · exact absurd (h ▸ hin) hznot
    · have : z (j + 1) ∈ E (2 * j) ∩ Ioo (z j) x := ⟨hin.1, h, hzx'⟩
      rw [hgap] at this
      exact this.elim
  exact not_strictAnti_of_wellFoundedLT z (strictAnti_nat_of_succ_lt hdec)

omit [LinearOrder α] [WellFoundedLT α] in
lemma rest_succ (F : ℕ → Set α) (k : ℕ) : rest F (k + 1) = rest F k \ F k := by
  ext y
  simp only [rest, mem_sdiff, mem_univ, mem_iUnion, true_and, not_exists]
  constructor
  · intro h
    exact ⟨fun j hj ↦ h j (by omega), h k (by omega)⟩
  · rintro ⟨h1, h2⟩ j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · exact h1 j h
    · exact h2

lemma wins_two : WinsGameTwo (σ₂ (α := α)) := by
  intro F hA _
  by_contra hne
  obtain ⟨x, hx⟩ : ∃ x, x ∉ ⋃ k, F k := by
    by_contra h
    push Not at h
    exact hne (eq_univ_of_forall h)
  have hxF : ∀ k, x ∉ F k := fun k h ↦ hx (mem_iUnion.mpr ⟨k, h⟩)
  have hrest : ∀ k, x ∈ rest F k := fun k ↦ by
    simp only [rest, mem_sdiff, mem_univ, mem_iUnion, true_and, not_exists]
    exact fun j _ ↦ hxF j
  have hstep : ∀ k, Even k → F k = evenPart (rest F k) := fun k hk ↦ by
    rw [hA k hk, σ₂]
    simp
  have hpred : ∀ j, ∃ z ∈ rest F (2 * j), z < x ∧ rest F (2 * j) ∩ Ioo z x = ∅ ∧
      z ∈ F (2 * j) := by
    intro j
    have hodd : Odd (blockPos (rest F (2 * j)) x) := by
      have h := hxF (2 * j)
      rw [hstep (2 * j) (even_two_mul j)] at h
      exact Nat.not_even_iff_odd.mp fun he ↦ h ⟨hrest _, he⟩
    obtain ⟨z, hzX, hzx, hgap, hev⟩ := odd_pred hodd
    exact ⟨z, hzX, hzx, hgap, by rw [hstep (2 * j) (even_two_mul j)]; exact ⟨hzX, hev⟩⟩
  choose z hz using hpred
  have hdec : ∀ j, z (j + 1) < z j := by
    intro j
    obtain ⟨-, -, hgap, hzF⟩ := hz j
    obtain ⟨hzX', hzx', -, -⟩ := hz (j + 1)
    have hin : z (j + 1) ∈ rest F (2 * j) \ F (2 * j) := by
      rw [← rest_succ]
      have : z (j + 1) ∈ rest F (2 * j + 1 + 1) := by
        rw [show 2 * j + 1 + 1 = 2 * (j + 1) by ring]
        exact hzX'
      rw [rest_succ] at this
      exact this.1
    rcases lt_trichotomy (z (j + 1)) (z j) with h | h | h
    · exact h
    · exact absurd (h ▸ hzF) hin.2
    · have : z (j + 1) ∈ rest F (2 * j) ∩ Ioo (z j) x := ⟨hin.1, h, hzx'⟩
      rw [hgap] at this
      exact this.elim
  exact not_strictAnti_of_wellFoundedLT z (strictAnti_nat_of_succ_lt hdec)

lemma legal₁ [Infinite α] : IsLegal (σ₁ (α := α)) := fun l X hX ↦ by
  rw [σ₁]
  simpa using (isHalf_parts hX).1

lemma legal₂ [Infinite α] : IsLegal (σ₂ (α := α)) := fun l X hX ↦ by
  rw [σ₂]
  simpa using (isHalf_parts hX).2

end Order

theorem scottish_book_67_parts_one : type_of% ScottishBook67.scottish_book_67.parts.one := by
  intro α _
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT α := ⟨(inferInstance : IsWellOrder α WellOrderingRel).wf⟩
  exact ⟨σ₁, legal₁, wins_one⟩

theorem scottish_book_67_parts_two : type_of% ScottishBook67.scottish_book_67.parts.two := by
  intro α _
  let _ : LinearOrder α := IsWellOrder.linearOrder WellOrderingRel
  have : WellFoundedLT α := ⟨(inferInstance : IsWellOrder α WellOrderingRel).wf⟩
  exact ⟨σ₂, legal₂, wins_two⟩

end Funktor.ScottishBook67General
