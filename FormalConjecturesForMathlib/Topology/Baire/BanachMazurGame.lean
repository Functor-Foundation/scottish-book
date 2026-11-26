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

public import Mathlib.Topology.GDelta.Basic
public import FormalConjecturesForMathlib.Data.Set.Pairwise.MaximalDisjoint
public import FormalConjecturesForMathlib.Topology.Baire.NowhereDense

/-!
# The Banach–Mazur game and Oxtoby's theorem

In the Banach–Mazur game with target `A ⊆ X` on a topological space `X`, the players alternately
choose nonempty open sets `U₀ ⊇ V₀ ⊇ U₁ ⊇ V₁ ⊇ ⋯`: player I chooses the `Uₙ`, player II the `Vₙ`.
Player II wins if `⋂ₙ Vₙ ⊆ A`. The game was proposed by Mazur (Problem 43 of the Scottish Book).
Banach announced (1935) that II has a winning strategy iff `A` is comeagre; the first published
proof, valid in every topological space, is Oxtoby's (1957).

We encode a strategy of II as a function `σ` from the list of I's moves so far to II's answer.

## Main definitions

* `BanachMazur.history u n`: the first `n` moves `[u 0, …, u (n - 1)]` of player I;
* `BanachMazur.IsStrategy σ`: `σ` answers every nonempty open move with a nonempty open subset;
* `BanachMazur.IsPlay σ u`: the moves `u` of I are legal against `σ`;
* `BanachMazur.IsWinning σ A`: every play against `σ` ends inside `A`.

## Main results

* `BanachMazur.exists_isWinning_iff_isMeagre_compl` (Oxtoby): player II has a winning strategy
  iff `Aᶜ` is meagre;
* `BanachMazur.exists_isWinning_iff_mem_residual`: the same with `A ∈ residual X`.

The core of the hard half is `BanachMazur.mem_of_mem_iInter_tree`: a point in every level of
Oxtoby's tree of disjoint answers lies on a single branch, which is a play against `σ`. Its steps
are `BanachMazur.answer_concat_subset` (answers shrink along a play),
`BanachMazur.eq_of_mem_tree_of_mem_answer` (positions of one depth whose answers meet coincide),
`BanachMazur.history_eq_of_succ` (a sequence of positions growing by one move is a history) and
`BanachMazur.isPlay_of_forall_mem_moves` (moves legal along their history form a play).

## References

* J. C. Oxtoby, *The Banach–Mazur game and Banach category theorem*, Contributions to the Theory
  of Games III, Ann. of Math. Stud. 39 (1957), 159–163.
-/

@[expose] public section

open Set

namespace BanachMazur

variable {X : Type*}

/-- The first `n` moves `[u 0, …, u (n - 1)]` of player I. -/
def history (u : ℕ → Set X) : ℕ → List (Set X)
  | 0 => []
  | n + 1 => history u n ++ [u n]

@[simp] theorem history_zero (u : ℕ → Set X) : history u 0 = [] := rfl

theorem history_succ (u : ℕ → Set X) (n : ℕ) : history u (n + 1) = history u n ++ [u n] := rfl

@[simp] theorem length_history (u : ℕ → Set X) (n : ℕ) : (history u n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history_succ, ih]

/-- If the positions `L n` start at `[]` and grow by `u n` at each step, they are the histories
of `u`. -/
theorem history_eq_of_succ {u : ℕ → Set X} {L : ℕ → List (Set X)} (h0 : L 0 = [])
    (h : ∀ n, L (n + 1) = L n ++ [u n]) (n : ℕ) : history u n = L n := by
  induction n with
  | zero => exact h0.symm
  | succ n ih => rw [history_succ, ih, h]

/-- II's last answer at the position `l`, with the whole space at the empty position. -/
def answer (σ : List (Set X) → Set X) (l : List (Set X)) : Set X := if l = [] then univ else σ l

@[simp] theorem answer_nil (σ : List (Set X) → Set X) : answer σ [] = univ := by simp [answer]

@[simp] theorem answer_concat (σ : List (Set X) → Set X) (l : List (Set X)) (U : Set X) :
    answer σ (l ++ [U]) = σ (l ++ [U]) := by simp [answer]

variable [TopologicalSpace X]

/-- A strategy of player II: to every nonempty open last move `U` of player I it answers with a
nonempty open subset of `U`. -/
def IsStrategy (σ : List (Set X) → Set X) : Prop :=
  ∀ l U, IsOpen U → U.Nonempty →
    IsOpen (σ (l ++ [U])) ∧ (σ (l ++ [U])).Nonempty ∧ σ (l ++ [U]) ⊆ U

/-- The moves `u` of player I are legal against the strategy `σ` of player II: each `u n` is
nonempty and open and `u (n + 1)` lies inside the previous answer of II. -/
def IsPlay (σ : List (Set X) → Set X) (u : ℕ → Set X) : Prop :=
  ∀ n, IsOpen (u n) ∧ (u n).Nonempty ∧ u (n + 1) ⊆ σ (history u (n + 1))

/-- The strategy `σ` wins the game with target `A`: the moves of II along every legal play
intersect inside `A`. -/
def IsWinning (σ : List (Set X) → Set X) (A : Set X) : Prop :=
  ∀ u, IsPlay σ u → ⋂ n, σ (history u (n + 1)) ⊆ A

/-- If `Aᶜ` is meagre, player II wins by avoiding the `n`-th closed nowhere dense set of a cover
of `Aᶜ` at the `n`-th move. -/
theorem exists_isWinning_of_isMeagre_compl {A : Set X} (hA : IsMeagre Aᶜ) :
    ∃ σ, IsStrategy σ ∧ IsWinning σ A := by
  obtain ⟨F, hF, hAF⟩ := hA.exists_isClosed_isNowhereDense_subset_iUnion
  refine ⟨fun l ↦ l.getLastD univ \ F (l.length - 1), fun l U hU hne ↦ ?_, fun u _ x hx ↦ ?_⟩
  · simp only [List.getLastD_concat, List.length_append, List.length_singleton,
      Nat.add_sub_cancel]
    refine ⟨hU.sdiff (hF _).1, ?_, sdiff_subset⟩
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have := interior_maximal h hU
    rw [((hF _).1.isNowhereDense_iff).1 (hF _).2] at this
    exact hne.ne_empty (subset_empty_iff.1 this)
  · by_contra hxA
    obtain ⟨k, hk⟩ := mem_iUnion.1 (hAF hxA)
    have := mem_iInter.1 hx k
    simp only [history_succ, List.getLastD_concat, List.length_append, length_history,
      List.length_singleton, Nat.add_sub_cancel] at this
    exact this.2 hk

section Oxtoby

variable (σ : List (Set X) → Set X)

/-- The legal moves of player I at the position `l`. -/
def moves (l : List (Set X)) : Set (Set X) := {U | IsOpen U ∧ U.Nonempty ∧ U ⊆ answer σ l}

/-- Oxtoby's tree of positions: at each position `l` of depth `n`, player I may only continue with
the moves in `E l`. -/
def tree (E : List (Set X) → Set (Set X)) : ℕ → Set (List (Set X))
  | 0 => {[]}
  | n + 1 => {m | ∃ l ∈ tree E n, ∃ U ∈ E l, m = l ++ [U]}

variable {σ} {E : List (Set X) → Set (Set X)}

theorem isOpen_answer_of_mem_tree (hσ : IsStrategy σ) (hE : ∀ l, E l ⊆ moves σ l) :
    ∀ {n l}, l ∈ tree E n → IsOpen (answer σ l)
  | 0, l, hl => by rw [show l = [] from hl, answer_nil]; exact isOpen_univ
  | n + 1, _, ⟨l, _, U, hU, rfl⟩ => by
    rw [answer_concat]; exact (hσ l U (hE l hU).1 (hE l hU).2.1).1

theorem pairwiseDisjoint_tree (hσ : IsStrategy σ) (hE : ∀ l, E l ⊆ moves σ l)
    (hEd : ∀ l, (E l).PairwiseDisjoint fun U ↦ σ (l ++ [U])) :
    ∀ n, (tree E n).PairwiseDisjoint (answer σ)
  | 0 => fun l hl l' hl' hne ↦ (hne (by rw [show l = [] from hl, show l' = [] from hl'])).elim
  | n + 1 => by
    rintro _ ⟨l, hl, U, hU, rfl⟩ _ ⟨l', hl', U', hU', rfl⟩ hne
    simp only [Function.onFun, answer_concat]
    by_cases hll : l = l'
    · subst hll
      exact hEd l hU hU' fun h ↦ hne (by rw [h])
    · refine (pairwiseDisjoint_tree hσ hE hEd n hl hl' hll).mono ?_ ?_
      · exact (hσ l U (hE l hU).1 (hE l hU).2.1).2.2.trans (hE l hU).2.2
      · exact (hσ l' U' (hE l' hU').1 (hE l' hU').2.1).2.2.trans (hE l' hU').2.2

theorem dense_tree (hσ : IsStrategy σ) (hE : ∀ l, E l ⊆ moves σ l)
    (hEmax : ∀ l, ∀ c ∈ moves σ l, (σ (l ++ [c])).Nonempty →
      ∃ m ∈ E l, (σ (l ++ [c]) ∩ σ (l ++ [m])).Nonempty) :
    ∀ n, Dense (⋃ l ∈ tree E n, answer σ l)
  | 0 => by simp [tree]
  | n + 1 => by
    rw [dense_iff_inter_open]
    intro W hW hWne
    obtain ⟨x, hxW, hx⟩ := (dense_iff_inter_open.1 (dense_tree hσ hE hEmax n)) W hW hWne
    obtain ⟨l, hl, hxl⟩ := mem_iUnion₂.1 hx
    have hc : W ∩ answer σ l ∈ moves σ l :=
      ⟨hW.inter (isOpen_answer_of_mem_tree hσ hE hl), ⟨x, hxW, hxl⟩, inter_subset_right⟩
    obtain ⟨-, hne, hsub⟩ := hσ l _ hc.1 hc.2.1
    obtain ⟨m, hm, y, hy1, hy2⟩ := hEmax l _ hc hne
    exact ⟨y, (hsub hy1).1, mem_iUnion₂.2 ⟨l ++ [m], ⟨l, hl, m, hm, rfl⟩, by rwa [answer_concat]⟩⟩

/-- II's answer to a legal move `U` at the position `l` lies inside II's previous answer. -/
theorem answer_concat_subset (hσ : IsStrategy σ) {l : List (Set X)} {U : Set X}
    (hU : U ∈ moves σ l) : answer σ (l ++ [U]) ⊆ answer σ l := by
  rw [answer_concat]
  exact (hσ l U hU.1 hU.2.1).2.2.trans hU.2.2

/-- Two positions of the same depth of Oxtoby's tree whose answers share a point are equal. -/
theorem eq_of_mem_tree_of_mem_answer (hσ : IsStrategy σ) (hE : ∀ l, E l ⊆ moves σ l)
    (hEd : ∀ l, (E l).PairwiseDisjoint fun U ↦ σ (l ++ [U])) {n : ℕ} {l l' : List (Set X)}
    (hl : l ∈ tree E n) (hl' : l' ∈ tree E n) {x : X} (hx : x ∈ answer σ l)
    (hx' : x ∈ answer σ l') : l = l' := by
  by_contra hne
  exact disjoint_left.1 (pairwiseDisjoint_tree hσ hE hEd n hl hl' hne) hx hx'

/-- Moves of player I that are legal at each position of their own history form a play. -/
theorem isPlay_of_forall_mem_moves {u : ℕ → Set X} (h : ∀ n, u n ∈ moves σ (history u n)) :
    IsPlay σ u := fun n ↦ by
  refine ⟨(h n).1, (h n).2.1, ?_⟩
  have := (h (n + 1)).2.2
  rw [history_succ, answer_concat] at this
  rwa [history_succ]

theorem mem_of_mem_iInter_tree {A : Set X} (hσ : IsStrategy σ) (hwin : IsWinning σ A)
    (hE : ∀ l, E l ⊆ moves σ l) (hEd : ∀ l, (E l).PairwiseDisjoint fun U ↦ σ (l ++ [U]))
    {x : X} (hx : x ∈ ⋂ n, ⋃ l ∈ tree E n, answer σ l) : x ∈ A := by
  have h1 : ∀ n, ∃ l ∈ tree E n, x ∈ answer σ l := fun n ↦ by
    simpa using mem_iInter.1 hx n
  choose L hL hxL using h1
  have hstep : ∀ n, ∃ U ∈ E (L n), L (n + 1) = L n ++ [U] := by
    intro n
    obtain ⟨a, ha, U, hU, hLa⟩ := hL (n + 1)
    obtain rfl : a = L n := eq_of_mem_tree_of_mem_answer hσ hE hEd ha (hL n)
      (answer_concat_subset hσ (hE a hU) (hLa ▸ hxL (n + 1))) (hxL n)
    exact ⟨U, hU, hLa⟩
  choose u hu hLu using hstep
  have hhist := history_eq_of_succ (hL 0) hLu
  refine hwin u (isPlay_of_forall_mem_moves fun n ↦ ?_) (mem_iInter.2 fun n ↦ ?_)
  · rw [hhist]
    exact hE _ (hu n)
  · have := hxL (n + 1)
    rwa [hLu n, answer_concat, ← hLu n, ← hhist] at this

/-- **Oxtoby's theorem**, hard half: if player II has a winning strategy in the Banach–Mazur game
with target `A`, then `Aᶜ` is meagre. -/
theorem isMeagre_compl_of_isWinning {A : Set X} (hσ : IsStrategy σ) (hwin : IsWinning σ A) :
    IsMeagre Aᶜ := by
  choose E hE hEd hEmax using fun l ↦
    exists_subset_pairwiseDisjoint_forall_inter_nonempty (moves σ l) fun U ↦ σ (l ++ [U])
  have hsub : Aᶜ ⊆ ⋃ n, (⋃ l ∈ tree E n, answer σ l)ᶜ := by
    intro x hxA
    by_contra h
    exact hxA (mem_of_mem_iInter_tree hσ hwin hE hEd (mem_iInter.2 fun n ↦ by
      by_contra hn
      exact h (mem_iUnion.2 ⟨n, hn⟩)))
  refine (isMeagre_iUnion fun n ↦ ?_).mono hsub
  have hcl : IsClosed (⋃ l ∈ tree E n, answer σ l)ᶜ ∧
      IsNowhereDense (⋃ l ∈ tree E n, answer σ l)ᶜ :=
    isClosed_isNowhereDense_iff_compl.2 (by
      rw [compl_compl]
      exact ⟨isOpen_biUnion fun l hl ↦ isOpen_answer_of_mem_tree hσ hE hl,
        dense_tree hσ hE hEmax n⟩)
  exact hcl.2.isMeagre

end Oxtoby

/-- **Oxtoby's theorem** (Banach–Mazur game): in any topological space, player II has a winning
strategy in the Banach–Mazur game with target `A` iff the complement of `A` is meagre. -/
theorem exists_isWinning_iff_isMeagre_compl {A : Set X} :
    (∃ σ, IsStrategy σ ∧ IsWinning σ A) ↔ IsMeagre Aᶜ :=
  ⟨fun ⟨_, hσ, hwin⟩ ↦ isMeagre_compl_of_isWinning hσ hwin, exists_isWinning_of_isMeagre_compl⟩

/-- Player II has a winning strategy in the Banach–Mazur game with target `A` iff `A` is
comeagre. -/
theorem exists_isWinning_iff_mem_residual {A : Set X} :
    (∃ σ, IsStrategy σ ∧ IsWinning σ A) ↔ A ∈ residual X := by
  rw [exists_isWinning_iff_isMeagre_compl, IsMeagre, compl_compl]

/-- Player II can force the outcome out of `A` iff `A` is meagre. -/
theorem exists_isWinning_compl_iff_isMeagre {A : Set X} :
    (∃ σ, IsStrategy σ ∧ IsWinning σ Aᶜ) ↔ IsMeagre A := by
  rw [exists_isWinning_iff_isMeagre_compl, compl_compl]

end BanachMazur
