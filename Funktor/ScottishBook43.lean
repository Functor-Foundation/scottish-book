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
import FormalConjectures.ScottishBook.«43»
import FormalConjecturesForMathlib.Topology.Baire.BanachMazurGameOne

/-!
# Scottish Book Problem 43: Mazur's game

Proof of `ScottishBook43.scottish_book_43` (Mazur's conjecture, announced by Banach in 1935; the
first published proof is Oxtoby's, 1957; the bridge to Oxtoby's general theorem is ours). Part 0:
plays of the game, nested intervals, nonempty outcome. Part 1, the easy halves: strategies
answering with short subintervals missing the `k`-th closed nowhere dense set
(`bWins_of_isMeagre`, `aWins_of_isMeagre`). Part 2, the converse halves from Oxtoby's theorem for
the general Banach–Mazur game (`BanachMazur.isMeagre_compl_of_isWinning` in the library): the
answering player `τ` becomes a strategy of player II in the game with open moves (`sim`: a short
closed interval inside I's open move, `τ`'s answer, its interior); along a play this gives a
chain of positions of Mazur's game, followed by an opponent strategy; the opponent's moves shrink,
so the outcome is the point (`isMeagre_of_bWins`, `exists_isMeagre_of_aWins`).
-/

open Set

namespace Funktor.ScottishBook43

open _root_.ScottishBook43

/- Part 0: the game. -/

variable {σA σB : History → ℝ × ℝ}

lemma history_succ (n : ℕ) : history σA σB (n + 1) = history σA σB n ++ [move σA σB n] := rfl

lemma length_history (n : ℕ) : (history σA σB n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history_succ, ih]

lemma getLast?_history_succ (n : ℕ) : (history σA σB (n + 1)).getLast? = some (move σA σB n) := by
  simp [history_succ]

lemma nested_append {h : History} {I : ℝ × ℝ} (hh : Nested h) (hI : LegalMove h I) :
    Nested (h ++ [I]) := by
  refine ⟨hh.1.append (List.isChain_singleton I) ?_, ?_⟩
  · intro x hx y hy
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hI.2 x hx
  · intro J hJ
    rcases List.mem_append.1 hJ with hJ | hJ
    · exact hh.2 J hJ
    · simp only [List.mem_singleton] at hJ; subst hJ; exact hI.1

lemma move_eq (n : ℕ) : move σA σB n = (if Even n then σA else σB) (history σA σB n) := rfl

section Basics

variable (hA : IsStrategy σA) (hB : IsStrategy σB)
include hA hB

lemma nested_history (n : ℕ) : Nested (history σA σB n) := by
  induction n with
  | zero => exact ⟨List.isChain_nil, by simp [history]⟩
  | succ n ih =>
    rw [history_succ]
    refine nested_append ih ?_
    rw [move_eq]
    split_ifs
    · exact hA _ ih
    · exact hB _ ih

lemma legal_move (n : ℕ) : LegalMove (history σA σB n) (move σA σB n) := by
  rw [move_eq]
  split_ifs
  · exact hA _ (nested_history hA hB n)
  · exact hB _ (nested_history hA hB n)

lemma move_lt (n : ℕ) : (move σA σB n).1 < (move σA σB n).2 := (legal_move hA hB n).1

lemma move_succ (n : ℕ) :
    (move σA σB n).1 ≤ (move σA σB (n + 1)).1 ∧ (move σA σB (n + 1)).2 ≤ (move σA σB n).2 :=
  (legal_move hA hB (n + 1)).2 _ (by rw [getLast?_history_succ]; rfl)

lemma move_fst_mono : Monotone fun n ↦ (move σA σB n).1 :=
  monotone_nat_of_le_succ fun n ↦ (move_succ hA hB n).1

lemma move_snd_anti : Antitone fun n ↦ (move σA σB n).2 :=
  antitone_nat_of_succ_le fun n ↦ (move_succ hA hB n).2

lemma Icc_move_anti {m n : ℕ} (h : m ≤ n) :
    Icc (move σA σB n).1 (move σA σB n).2 ⊆ Icc (move σA σB m).1 (move σA σB m).2 :=
  Icc_subset_Icc (move_fst_mono hA hB h) (move_snd_anti hA hB h)

lemma outcome_nonempty : (outcome σA σB).Nonempty := by
  have hle : ∀ m n, (move σA σB m).1 ≤ (move σA σB n).2 := by
    intro m n
    rcases le_total m n with h | h
    · exact (move_fst_mono hA hB h).trans (move_lt hA hB n).le
    · exact (move_lt hA hB m).le.trans (move_snd_anti hA hB h)
  refine ⟨⨆ m, (move σA σB m).1, mem_iInter.2 fun n ↦ ⟨?_, ?_⟩⟩
  · exact le_ciSup ⟨(move σA σB 0).2, by rintro _ ⟨m, rfl⟩; exact hle m 0⟩ n
  · exact ciSup_le fun m ↦ hle m n

end Basics

/- Part 1: the easy directions. -/

/-- In a nondegenerate interval there is a short subinterval missing a closed nowhere dense set
(`IsNowhereDense.exists_Icc_disjoint` in the library). -/
lemma exists_short_avoid {c d : ℝ} (hcd : c < d) {F : Set ℝ} (_hF : IsClosed F)
    (hFn : IsNowhereDense F) (n : ℕ) :
    ∃ I : ℝ × ℝ, c ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ d ∧ I.2 - I.1 ≤ 1 / ((n : ℝ) + 1) ∧
      Icc I.1 I.2 ∩ F = ∅ := by
  obtain ⟨a, b, h1, h2, h3, h4, h5⟩ := hFn.exists_Icc_disjoint hcd (ε := 1 / ((n : ℝ) + 1))
    (by positivity)
  exact ⟨(a, b), h1, h2, h3, h4, disjoint_iff_inter_eq_empty.1 h5⟩

/-- A meagre set lies in a countable union of closed nowhere dense sets. -/
lemma exists_closed_nowhereDense_of_isMeagre {s : Set ℝ} (hs : IsMeagre s) :
    ∃ F : ℕ → Set ℝ, (∀ k, IsClosed (F k) ∧ IsNowhereDense (F k)) ∧ s ⊆ ⋃ k, F k :=
  hs.exists_isClosed_isNowhereDense_subset_iUnion

open Classical in
/-- A short subinterval of `J` missing `F` (when `J` is nondegenerate and `F` closed nowhere
dense). -/
noncomputable def avoid (F : Set ℝ) (n : ℕ) (J : ℝ × ℝ) : ℝ × ℝ :=
  if h : J.1 < J.2 ∧ IsClosed F ∧ IsNowhereDense F then
    Classical.choose (exists_short_avoid h.1 h.2.1 h.2.2 n)
  else (0, 1)

lemma avoid_spec {F : Set ℝ} (hF : IsClosed F) (hFn : IsNowhereDense F) (n : ℕ) {J : ℝ × ℝ}
    (hJ : J.1 < J.2) :
    J.1 ≤ (avoid F n J).1 ∧ (avoid F n J).1 < (avoid F n J).2 ∧ (avoid F n J).2 ≤ J.2 ∧
      (avoid F n J).2 - (avoid F n J).1 ≤ 1 / ((n : ℝ) + 1) ∧
      Icc (avoid F n J).1 (avoid F n J).2 ∩ F = ∅ := by
  have h : J.1 < J.2 ∧ IsClosed F ∧ IsNowhereDense F := ⟨hJ, hF, hFn⟩
  rw [avoid, dif_pos h]
  exact Classical.choose_spec (exists_short_avoid h.1 h.2.1 h.2.2 n)

/-- The strategy: answer `h` by a short subinterval of the last interval (or of `J₀` at the start)
missing `F (|h| / 2)`. -/
lemma isStrategy_avoid {F : ℕ → Set ℝ} (hF : ∀ k, IsClosed (F k) ∧ IsNowhereDense (F k))
    {J₀ : ℝ × ℝ} (hJ₀ : J₀.1 < J₀.2) :
    IsStrategy fun h ↦ avoid (F (h.length / 2)) h.length (h.getLast?.getD J₀) := by
  intro h hh
  show LegalMove h (avoid (F (h.length / 2)) h.length (h.getLast?.getD J₀))
  have hJ : (h.getLast?.getD J₀).1 < (h.getLast?.getD J₀).2 := by
    cases hl : h.getLast? with
    | none => simpa using hJ₀
    | some J => simpa using hh.2 J (List.mem_of_getLast? hl)
  obtain ⟨h1, h2, h3, -, -⟩ := avoid_spec (hF (h.length / 2)).1 (hF (h.length / 2)).2 h.length hJ
  refine ⟨h2, fun J hJm ↦ ?_⟩
  have : h.getLast?.getD J₀ = J := by rw [Option.mem_def.1 hJm]; rfl
  rw [this] at h1 h3 ⊢
  exact ⟨h1, h3⟩

lemma getD_lt {h : History} (hh : Nested h) {J₀ : ℝ × ℝ} (hJ₀ : J₀.1 < J₀.2) :
    (h.getLast?.getD J₀).1 < (h.getLast?.getD J₀).2 := by
  cases hl : h.getLast? with
  | none => simpa using hJ₀
  | some J => simpa using hh.2 J (List.mem_of_getLast? hl)

/-- **`B` wins against a meagre set** (Mazur's easy half for `B`). -/
theorem bWins_of_isMeagre {E : Set ℝ} (hE : IsMeagre E) : ∃ σB, BWins E σB := by
  obtain ⟨F, hF, hEF⟩ := exists_closed_nowhereDense_of_isMeagre hE
  set σB : History → ℝ × ℝ :=
    fun h ↦ avoid (F (h.length / 2)) h.length (h.getLast?.getD (0, 1)) with hσBdef
  have hσB : IsStrategy σB := isStrategy_avoid hF (by norm_num)
  refine ⟨σB, hσB, fun σA hσA ↦ eq_empty_iff_forall_notMem.2 fun x ⟨hxo, hxE⟩ ↦ ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hEF hxE)
  have hk2 : (2 * k + 1) / 2 = k := by omega
  have hm : move σA σB (2 * k + 1) =
      avoid (F k) (2 * k + 1) ((history σA σB (2 * k + 1)).getLast?.getD (0, 1)) := by
    rw [move_eq, if_neg (Nat.not_even_two_mul_add_one k), hσBdef]
    simp only [length_history, hk2]
  have hJ := getD_lt (nested_history hσA hσB (2 * k + 1)) (J₀ := (0, 1)) (by norm_num)
  have hdisj := (avoid_spec (hF k).1 (hF k).2 (2 * k + 1) hJ).2.2.2.2
  have hx := mem_iInter.1 hxo (2 * k + 1)
  rw [hm] at hx
  exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hx, hk⟩

/-- **`A` wins when the complement of `E` is meagre in an interval** (Mazur's easy half for `A`). -/
theorem aWins_of_isMeagre {E : Set ℝ} {a b : ℝ} (hab : a < b) (hE : IsMeagre (Ioo a b \ E)) :
    ∃ σA, AWins E σA := by
  obtain ⟨F, hF, hEF⟩ := exists_closed_nowhereDense_of_isMeagre hE
  set J₀ : ℝ × ℝ := ((3 * a + b) / 4, (a + 3 * b) / 4) with hJ₀def
  have hJ₀ : J₀.1 < J₀.2 := by simp only [J₀]; linarith
  set σA : History → ℝ × ℝ :=
    fun h ↦ avoid (F (h.length / 2)) h.length (h.getLast?.getD J₀) with hσAdef
  have hσA : IsStrategy σA := isStrategy_avoid hF hJ₀
  refine ⟨σA, hσA, fun σB hσB ↦ ?_⟩
  obtain ⟨x, hx⟩ := outcome_nonempty hσA hσB
  refine ⟨x, hx, ?_⟩
  by_contra hxE
  have hm : ∀ k, move σA σB (2 * k) =
      avoid (F k) (2 * k) ((history σA σB (2 * k)).getLast?.getD J₀) := by
    intro k
    rw [move_eq, if_pos (even_two_mul k), hσAdef]
    simp only [length_history, show 2 * k / 2 = k by omega]
  have hx0 := mem_iInter.1 hx 0
  have hm0 := hm 0
  simp only [mul_zero] at hm0
  rw [hm0] at hx0
  obtain ⟨h1, -, h3, -, -⟩ := avoid_spec (hF 0).1 (hF 0).2 0
    (getD_lt (nested_history hσA hσB 0) hJ₀)
  have hJ0 : (history σA σB 0).getLast?.getD J₀ = J₀ := rfl
  rw [hJ0] at h1 h3 hx0
  have hxab : x ∈ Ioo a b := by
    simp only [J₀] at h1 h3 hx0
    exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hEF ⟨hxab, hxE⟩)
  have hJ := getD_lt (nested_history hσA hσB (2 * k)) hJ₀
  have hdisj := (avoid_spec (hF k).1 (hF k).2 (2 * k) hJ).2.2.2.2
  have hxk := mem_iInter.1 hx (2 * k)
  rw [hm k] at hxk
  exact (eq_empty_iff_forall_notMem.1 hdisj) x ⟨hxk, hk⟩

/- Part 2: the converse halves from Oxtoby's theorem for the general Banach–Mazur game
(`BanachMazur.isMeagre_compl_of_isWinning` in the library). The answering player `τ` of Mazur's
game is turned into a strategy of player II in the game with open moves: player I's open move is
replaced by a short closed interval inside it, `τ` answers, and II answers with the interior. -/

/-- The open interval of the last move (the whole line at the start). -/
def reg (h : History) : Set ℝ :=
  match h.getLast? with
  | none => univ
  | some J => Ioo J.1 J.2

lemma isOpen_reg (h : History) : IsOpen (reg h) := by
  unfold reg; split
  · exact isOpen_univ
  · exact isOpen_Ioo

variable (τ : History → ℝ × ℝ) (h₀ : History)

/-- One round: the opponent plays `I`, `τ` answers. -/
def ext (h : History) (I : ℝ × ℝ) : History := h ++ [I, τ (h ++ [I])]

/-- A short closed interval inside `U ∩ reg h` (of length at most `1 / (k + 1)`), if there is
one. -/
noncomputable def pick (U : Set ℝ) (h : History) (k : ℕ) : ℝ × ℝ :=
  open Classical in
  if hI : ∃ I : ℝ × ℝ, I.1 < I.2 ∧ Icc I.1 I.2 ⊆ U ∩ reg h ∧ I.2 - I.1 ≤ 1 / ((k : ℝ) + 1)
  then hI.choose else (0, 1)

/-- The position of Mazur's game simulated along the open moves `l` of player I. -/
noncomputable def pos (l : List (Set ℝ)) : History :=
  l.foldl (fun h U ↦ ext τ h (pick U h ((h.length - h₀.length) / 2))) h₀

open Classical in
/-- The strategy of player II in the open game: the last move of I intersected with the interior
of `τ`'s last answer (or the last move of I itself if that intersection is empty). -/
noncomputable def sim (l : List (Set ℝ)) : Set ℝ :=
  if (l.getLastD univ ∩ reg (pos τ h₀ l)).Nonempty then l.getLastD univ ∩ reg (pos τ h₀ l)
  else l.getLastD univ

variable {τ h₀}

lemma reg_ext (h : History) (I : ℝ × ℝ) :
    reg (ext τ h I) = Ioo (τ (h ++ [I])).1 (τ (h ++ [I])).2 := by
  simp [reg, ext]

lemma legalMove_of_reg {h : History} {I : ℝ × ℝ} (hI1 : I.1 < I.2)
    (hIreg : Icc I.1 I.2 ⊆ reg h) : LegalMove h I := by
  refine ⟨hI1, fun J hJ ↦ ?_⟩
  have hreg : reg h = Ioo J.1 J.2 := by simp [reg, Option.mem_def.1 hJ]
  rw [hreg] at hIreg
  exact ⟨(hIreg ⟨le_rfl, hI1.le⟩).1.le, (hIreg ⟨hI1.le, le_rfl⟩).2.le⟩

lemma nested_ext (hτ : IsStrategy τ) {h : History} (hh : Nested h) {I : ℝ × ℝ}
    (hI1 : I.1 < I.2) (hIreg : Icc I.1 I.2 ⊆ reg h) :
    Nested (h ++ [I]) ∧ Nested (ext τ h I) ∧
      Icc (τ (h ++ [I])).1 (τ (h ++ [I])).2 ⊆ Icc I.1 I.2 ∧
        (τ (h ++ [I])).1 < (τ (h ++ [I])).2 := by
  have h1 : Nested (h ++ [I]) := nested_append hh (legalMove_of_reg hI1 hIreg)
  have h2 := hτ _ h1
  have hlast : I ∈ (h ++ [I]).getLast? := by simp
  obtain ⟨hl, hr⟩ := h2.2 I hlast
  refine ⟨h1, ?_, Icc_subset_Icc hl hr, h2.1⟩
  have : ext τ h I = (h ++ [I]) ++ [τ (h ++ [I])] := by simp [ext]
  rw [this]
  exact nested_append h1 h2

/-- A nonempty open set contains arbitrarily short nondegenerate closed intervals. -/
lemma pick_spec {U : Set ℝ} {h : History} (k : ℕ) (hU : IsOpen U) (hne : (U ∩ reg h).Nonempty) :
    (pick U h k).1 < (pick U h k).2 ∧ Icc (pick U h k).1 (pick U h k).2 ⊆ U ∩ reg h ∧
      (pick U h k).2 - (pick U h k).1 ≤ 1 / ((k : ℝ) + 1) := by
  have hI : ∃ I : ℝ × ℝ, I.1 < I.2 ∧ Icc I.1 I.2 ⊆ U ∩ reg h ∧
      I.2 - I.1 ≤ 1 / ((k : ℝ) + 1) := by
    obtain ⟨y, hy⟩ := hne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hU.inter (isOpen_reg h)) y hy
    have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    set e := min (r / 2) (1 / ((k : ℝ) + 1) / 2)
    have he0 : 0 < e := lt_min (by linarith) (by linarith)
    have he1 : e ≤ r / 2 := min_le_left _ _
    have he2 : e ≤ 1 / ((k : ℝ) + 1) / 2 := min_le_right _ _
    refine ⟨(y - e / 2, y + e / 2), by simp only; linarith, fun z hz ↦ hball ?_, by
      simp only; linarith⟩
    simp only [mem_Icc] at hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hz.1, hz.2]
  rw [pick, dif_pos hI]
  exact hI.choose_spec

lemma pos_concat (l : List (Set ℝ)) (U : Set ℝ) :
    pos τ h₀ (l ++ [U]) = ext τ (pos τ h₀ l)
      (pick U (pos τ h₀ l) (((pos τ h₀ l).length - h₀.length) / 2)) := by
  simp [pos, List.foldl_append]

lemma isStrategy_sim : BanachMazur.IsStrategy (sim τ h₀) := by
  intro l U hU hne
  simp only [sim, List.getLastD_concat]
  split_ifs with h
  · exact ⟨hU.inter (isOpen_reg _), by simpa using h, inter_subset_left⟩
  · exact ⟨hU, hne, subset_rfl⟩

/-- **Oxtoby's argument for Mazur's game**: if every chain of positions of `τ` from `h₀` through `x`
with short opponent moves puts `x` into `S`, then `reg h₀ \ S` is meagre. -/
lemma isMeagre_reg_diff (hτ : IsStrategy τ) (hh₀ : Nested h₀) {S : Set ℝ}
    (hS : ∀ x (H : ℕ → History) (I : ℕ → ℝ × ℝ), H 0 = h₀ → (∀ k, Nested (H k) ∧
      (H k).length = h₀.length + 2 * k ∧ x ∈ reg (H k) ∧ (I k).1 < (I k).2 ∧
      Icc (I k).1 (I k).2 ⊆ reg (H k) ∧ (I k).2 - (I k).1 ≤ 1 / ((k : ℝ) + 1) ∧
      H (k + 1) = ext τ (H k) (I k)) → x ∈ S) :
    IsMeagre (reg h₀ \ S) := by
  have hwin : BanachMazur.IsWinning (sim τ h₀) ((reg h₀)ᶜ ∪ S) := by
    intro u hu x hx
    by_cases hx0 : x ∈ reg h₀
    swap
    · exact Or.inl hx0
    right
    have hsub : ∀ n, sim τ h₀ (BanachMazur.history u (n + 1)) ⊆ u n := fun n ↦ by
      have := (isStrategy_sim (τ := τ) (h₀ := h₀)) (BanachMazur.history u n) (u n) (hu n).1
        (hu n).2.1
      rw [BanachMazur.history_succ]
      exact this.2.2
    set H : ℕ → History := fun k ↦ pos τ h₀ (BanachMazur.history u k) with hHdef
    set I : ℕ → ℝ × ℝ := fun k ↦ pick (u k) (H k) k with hIdef
    have hH0 : H 0 = h₀ := by simp [hHdef, pos]
    have hHs : ∀ k, (H k).length = h₀.length + 2 * k →
        H (k + 1) = ext τ (H k) (I k) := fun k hk ↦ by
      simp only [hHdef, hIdef, BanachMazur.history_succ, pos_concat]
      rw [show (pos τ h₀ (BanachMazur.history u k)).length = h₀.length + 2 * k from hk,
        show (h₀.length + 2 * k - h₀.length) / 2 = k by omega]
    have hstep : ∀ k, Nested (H k) → (H k).length = h₀.length + 2 * k →
        (u k ∩ reg (H k)).Nonempty →
        ((I k).1 < (I k).2 ∧ Icc (I k).1 (I k).2 ⊆ reg (H k) ∧
          (I k).2 - (I k).1 ≤ 1 / ((k : ℝ) + 1)) ∧ H (k + 1) = ext τ (H k) (I k) ∧
        Nested (H (k + 1)) ∧ sim τ h₀ (BanachMazur.history u (k + 1)) ⊆ reg (H (k + 1)) := by
      intro k hn hl hne
      obtain ⟨hI1, hIsub, hIs⟩ := pick_spec (h := H k) k (hu k).1 hne
      have hext := hHs k hl
      obtain ⟨-, hN, hsubI, hlt⟩ := nested_ext hτ hn hI1 (fun z hz ↦ (hIsub hz).2)
      refine ⟨⟨hI1, fun z hz ↦ (hIsub hz).2, hIs⟩, hext, hext ▸ hN, ?_⟩
      have hreg : reg (H (k + 1)) ⊆ u k := by
        rw [hext, reg_ext]
        exact fun z hz ↦ (hIsub (hsubI (Ioo_subset_Icc_self hz))).1
      have hregne : (reg (H (k + 1))).Nonempty := by rw [hext, reg_ext]; exact nonempty_Ioo.2 hlt
      have hsim : sim τ h₀ (BanachMazur.history u (k + 1)) =
          u k ∩ reg (H (k + 1)) := by
        rw [sim, BanachMazur.history_succ, List.getLastD_concat]
        exact if_pos (show (u k ∩ reg (H (k + 1))).Nonempty by
          rw [inter_eq_right.2 hreg]; exact hregne)
      rw [hsim]
      exact inter_subset_right
    have hinv : ∀ k, Nested (H k) ∧ (H k).length = h₀.length + 2 * k ∧
        (u k ∩ reg (H k)).Nonempty := by
      intro k
      induction k with
      | zero =>
        refine ⟨by rw [hH0]; exact hh₀, by rw [hH0]; simp, ?_⟩
        rw [hH0]; exact ⟨x, hsub 0 (mem_iInter.1 hx 0), hx0⟩
      | succ k ih =>
        obtain ⟨-, hext, hN, hsim⟩ := hstep k ih.1 ih.2.1 ih.2.2
        refine ⟨hN, by rw [hext, ext]; simp [ih.2.1]; ring, ?_⟩
        obtain ⟨y, hy⟩ := (hu (k + 1)).2.1
        exact ⟨y, hy, hsim ((hu k).2.2 hy)⟩
    refine hS x H I hH0 fun k ↦ ?_
    obtain ⟨hn, hl, hne⟩ := hinv k
    obtain ⟨⟨hI1, hIreg, hIs⟩, hext, -, hsim⟩ := hstep k hn hl hne
    refine ⟨hn, hl, ?_, hI1, hIreg, hIs, hext⟩
    cases k with
    | zero => rw [hH0]; exact hx0
    | succ k =>
      obtain ⟨-, -, -, hsim'⟩ := hstep k (hinv k).1 (hinv k).2.1 (hinv k).2.2
      exact hsim' (mem_iInter.1 hx k)
  have := BanachMazur.isMeagre_compl_of_isWinning isStrategy_sim hwin
  rwa [compl_union, compl_compl, ← sdiff_eq] at this

open Classical in
/-- The opponent following a chain: at the position `H k` play `I k`; elsewhere the left half of
the last interval. -/
noncomputable def follow (L : ℕ) (H : ℕ → History) (I : ℕ → ℝ × ℝ) (h : History) : ℝ × ℝ :=
  if h = H ((h.length - L) / 2) then I ((h.length - L) / 2)
  else ((h.getLast?.getD (0, 1)).1, ((h.getLast?.getD (0, 1)).1 + (h.getLast?.getD (0, 1)).2) / 2)

lemma isStrategy_follow {L : ℕ} {H : ℕ → History} {I : ℕ → ℝ × ℝ}
    (hI : ∀ k, LegalMove (H k) (I k)) : IsStrategy (follow L H I) := by
  intro h hh
  unfold follow
  generalize (h.length - L) / 2 = k
  split_ifs with heq
  · rw [heq]; exact hI k
  · have hJ := getD_lt hh (J₀ := (0, 1)) (by norm_num)
    refine ⟨by linarith, fun J hJm ↦ ?_⟩
    have : h.getLast?.getD (0, 1) = J := by rw [Option.mem_def.1 hJm]; rfl
    rw [this] at hJ ⊢
    exact ⟨le_rfl, by linarith⟩

lemma eq_of_forall_abs_le {x y : ℝ} (h : ∀ k : ℕ, |y - x| ≤ 1 / ((k : ℝ) + 1)) : y = x := by
  by_contra hne
  have hpos : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hne)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
  exact absurd (h k) (not_le.2 hk)

/-- **`B` wins only against meagre sets** (Banach's answer, Oxtoby's argument). -/
theorem isMeagre_of_bWins {E : Set ℝ} {σB : History → ℝ × ℝ} (hσB : BWins E σB) : IsMeagre E := by
  have hτ := hσB.1
  have hh₀ : Nested ([] : History) := ⟨List.isChain_nil, by simp⟩
  refine (isMeagre_reg_diff hτ hh₀ (S := Eᶜ) ?_).mono fun x (hxE : x ∈ E) ↦
    (⟨by simp [reg], fun h ↦ h hxE⟩ : x ∈ reg [] \ Eᶜ)
  intro x H I hH0 hH hxE
  replace hH := fun k ↦ (hH k).2
  set σA := follow 0 H I with hσAdef
  have hσA : IsStrategy σA :=
    isStrategy_follow fun k ↦ legalMove_of_reg (hH k).2.2.1 (hH k).2.2.2.1
  have hlen : ∀ k, (H k).length = 2 * k := fun k ↦ by simpa using (hH k).1
  have hm1 : ∀ k, history σA σB (2 * k) = H k → move σA σB (2 * k) = I k := fun k ih ↦ by
    rw [move_eq, if_pos (even_two_mul k), ih, hσAdef, follow, hlen k,
      show (2 * k - 0) / 2 = k by omega, if_pos rfl]
  have hhist : ∀ k, history σA σB (2 * k) = H k := by
    intro k
    induction k with
    | zero => simp [history, hH0]
    | succ k ih =>
      have h2 : move σA σB (2 * k + 1) = σB (H k ++ [I k]) := by
        rw [move_eq, if_neg (Nat.not_even_two_mul_add_one k), history_succ, ih, hm1 k ih]
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, history_succ, history_succ, ih, hm1 k ih, h2,
        (hH k).2.2.2.2.2]
      simp [ext]
  have hxout : x ∈ outcome σA σB := by
    refine mem_iInter.2 fun n ↦ Icc_move_anti hσA hτ (show n ≤ 2 * n + 1 by omega) ?_
    have h2 : move σA σB (2 * n + 1) = σB (H n ++ [I n]) := by
      rw [move_eq, if_neg (Nat.not_even_two_mul_add_one n), history_succ, hhist n,
        hm1 n (hhist n)]
    have hx := (hH (n + 1)).2.1
    rw [(hH n).2.2.2.2.2, reg_ext] at hx
    rw [h2]
    exact Ioo_subset_Icc_self hx
  exact (eq_empty_iff_forall_notMem.1 (hσB.2 σA hσA)) x ⟨hxout, hxE⟩

/-- **`A` wins only when the complement of `E` is meagre in an interval** (Banach's answer,
Oxtoby's argument after `A`'s first move). -/
theorem exists_isMeagre_of_aWins {E : Set ℝ} {σA : History → ℝ × ℝ} (hσA : AWins E σA) :
    ∃ a b, a < b ∧ IsMeagre (Ioo a b \ E) := by
  have hτ := hσA.1
  have hnil : Nested ([] : History) := ⟨List.isChain_nil, by simp⟩
  set I₀ := σA [] with hI₀def
  have hI₀ : LegalMove [] I₀ := hτ [] hnil
  have hh₀ : Nested [I₀] := by simpa using nested_append hnil hI₀
  have hreg0 : reg [I₀] = Ioo I₀.1 I₀.2 := by simp [reg]
  refine ⟨I₀.1, I₀.2, hI₀.1, (isMeagre_reg_diff hτ hh₀ (S := E) ?_).mono
    fun x (hx : x ∈ Ioo I₀.1 I₀.2 \ E) ↦ (⟨by rw [hreg0]; exact hx.1, hx.2⟩ : x ∈ reg [I₀] \ E)⟩
  intro x H I hH0 hH
  replace hH := fun k ↦ (hH k).2
  set σB := follow 1 H I with hσBdef
  have hσB : IsStrategy σB :=
    isStrategy_follow fun k ↦ legalMove_of_reg (hH k).2.2.1 (hH k).2.2.2.1
  have hlen : ∀ k, (H k).length = 1 + 2 * k := fun k ↦ by simpa using (hH k).1
  have hm1 : ∀ k, history σA σB (2 * k + 1) = H k → move σA σB (2 * k + 1) = I k :=
    fun k ih ↦ by
      rw [move_eq, if_neg (Nat.not_even_two_mul_add_one k), ih, hσBdef, follow, hlen k,
        show (1 + 2 * k - 1) / 2 = k by omega, if_pos rfl]
  have hm2 : ∀ k, history σA σB (2 * k + 1) = H k →
      move σA σB (2 * k + 2) = σA (H k ++ [I k]) := fun k ih ↦ by
    rw [move_eq, if_pos (by rw [show 2 * k + 2 = 2 * (k + 1) by ring]; exact even_two_mul _),
      show 2 * k + 2 = 2 * k + 1 + 1 by ring, history_succ, ih, hm1 k ih]
  have hhist : ∀ k, history σA σB (2 * k + 1) = H k := by
    intro k
    induction k with
    | zero => simp [history, hH0, hI₀def]
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 1 + 1 by ring, history_succ, history_succ, ih,
        hm1 k ih, show 2 * k + 1 + 1 = 2 * k + 2 by ring, hm2 k ih, (hH k).2.2.2.2.2]
      simp [ext]
  have hxout : x ∈ outcome σA σB := by
    refine mem_iInter.2 fun n ↦ Icc_move_anti hτ hσB (show n ≤ 2 * n + 2 by omega) ?_
    have hx := (hH (n + 1)).2.1
    rw [(hH n).2.2.2.2.2, reg_ext] at hx
    rw [hm2 n (hhist n)]
    exact Ioo_subset_Icc_self hx
  obtain ⟨y, hyout, hyE⟩ := hσA.2 σB hσB
  have hyx : y = x := by
    refine eq_of_forall_abs_le fun k ↦ ?_
    have hy := mem_iInter.1 hyout (2 * k + 1)
    have hx' := mem_iInter.1 hxout (2 * k + 1)
    rw [hm1 k (hhist k)] at hy hx'
    have := (hH k).2.2.2.2.1
    rw [abs_le]
    constructor <;> linarith [hy.1, hy.2, hx'.1, hx'.2]
  exact hyx ▸ hyE

/-- **Problem 43** (Mazur's conjecture, announced by Banach, proof by Oxtoby 1957): `A` can win
iff the complement of `E` is meagre in some interval, and `B` can win iff `E` is meagre. -/
theorem scottish_book_43 (E : Set ℝ) :
    ((∃ σA, AWins E σA) ↔ ∃ a b, a < b ∧ IsMeagre (Ioo a b \ E)) ∧
      ((∃ σB, BWins E σB) ↔ IsMeagre E) :=
  ⟨⟨fun ⟨_, h⟩ ↦ exists_isMeagre_of_aWins h, fun ⟨_, _, hab, h⟩ ↦ aWins_of_isMeagre hab h⟩,
    ⟨fun ⟨_, h⟩ ↦ isMeagre_of_bWins h, bWins_of_isMeagre⟩⟩

/-- **Problem 43, complete metric spaces**: both halves from the library
(`BanachMazur.exists_isWinningOne_iff_exists_isMeagre_inter`,
`BanachMazur.exists_isWinning_compl_iff_isMeagre`). -/
theorem scottish_book_43.variants.complete_metric {X : Type*} [MetricSpace X] [CompleteSpace X]
    (E : Set X) :
    ((∃ τ, BanachMazur.IsStrategyOne τ ∧ BanachMazur.IsWinningOne τ Eᶜ) ↔
        ∃ U, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U \ E)) ∧
      ((∃ σ, BanachMazur.IsStrategy σ ∧ BanachMazur.IsWinning σ Eᶜ) ↔ IsMeagre E) :=
  ⟨BanachMazur.exists_isWinningOne_iff_exists_isMeagre_inter,
    BanachMazur.exists_isWinning_compl_iff_isMeagre⟩

end Funktor.ScottishBook43
