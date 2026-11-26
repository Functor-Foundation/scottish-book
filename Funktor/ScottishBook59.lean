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
import FormalConjectures.ScottishBook.«59»

/-!
# Scottish Book Problem 59: a perfect squared square

We prove `ScottishBook59.scottish_book_59` by an explicit dissection of the $112 \times 112$
square into 21 squares of pairwise different sizes (Duijvestijn 1978, Bouwkamp code
`(50,35,27)(8,19)(15,17,11)(6,24)(29,25,9,2)(7,18)(16)(42)(4,37)(33)`).

All combinatorial facts are checked by `decide` on natural numbers (kernel computation, no
`native_decide`). Covering is reduced to a grid made of the $13 \times 11$ break points of the
dissection.
-/

namespace Funktor.SquaredSquare

open ScottishBook59 Set

/-- Left edges of the squares, in units of $1/112$. -/
def X : Fin 21 → ℕ :=
  ![0, 50, 85, 85, 93, 50, 65, 82, 82, 88, 0, 29, 54, 63, 63, 70, 54, 70, 29, 33, 0]
/-- Lower edges of the squares, in units of $1/112$. -/
def Y : Fin 21 → ℕ :=
  ![0, 0, 0, 27, 27, 35, 35, 35, 46, 46, 50, 50, 50, 50, 52, 52, 59, 70, 75, 75, 79]
/-- Sides of the squares, in units of $1/112$. -/
def S : Fin 21 → ℕ :=
  ![50, 35, 27, 8, 19, 15, 17, 11, 6, 24, 29, 25, 9, 2, 7, 18, 16, 42, 4, 37, 33]

/-- Break points of the dissection on the horizontal axis. -/
def BX : Fin 13 → ℕ := ![0, 29, 33, 50, 54, 63, 65, 70, 82, 85, 88, 93, 112]
/-- Break points of the dissection on the vertical axis. -/
def BY : Fin 11 → ℕ := ![0, 27, 35, 46, 50, 52, 59, 70, 75, 79, 112]

lemma S_pos : ∀ i, 0 < S i := by decide

lemma S_injective : Function.Injective S := by decide

lemma separated : ∀ i j, i ≠ j →
    X i + S i ≤ X j ∨ X j + S j ≤ X i ∨ Y i + S i ≤ Y j ∨ Y j + S j ≤ Y i := by decide

lemma inside : ∀ i, X i + S i ≤ 112 ∧ Y i + S i ≤ 112 := by decide

lemma covers : ∀ (k : Fin 12) (l : Fin 10), ∃ i,
    X i ≤ BX k.castSucc ∧ BX k.succ ≤ X i + S i ∧ Y i ≤ BY l.castSucc ∧ BY l.succ ≤ Y i + S i := by
  decide

lemma BX_zero : BX 0 = 0 := rfl
lemma BX_last : BX (Fin.last 12) = 112 := rfl
lemma BY_zero : BY 0 = 0 := rfl
lemma BY_last : BY (Fin.last 10) = 112 := rfl

/-- A point between the first and the last value of a finite sequence lies between two
consecutive values. No monotonicity is needed. -/
lemma exists_consecutive : ∀ (m : ℕ) (f : Fin (m + 2) → ℝ) (u : ℝ),
    f 0 ≤ u → u ≤ f (Fin.last (m + 1)) →
    ∃ k : Fin (m + 1), f k.castSucc ≤ u ∧ u ≤ f k.succ := by
  intro m
  induction m with
  | zero => intro f u h0 h1; exact ⟨0, h0, h1⟩
  | succ m ih =>
    intro f u h0 h1
    by_cases h : u ≤ f (Fin.last (m + 1)).castSucc
    · obtain ⟨k, hk0, hk1⟩ := ih (fun i ↦ f i.castSucc) u h0 h
      exact ⟨k.castSucc, hk0, by rw [Fin.succ_castSucc]; exact hk1⟩
    · exact ⟨Fin.last (m + 1), le_of_lt (not_le.mp h), h1⟩

/-- Left edge of square `i` in the unit square. -/
noncomputable def x (i : Fin 21) : ℝ := (X i : ℝ) / 112
/-- Lower edge of square `i` in the unit square. -/
noncomputable def y (i : Fin 21) : ℝ := (Y i : ℝ) / 112
/-- Side of square `i` in the unit square. -/
noncomputable def s (i : Fin 21) : ℝ := (S i : ℝ) / 112

lemma Ioo_disjoint_of_le {a b c d : ℝ} (h : b ≤ c) : Disjoint (Ioo a b) (Ioo c d) :=
  Set.disjoint_left.2 fun _ h1 h2 ↦ absurd (h1.2.trans_le h) (not_lt.2 h2.1.le)

theorem isPerfectSquaredSquare_21 : IsPerfectSquaredSquare 21 := by
  refine ⟨x, y, s, fun i ↦ ?_, fun i j hij ↦ ?_, fun i j hij ↦ ?_, ?_⟩
  · simp only [s]; exact div_pos (by exact_mod_cast S_pos i) (by norm_num)
  · simp only [s] at hij
    exact S_injective (by exact_mod_cast (div_left_inj' (by norm_num : (112 : ℝ) ≠ 0)).1 hij)
  · simp only [openSquare, Set.disjoint_prod]
    have key : ∀ a b c : ℕ, a + b ≤ c → ((a : ℝ) / 112 + (b : ℝ) / 112 ≤ (c : ℝ) / 112) := by
      intro a b c h
      rw [← add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)
    rcases separated i j hij with h | h | h | h
    · exact Or.inl (Ioo_disjoint_of_le (key _ _ _ h))
    · exact Or.inl (Ioo_disjoint_of_le (key _ _ _ h)).symm
    · exact Or.inr (Ioo_disjoint_of_le (key _ _ _ h))
    · exact Or.inr (Ioo_disjoint_of_le (key _ _ _ h)).symm
  · apply Subset.antisymm
    · refine iUnion_subset fun i ↦ ?_
      obtain ⟨hx, hy⟩ := inside i
      have h1 : (X i : ℝ) / 112 + (S i : ℝ) / 112 ≤ 1 := by
        rw [← add_div, div_le_one (by norm_num)]; exact_mod_cast hx
      have h2 : (Y i : ℝ) / 112 + (S i : ℝ) / 112 ≤ 1 := by
        rw [← add_div, div_le_one (by norm_num)]; exact_mod_cast hy
      simp only [square, x, y, s, zero_add]
      exact prod_mono (Icc_subset_Icc (by positivity) h1) (Icc_subset_Icc (by positivity) h2)
    · rintro ⟨p, q⟩ ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩
      simp only [zero_add] at hp1 hq1
      obtain ⟨k, hk0, hk1⟩ := exists_consecutive 11 (fun i ↦ (BX i : ℝ)) (112 * p)
        (by simp [BX_zero]; positivity) (by rw [BX_last]; push_cast; linarith)
      obtain ⟨l, hl0, hl1⟩ := exists_consecutive 9 (fun i ↦ (BY i : ℝ)) (112 * q)
        (by simp [BY_zero]; positivity) (by rw [BY_last]; push_cast; linarith)
      obtain ⟨i, a1, a2, a3, a4⟩ := covers k l
      have c1 : (X i : ℝ) ≤ BX k.castSucc := by exact_mod_cast a1
      have c2 : (BX k.succ : ℝ) ≤ X i + S i := by exact_mod_cast a2
      have c3 : (Y i : ℝ) ≤ BY l.castSucc := by exact_mod_cast a3
      have c4 : (BY l.succ : ℝ) ≤ Y i + S i := by exact_mod_cast a4
      refine mem_iUnion.2 ⟨i, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩⟩ <;> simp only [x, y, s] <;>
        [rw [div_le_iff₀ (by norm_num)]; rw [← add_div, le_div_iff₀ (by norm_num)];
         rw [div_le_iff₀ (by norm_num)]; rw [← add_div, le_div_iff₀ (by norm_num)]] <;> linarith

/-- Scottish Book Problem 59 (Ruziewicz): a square can be dissected into finitely many (at least
two) squares of pairwise different sizes. -/
theorem scottish_book_59 : ∃ n ≥ 2, IsPerfectSquaredSquare n :=
  ⟨21, by norm_num, isPerfectSquaredSquare_21⟩

/- ### A perfect squared rectangle

The $33 \times 32$ rectangle of order 9, usually credited to Moroń (1925), answers Ruziewicz's
rectangle question. -/

/-- Left edges of the squares of the $33 \times 32$ rectangle of order 9, Bouwkamp code
`(18,15)(7,8)(14,4)(10,1)(9)`. -/
def RX : Fin 9 → ℕ := ![0, 18, 18, 25, 0, 14, 14, 24, 24]
/-- Lower edges of the squares of the $33 \times 32$ rectangle. -/
def RY : Fin 9 → ℕ := ![0, 0, 15, 15, 18, 18, 22, 22, 23]
/-- Sides of the squares of the $33 \times 32$ rectangle. -/
def RS : Fin 9 → ℕ := ![18, 15, 7, 8, 14, 4, 10, 1, 9]
/-- Break points of the rectangle on the horizontal axis. -/
def RBX : Fin 6 → ℕ := ![0, 14, 18, 24, 25, 33]
/-- Break points of the rectangle on the vertical axis. -/
def RBY : Fin 6 → ℕ := ![0, 15, 18, 22, 23, 32]

lemma RS_pos : ∀ i, 0 < RS i := by decide

lemma RS_injective : Function.Injective RS := by decide

lemma R_separated : ∀ i j, i ≠ j →
    RX i + RS i ≤ RX j ∨ RX j + RS j ≤ RX i ∨ RY i + RS i ≤ RY j ∨ RY j + RS j ≤ RY i := by
  decide

lemma R_inside : ∀ i, RX i + RS i ≤ 33 ∧ RY i + RS i ≤ 32 := by decide

lemma R_covers : ∀ (k : Fin 5) (l : Fin 5), ∃ i,
    RX i ≤ RBX k.castSucc ∧ RBX k.succ ≤ RX i + RS i ∧
      RY i ≤ RBY l.castSucc ∧ RBY l.succ ≤ RY i + RS i := by
  decide

theorem isPerfectSquaredRectangle_9 : IsPerfectSquaredRectangle 9 33 32 := by
  refine ⟨fun i ↦ RX i, fun i ↦ RY i, fun i ↦ RS i, fun i ↦ by dsimp only; exact_mod_cast RS_pos i,
    fun i j hij ↦ RS_injective (by dsimp only at hij; exact_mod_cast hij), fun i j hij ↦ ?_, ?_⟩
  · simp only [openSquare, Set.disjoint_prod]
    rcases R_separated i j hij with h | h | h | h
    · exact Or.inl (Ioo_disjoint_of_le (by exact_mod_cast h))
    · exact Or.inl (Ioo_disjoint_of_le (by exact_mod_cast h)).symm
    · exact Or.inr (Ioo_disjoint_of_le (by exact_mod_cast h))
    · exact Or.inr (Ioo_disjoint_of_le (by exact_mod_cast h)).symm
  · apply Subset.antisymm
    · refine iUnion_subset fun i ↦ ?_
      obtain ⟨hx, hy⟩ := R_inside i
      exact prod_mono (Icc_subset_Icc (by positivity) (by dsimp only; exact_mod_cast hx))
        (Icc_subset_Icc (by positivity) (by dsimp only; exact_mod_cast hy))
    · rintro ⟨p, q⟩ ⟨⟨hp0, hp1⟩, ⟨hq0, hq1⟩⟩
      obtain ⟨k, hk0, hk1⟩ := exists_consecutive 4 (fun i ↦ (RBX i : ℝ)) p
        (by simpa [RBX] using hp0) (by simpa [RBX] using hp1)
      obtain ⟨l, hl0, hl1⟩ := exists_consecutive 4 (fun i ↦ (RBY i : ℝ)) q
        (by simpa [RBY] using hq0) (by simpa [RBY] using hq1)
      obtain ⟨i, a1, a2, a3, a4⟩ := R_covers k l
      have c1 : (RX i : ℝ) ≤ RBX k.castSucc := by exact_mod_cast a1
      have c2 : (RBX k.succ : ℝ) ≤ RX i + RS i := by exact_mod_cast a2
      have c3 : (RY i : ℝ) ≤ RBY l.castSucc := by exact_mod_cast a3
      have c4 : (RBY l.succ : ℝ) ≤ RY i + RS i := by exact_mod_cast a4
      exact mem_iUnion.2 ⟨i, ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩⟩

/-- Ruziewicz's rectangle question: the $33 \times 32$ rectangle is dissected into nine squares
of pairwise different sizes. -/
theorem scottish_book_59_rectangle :
    ∃ n ≥ 2, ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a ≠ b ∧ IsPerfectSquaredRectangle n a b :=
  ⟨9, by norm_num, 33, 32, by norm_num, by norm_num, by norm_num, isPerfectSquaredRectangle_9⟩

end Funktor.SquaredSquare
