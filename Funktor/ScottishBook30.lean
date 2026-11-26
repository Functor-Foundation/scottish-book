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
import FormalConjectures.ScottishBook.«30»

/-!
# Scottish Book Problem 30: conjugate words without simultaneous conjugacy

Proofs of `ScottishBook30.scottish_book_30.variants.symmetric_six`, `.abelian` and `.gl_two`. In
`S₆` (points `0, …, 5`) take `a = (01)(23)`, `b = (02)(13)`, `α = (23)(45)`, `β = (01)(45)`. For
every word `w` the pair `(w(a, b), w(α, β))` is one of four pairs (both pairs generate Klein
four-groups), and each of them is a pair of conjugate elements. A simultaneous conjugation would
carry the common fixed point `4` of `a, b` to a common fixed point of `α, β`, which do not have one.
The two Klein groups are Gassmann's example (Math. Z. 25 (1926), p. 675) of non-conjugate subgroups
of `S₆` meeting every conjugacy class in the same number of elements.

`variants.gl_two`: in `GL₂(ℝ)` take `u s = 1 + s • N` with `N = !![0, 1; 0, 0]` and the pairs
`u 1, u √2` and `u 1, u √3`. Words give `u (m + n √2)` and `u (m + n √3)`, conjugate by a diagonal
matrix unless `m = n = 0` (irrationality); a simultaneous conjugator commutes with `N`, hence with
every `u t`. The example was pointed out by our parallel loop working on open problems.
-/

open ScottishBook30

namespace Funktor.ScottishBook30

/-- The symmetric group `S₆`. -/
abbrev P6 := Equiv.Perm (Fin 6)

/-- `a = (01)(23)`. -/
def a : P6 := Equiv.swap 0 1 * Equiv.swap 2 3
/-- `b = (02)(13)`. -/
def b : P6 := Equiv.swap 0 2 * Equiv.swap 1 3
/-- `α = (23)(45)`. -/
def α : P6 := Equiv.swap 2 3 * Equiv.swap 4 5
/-- `β = (01)(45)`. -/
def β : P6 := Equiv.swap 0 1 * Equiv.swap 4 5

/-- The four pairs `(w(a, b), w(α, β))`: the Klein group and its copy. -/
def InS (x : P6 × P6) : Prop := x = (1, 1) ∨ x = (a, α) ∨ x = (b, β) ∨ x = (a * b, α * β)

lemma InS_mul {x y : P6 × P6} (hx : InS x) (hy : InS y) : InS (x * y) := by
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
    simp only [InS] <;> decide

lemma InS_inv {x : P6 × P6} (hx : InS x) : InS x⁻¹ := by
  rcases hx with rfl | rfl | rfl | rfl <;> simp only [InS] <;> decide

lemma mem_S (w : FreeGroup (Fin 2)) :
    InS (FreeGroup.lift ![a, b] w, FreeGroup.lift ![α, β] w) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact Or.inl (by simp)
  | of i => fin_cases i <;> simp [InS]
  | inv_of i h =>
    have := InS_inv h
    simpa [map_inv] using this
  | mul x y hx hy =>
    have := InS_mul hx hy
    simpa [map_mul] using this

lemma conj_of_mem : ∀ x, InS x → IsConj x.1 x.2 := by
  intro x hx
  rcases hx with rfl | rfl | rfl | rfl
  · exact IsConj.refl _
  · exact isConj_iff.2 ⟨Equiv.swap 0 4 * Equiv.swap 1 5, by decide⟩
  · exact isConj_iff.2 ⟨Equiv.swap 0 3 * Equiv.swap 0 4 * Equiv.swap 2 5, by decide⟩
  · exact isConj_iff.2 ⟨Equiv.swap 0 2, by decide⟩

/-- Scottish Book Problem 30: the condition does not suffice in `S₆`. -/
theorem scottish_book_30.variants.symmetric_six : ¬ Suffices (Equiv.Perm (Fin 6)) := by
  intro H
  obtain ⟨h, ha, hb⟩ := H a b α β fun w ↦ conj_of_mem _ (mem_S w)
  -- `a` and `b` fix `4`, so `α` and `β` fix `h⁻¹ 4`; but they have no common fixed point
  have hfix : ∀ y : Fin 6, α y ≠ y ∨ β y ≠ y := by decide
  set y := h⁻¹ 4
  have h1 : α y = y := by
    have : a 4 = 4 := by decide
    rw [ha] at this
    simp only [Equiv.Perm.mul_apply] at this
    apply_fun h⁻¹ at this
    simpa [y] using this
  have h2 : β y = y := by
    have : b 4 = 4 := by decide
    rw [hb] at this
    simp only [Equiv.Perm.mul_apply] at this
    apply_fun h⁻¹ at this
    simpa [y] using this
  rcases hfix y with h' | h' <;> contradiction

/-- Scottish Book Problem 30: the condition suffices in abelian groups. -/
theorem scottish_book_30.variants.abelian (G : Type*) [CommGroup G] : Suffices G := by
  intro a b c d H
  have h0 := H (FreeGroup.of 0)
  have h1 := H (FreeGroup.of 1)
  simp only [FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one,
    isConj_iff_eq] at h0 h1
  exact ⟨1, by simp [h0], by simp [h1]⟩

/- ### `GL₂(ℝ)`: unipotent elements -/

namespace GLTwo

open Matrix

/-- The nilpotent matrix `N = !![0, 1; 0, 0]`. -/
def N : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 0, 0]

/-- The unipotent element `u t = !![1, t; 0, 1] = 1 + t • N` of `GL₂(ℝ)`. -/
def u (t : ℝ) : GL (Fin 2) ℝ :=
  ⟨!![1, t; 0, 1], !![1, -t; 0, 1],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]⟩

lemma coe_u (t : ℝ) : ((u t : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = 1 + t • N := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [u, N]

lemma u_add (s t : ℝ) : u (s + t) = u s * u t := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [u, Matrix.mul_apply, add_comm]

lemma u_zero : u 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [u]

lemma u_neg (t : ℝ) : u (-t) = (u t)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← u_add, neg_add_cancel, u_zero]

lemma u_injective : Function.Injective u := by
  intro s t h
  have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) h
  simpa [u] using this

/-- `u s` and `u t` are conjugate when `s, t ≠ 0`: conjugate by `diag (s / t, 1)`. -/
lemma isConj_u {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) : IsConj (u t) (u s) := by
  rw [isConj_iff]
  let k := s / t
  have hk : k ≠ 0 := div_ne_zero hs ht
  let D : GL (Fin 2) ℝ := ⟨!![k, 0; 0, 1], !![k⁻¹, 0; 0, 1], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hk], by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hk]⟩
  refine ⟨D, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [D, u, Matrix.mul_apply, k] <;> field_simp

/-- Every word in `u 1, u x` is `u (m + n x)`, and the same word in `u 1, u y` is `u (m + n y)`. -/
lemma lift_u (x y : ℝ) (w : FreeGroup (Fin 2)) : ∃ m n : ℤ,
    FreeGroup.lift ![u 1, u x] w = u (m + n * x) ∧
      FreeGroup.lift ![u 1, u y] w = u (m + n * y) := by
  induction w using FreeGroup.induction_on with
  | C1 => exact ⟨0, 0, by simp [u_zero], by simp [u_zero]⟩
  | of i =>
    fin_cases i
    · exact ⟨1, 0, by simp, by simp⟩
    · exact ⟨0, 1, by simp, by simp⟩
  | inv_of i h =>
    obtain ⟨m, n, h1, h2⟩ := h
    refine ⟨-m, -n, ?_, ?_⟩
    · rw [map_inv, h1, ← u_neg]; congr 1; push_cast; ring
    · rw [map_inv, h2, ← u_neg]; congr 1; push_cast; ring
  | mul v w hv hw =>
    obtain ⟨m, n, h1, h2⟩ := hv
    obtain ⟨m', n', h1', h2'⟩ := hw
    refine ⟨m + m', n + n', ?_, ?_⟩
    · rw [map_mul, h1, h1', ← u_add]; congr 1; push_cast; ring
    · rw [map_mul, h2, h2', ← u_add]; congr 1; push_cast; ring

lemma int_add_mul_ne_zero {x : ℝ} (hx : Irrational x) {m n : ℤ} (h : ¬ (m = 0 ∧ n = 0)) :
    (m : ℝ) + n * x ≠ 0 := by
  by_cases hn : n = 0
  · subst hn
    have : m ≠ 0 := fun hm ↦ h ⟨hm, rfl⟩
    simpa using this
  · exact ((hx.intCast_mul hn).intCast_add m).ne_zero

lemma wordConj {x y : ℝ} (hx : Irrational x) (hy : Irrational y) :
    WordConj (u 1) (u x) (u 1) (u y) := by
  intro w
  obtain ⟨m, n, h1, h2⟩ := lift_u x y w
  rw [h1, h2]
  by_cases h : m = 0 ∧ n = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp only [Int.cast_zero, zero_mul, add_zero]
    exact IsConj.refl _
  · exact isConj_u (int_add_mul_ne_zero hy h) (int_add_mul_ne_zero hx h)

lemma not_simConj {x y : ℝ} (hxy : x ≠ y) : ¬ SimConj (u 1) (u x) (u 1) (u y) := by
  rintro ⟨h, h1, hx⟩
  have key : ∀ t, ((h * u t * h⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      1 + t • ((h : Matrix (Fin 2) (Fin 2) ℝ) * N * ((h⁻¹ : GL (Fin 2) ℝ) : Matrix _ _ ℝ)) := by
    intro t
    simp only [Units.val_mul, coe_u, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.smul_mul]
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hN : (h : Matrix (Fin 2) (Fin 2) ℝ) * N * ((h⁻¹ : GL (Fin 2) ℝ) : Matrix _ _ ℝ) = N := by
    have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ)) h1
    simp only [key, coe_u, one_smul] at this
    exact (add_left_cancel this).symm
  have := congrArg (fun g : GL (Fin 2) ℝ ↦ (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) hx
  simp only [key, hN, coe_u] at this
  exact hxy (by simpa [N] using this)

end GLTwo

/-- Scottish Book Problem 30: the condition does not suffice in `GL₂(ℝ)`. -/
theorem scottish_book_30.variants.gl_two : ¬ Suffices (GL (Fin 2) ℝ) := fun H ↦
  GLTwo.not_simConj (x := √2) (y := √3) (by
    intro h
    have := congrArg (· ^ 2) h
    simp at this)
    (H _ _ _ _ (GLTwo.wordConj irrational_sqrt_two Nat.prime_three.irrational_sqrt))

end Funktor.ScottishBook30
