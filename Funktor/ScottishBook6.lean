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
import FormalConjectures.ScottishBook.«6»
import FormalConjecturesForMathlib.Probability.Khinchin
import FormalConjecturesForMathlib.Analysis.Normed.Operator.LocalUniformBound
import FormalConjecturesForMathlib.LinearAlgebra.Matrix.SequenceTransform

/-!
# Scottish Book Problem 6: an invertible row-finite matrix not equivalent to a normal one

Proof of `ScottishBook6.scottish_book_6`, after the idea of Kwapień's commentary in the 2015
edition, with our own simplifications: the matrix is `T = I + N` with `N² = 0`, and the closed
graph theorem on `c` is replaced by the Banach–Steinhaus theorem on `c₀`.

* Group `r` occupies `[2^(r+1), 2^(r+2))`: top rows `2^(r+1) + p` (`p < 2^r`) and, at its end, sign
  columns `2^(r+2) - 1 - j` (`j < r`); `N` puts the sign `(-1)^(bit j of p)` at (top row `p`, sign
  column `j`). Rows below `2^(r+2)` of `T` and `T⁻¹ = I - N` see only columns below `2^(r+2)`.
* If a normal `D` had the summability field of `T`, then `L = T D⁻¹` and `M = D T⁻¹` would map `c₀`
  into convergent sequences, and each coordinate depends on finitely many coordinates, so
  `|L f n| ≤ C₁ ‖f‖` and `|M f n| ≤ C₂ ‖f‖` (`LocalUniformBound.uniform_bound`).
* For the sign column `m` of group `r`, `M` recovers `e_m` from `L e_m` cut at `2^(r+2)`, which
  gives `1 ≤ |C₂| Σ_j |a_j|` with `a_j = (D⁻¹ e_m)(col j)`; on top row `p`,
  `L e_m = Σ_j sgn(p, j) a_j`, and a sign vector gives `Σ_m |L e_m (top p)| ≤ |C₁|`. The
  Khinchin-type inequality `4ʳ (Σ |a_j|)² ≤ 3 r (Σ_p |Σ_j sgn(p, j) a_j|)²`
  (`Khinchin.four_pow_mul_sq_sum_abs_le`, by second and fourth moments) then forces
  `r ≤ 3 (|C₁| |C₂|)²` for every `r`.

Row-finite and normal matrices, forward substitution and causality come from the library file
`FormalConjecturesForMathlib/LinearAlgebra/Matrix/SequenceTransform.lean`; its definitions
`RowFinite`, `apply`, `field`, `IsNormal` agree with those of the statement by `rfl`.
-/

open Finset Filter Topology SequenceTransform Khinchin LocalUniformBound

namespace Funktor.ScottishBook6

/- ### The matrix `T` -/


/-- The group of an index: `2^(grp n + 1) ≤ n < 2^(grp n + 2)` for `n ≥ 2`. -/
def grp (n : ℕ) : ℕ := Nat.log 2 n - 1

lemma grp_eq {k n : ℕ} (h1 : 2 ^ (k + 1) ≤ n) (h2 : n < 2 ^ (k + 2)) : grp n = k := by
  rw [grp, Nat.log_eq_of_pow_le_of_lt_pow h1 h2]; simp

lemma grp_bounds {n : ℕ} (hn : 2 ≤ n) : 2 ^ (grp n + 1) ≤ n ∧ n < 2 ^ (grp n + 2) := by
  have hL : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by simpa using hn)
  have e : grp n + 1 = Nat.log 2 n := by rw [grp]; omega
  rw [e, show grp n + 2 = Nat.log 2 n + 1 by omega]
  exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) n⟩

/-- Top rows of a group. -/
def IsTop (n : ℕ) : Prop := 2 ≤ n ∧ n < 3 * 2 ^ grp n

/-- Sign columns of a group (its last `grp n` indices). -/
def IsSign (n : ℕ) : Prop := 2 ≤ n ∧ 2 ^ (grp n + 2) ≤ n + grp n

instance : DecidablePred IsTop := fun _ ↦ by unfold IsTop; infer_instance
instance : DecidablePred IsSign := fun _ ↦ by unfold IsSign; infer_instance

lemma not_isSign_of_isTop {n : ℕ} (h : IsTop n) : ¬ IsSign n := by
  rintro ⟨-, h2⟩
  have h3 := h.2
  have h4 : grp n < 2 ^ grp n := Nat.lt_two_pow_self
  have : 2 ^ (grp n + 2) = 4 * 2 ^ grp n := by rw [pow_add]; ring
  omega

/-- The off-diagonal part. -/
noncomputable def N (n m : ℕ) : ℝ :=
  if IsTop n ∧ IsSign m ∧ grp n = grp m then sgn (n - 2 ^ (grp n + 1)) (2 ^ (grp m + 2) - 1 - m)
  else 0

lemma N_ne_zero {n m : ℕ} (h : N n m ≠ 0) : IsTop n ∧ IsSign m ∧ grp n = grp m := by
  by_contra h'; exact h (by simp [N, h'])

lemma N_eq_zero_of_not_isTop {n m : ℕ} (h : ¬ IsTop n) : N n m = 0 := by
  by_contra h'; exact h (N_ne_zero h').1

lemma lt_of_N_ne_zero {n m : ℕ} (h : N n m ≠ 0) : m < 2 * n + 1 := by
  obtain ⟨hn, hm, he⟩ := N_ne_zero h
  have h1 := (grp_bounds hn.1).1
  have h2 := (grp_bounds hm.1).2
  rw [← he, pow_succ] at h2
  rw [pow_succ] at h1
  have : 2 ^ (grp n + 1) * 2 = 2 * 2 ^ (grp n + 1) := by ring
  omega

/-- `N x`, a finite sum. -/
noncomputable def applyN (x : ℕ → ℝ) (n : ℕ) : ℝ := ∑ m ∈ range (2 * n + 1), N n m * x m

lemma applyN_sub (x y : ℕ → ℝ) : applyN (x - y) = applyN x - applyN y := by
  funext n; simp [applyN, mul_sub, sum_sub_distrib]

lemma applyN_eq_zero_of_not_isTop {n : ℕ} (h : ¬ IsTop n) (x : ℕ → ℝ) : applyN x n = 0 := by
  simp [applyN, N_eq_zero_of_not_isTop h]

lemma applyN_applyN (x : ℕ → ℝ) : applyN (applyN x) = 0 := by
  funext n
  refine sum_eq_zero fun m _ ↦ ?_
  by_cases h : N n m = 0
  · simp [h]
  · rw [applyN_eq_zero_of_not_isTop (fun ht ↦ not_isSign_of_isTop ht (N_ne_zero h).2.1), mul_zero]

/-- The matrix `T = I + N`. -/
noncomputable def T (n m : ℕ) : ℝ := (if n = m then 1 else 0) + N n m

/-- Its inverse `I - N`. -/
noncomputable def Tinv (n m : ℕ) : ℝ := (if n = m then 1 else 0) - N n m

lemma T_eq_zero {n m : ℕ} (hm : m ∉ range (2 * n + 1)) : T n m = 0 := by
  have h1 : n ≠ m := by simp at hm; omega
  have h2 : N n m = 0 := by
    by_contra h; exact hm (mem_range.2 (lt_of_N_ne_zero h))
  simp [T, h1, h2]

lemma Tinv_eq_zero {n m : ℕ} (hm : m ∉ range (2 * n + 1)) : Tinv n m = 0 := by
  have h1 : n ≠ m := by simp at hm; omega
  have h2 : N n m = 0 := by
    by_contra h; exact hm (mem_range.2 (lt_of_N_ne_zero h))
  simp [Tinv, h1, h2]

lemma apply_T (x : ℕ → ℝ) : apply T x = x + applyN x := by
  funext n
  rw [apply_eq_sum (fun m hm ↦ T_eq_zero hm)]
  simp only [T, add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range,
    Pi.add_apply, applyN]
  simp only [show n < 2 * n + 1 by omega, if_true]

lemma apply_Tinv (x : ℕ → ℝ) : apply Tinv x = x - applyN x := by
  funext n
  rw [apply_eq_sum (fun m hm ↦ Tinv_eq_zero hm)]
  simp only [Tinv, sub_mul, sum_sub_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_range,
    Pi.sub_apply, applyN]
  simp only [show n < 2 * n + 1 by omega, if_true]

lemma T_rowFinite : RowFinite T := fun n ↦
  (range (2 * n + 1)).finite_toSet.subset fun m hm ↦ by
    by_contra h; exact hm (T_eq_zero h)

lemma apply_T_Tinv (x : ℕ → ℝ) : apply T (apply Tinv x) = x := by
  rw [apply_Tinv, apply_T, applyN_sub, applyN_applyN]; abel

lemma apply_Tinv_T (x : ℕ → ℝ) : apply Tinv (apply T x) = x := by
  rw [apply_T, apply_Tinv]
  have : applyN (x + applyN x) = applyN x := by
    funext n; simp [applyN, mul_add, sum_add_distrib]
    have := congrFun (applyN_applyN x) n
    simpa [applyN] using this
  rw [this]; abel

lemma T_bijective : Function.Bijective (apply T) :=
  ⟨fun x y h ↦ by rw [← apply_Tinv_T x, h, apply_Tinv_T],
   fun y ↦ ⟨apply Tinv y, apply_T_Tinv y⟩⟩

/- ### The groups -/

/-- Top row `p` of group `r`. -/
def top (r p : ℕ) : ℕ := 2 ^ (r + 1) + p

/-- Sign column `j` of group `r`. -/
def col (r j : ℕ) : ℕ := 2 ^ (r + 2) - 1 - j

lemma pow_facts (r : ℕ) : 2 ^ (r + 2) = 4 * 2 ^ r ∧ 2 ^ (r + 1) = 2 * 2 ^ r ∧ r < 2 ^ r :=
  ⟨by rw [pow_add]; ring, by rw [pow_succ]; ring, Nat.lt_two_pow_self⟩

lemma grp_top {r p : ℕ} (hp : p < 2 ^ r) : grp (top r p) = r := by
  obtain ⟨h1, h2, -⟩ := pow_facts r
  exact grp_eq (by unfold top; omega) (by unfold top; omega)

lemma isTop_top {r p : ℕ} (hp : p < 2 ^ r) : IsTop (top r p) := by
  obtain ⟨h1, h2, -⟩ := pow_facts r
  refine ⟨?_, ?_⟩
  · unfold top; have : 1 ≤ 2 ^ r := Nat.one_le_two_pow; omega
  · rw [grp_top hp]; unfold top; omega

lemma grp_col {r j : ℕ} (hj : j < r) : grp (col r j) = r := by
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  exact grp_eq (by unfold col; omega) (by unfold col; omega)

lemma isSign_col {r j : ℕ} (hj : j < r) : IsSign (col r j) := by
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  refine ⟨by unfold col; omega, ?_⟩
  rw [grp_col hj]; unfold col; omega

lemma N_top_col {r p j : ℕ} (hp : p < 2 ^ r) (hj : j < r) : N (top r p) (col r j) = sgn p j := by
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  rw [N, if_pos ⟨isTop_top hp, isSign_col hj, by rw [grp_top hp, grp_col hj]⟩, grp_top hp,
    grp_col hj]
  congr 1
  · unfold top; omega
  · unfold col; omega

lemma eq_col_of_N_top_ne_zero {r p m : ℕ} (hp : p < 2 ^ r) (h : N (top r p) m ≠ 0) :
    ∃ j < r, m = col r j := by
  obtain ⟨-, hm, he⟩ := N_ne_zero h
  rw [grp_top hp] at he
  have hb := (grp_bounds hm.1).2
  have hs := hm.2
  rw [← he] at hb hs
  exact ⟨2 ^ (r + 2) - 1 - m, by omega, by unfold col; omega⟩

lemma col_injOn (r : ℕ) : Set.InjOn (col r) (range r) := by
  intro i hi j hj h
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  simp only [coe_range, Set.mem_Iio] at hi hj
  unfold col at h; omega

lemma applyN_top {r p : ℕ} (hp : p < 2 ^ r) (x : ℕ → ℝ) :
    applyN x (top r p) = ∑ j ∈ range r, sgn p j * x (col r j) := by
  rw [applyN]
  have e1 : ∑ j ∈ range r, sgn p j * x (col r j) =
      ∑ m ∈ (range r).image (col r), N (top r p) m * x m := by
    rw [sum_image (col_injOn r)]
    exact sum_congr rfl fun j hj ↦ by rw [N_top_col hp (mem_range.1 hj)]
  rw [e1]
  symm
  refine sum_subset ?_ fun m hm hmi ↦ ?_
  · intro m hm
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hm
    obtain ⟨h1, h2, h3⟩ := pow_facts r
    simp only [mem_range] at hj ⊢; unfold col top; omega
  · by_contra h
    have h' : N (top r p) m ≠ 0 := fun h0 ↦ h (by rw [h0, zero_mul])
    obtain ⟨j, hj, rfl⟩ := eq_col_of_N_top_ne_zero hp h'
    exact hmi (mem_image.2 ⟨j, mem_range.2 hj, rfl⟩)

/-- Block causality: rows below `2^(r+2)` see only columns below `2^(r+2)`. -/
lemma lt_of_N_ne_zero_of_lt {n m r : ℕ} (h : N n m ≠ 0) (hn : n < 2 ^ (r + 2)) :
    m < 2 ^ (r + 2) := by
  obtain ⟨hn', hm, he⟩ := N_ne_zero h
  have h1 := (grp_bounds hn'.1).1
  have h2 := (grp_bounds hm.1).2
  have hk : grp n + 1 < r + 2 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans_lt hn)
  calc m < 2 ^ (grp m + 2) := h2
    _ ≤ 2 ^ (r + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)

/-- Rows before group `r` see only columns before group `r`. -/
lemma lt_of_N_ne_zero_of_lt' {n m r : ℕ} (h : N n m ≠ 0) (hn : n < 2 ^ (r + 1)) :
    m < 2 ^ (r + 1) := by
  obtain ⟨hn', hm, he⟩ := N_ne_zero h
  have h1 := (grp_bounds hn'.1).1
  have h2 := (grp_bounds hm.1).2
  have hk : grp n + 1 < r + 1 := (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h1.trans_lt hn)
  calc m < 2 ^ (grp m + 2) := h2
    _ ≤ 2 ^ (r + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

/- ### The contradiction -/

lemma Tinv_rowFinite : RowFinite Tinv := fun n ↦
  (range (2 * n + 1)).finite_toSet.subset fun m hm ↦ by
    by_contra h; exact hm (Tinv_eq_zero h)

section Main

variable {D : ℕ → ℕ → ℝ} (hD : IsNormal D)

/-- `L = T D⁻¹`. -/
noncomputable def Lmap : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) := (applyₗ T_rowFinite).comp hD.solveₗ

/-- `M = D T⁻¹`. -/
noncomputable def Mmap : (ℕ → ℝ) →ₗ[ℝ] (ℕ → ℝ) :=
  (applyₗ (hD.rowFinite)).comp (applyₗ Tinv_rowFinite)

lemma Lmap_apply (y : ℕ → ℝ) : Lmap hD y = apply T (solve D y) := rfl

lemma Mmap_apply (y : ℕ → ℝ) : Mmap hD y = apply D (apply Tinv y) := rfl

lemma Mmap_Lmap (y : ℕ → ℝ) : Mmap hD (Lmap hD y) = y := by
  rw [Mmap_apply, Lmap_apply, apply_Tinv_T, hD.apply_solve]

lemma Lmap_local (n : ℕ) (y y' : ℕ → ℝ) (h : ∀ i < 2 * n + 1, y i = y' i) :
    Lmap hD y n = Lmap hD y' n := by
  rw [Lmap_apply, Lmap_apply, apply_eq_sum (fun m hm ↦ T_eq_zero hm),
    apply_eq_sum (fun m hm ↦ T_eq_zero hm)]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [hD.solve_eq_of_eq (j := m) (fun i hi ↦ h i (by simp at hm; omega)) m le_rfl]

lemma Mmap_eq_of_Tinv {y y' : ℕ → ℝ} {n : ℕ}
    (key : ∀ m ≤ n, apply Tinv y m = apply Tinv y' m) : Mmap hD y n = Mmap hD y' n := by
  rw [Mmap_apply, Mmap_apply, hD.apply_eq, hD.apply_eq, key n le_rfl]
  congr 1
  exact sum_congr rfl fun m hm ↦ by rw [key m (by simp at hm; omega)]

lemma Mmap_local (n : ℕ) (y y' : ℕ → ℝ) (h : ∀ i < 2 * n + 1, y i = y' i) :
    Mmap hD y n = Mmap hD y' n := by
  refine Mmap_eq_of_Tinv hD fun m hm ↦ ?_
  rw [apply_eq_sum (fun l hl ↦ Tinv_eq_zero hl), apply_eq_sum (fun l hl ↦ Tinv_eq_zero hl)]
  exact sum_congr rfl fun l hl ↦ by rw [h l (by simp at hl; omega)]

/-- Block causality of `M`. -/
lemma Mmap_block {r n : ℕ} (hn : n < 2 ^ (r + 2)) (y y' : ℕ → ℝ)
    (h : ∀ i < 2 ^ (r + 2), y i = y' i) : Mmap hD y n = Mmap hD y' n := by
  refine Mmap_eq_of_Tinv hD fun m hm ↦ ?_
  have hm' : m < 2 ^ (r + 2) := lt_of_le_of_lt hm hn
  rw [apply_Tinv, apply_Tinv, Pi.sub_apply, Pi.sub_apply, h m hm']
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases hl : N m l = 0
  · simp [hl]
  · rw [h l (lt_of_N_ne_zero_of_lt hl hm')]

lemma bdd_of_tendsto {u : ℕ → ℝ} {l : ℝ} (h : Tendsto u atTop (𝓝 l)) : ∃ C, ∀ n, |u n| ≤ C := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto u h)
  exact ⟨C, fun n ↦ by simpa [Real.norm_eq_abs] using hC (u n) ⟨n, rfl⟩⟩

variable (hfield : field D = field T)
include hfield

lemma Lmap_bdd (f : C0) : ∃ C, ∀ n, |Lmap hD f n| ≤ C := by
  have h1 : solve D f ∈ field D := ⟨0, by rw [hD.apply_solve]; exact tendsto_C0 f⟩
  rw [hfield] at h1
  obtain ⟨l, hl⟩ := h1
  exact bdd_of_tendsto hl

lemma Mmap_bdd (f : C0) : ∃ C, ∀ n, |Mmap hD f n| ≤ C := by
  have h1 : apply Tinv f ∈ field T := ⟨0, by rw [apply_T_Tinv]; exact tendsto_C0 f⟩
  rw [← hfield] at h1
  obtain ⟨l, hl⟩ := h1
  exact bdd_of_tendsto hl

omit hfield in
/-- Value of `L e_m` on a top row of the group of `m`. -/
lemma Lmap_top {r p j : ℕ} (hp : p < 2 ^ r) (hj : j < r) :
    Lmap hD (Pi.single (col r j) 1) (top r p) =
      ssum (fun j' ↦ solve D (Pi.single (col r j) 1) (col r j')) r p := by
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  rw [Lmap_apply, apply_T, Pi.add_apply, applyN_top hp,
    hD.solve_single_eq_zero (by unfold top col; omega) 1, zero_add, ssum]

omit hfield in
/-- On the first `2^(r+2)` rows, `L e_m` is bounded by `Σ_j' |a_j'|`. -/
lemma abs_Lmap_le {r j n : ℕ} (hj : j < r) (hn : n < 2 ^ (r + 2)) :
    |Lmap hD (Pi.single (col r j) 1) n| ≤
      ∑ j' ∈ range r, |solve D (Pi.single (col r j) 1) (col r j')| := by
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  set z := solve D (Pi.single (col r j) 1) with hz
  have hz0 : ∀ i < col r j, z i = 0 := fun i hi ↦ hD.solve_single_eq_zero hi 1
  have hS : 0 ≤ ∑ j' ∈ range r, |z (col r j')| := sum_nonneg fun _ _ ↦ abs_nonneg _
  rw [Lmap_apply, apply_T, Pi.add_apply, ← hz]
  by_cases hlow : n < 2 ^ (r + 1)
  · -- earlier groups
    have e1 : z n = 0 := hz0 n (by unfold col; omega)
    have e2 : applyN z n = 0 := by
      refine sum_eq_zero fun l _ ↦ ?_
      by_cases hl : N n l = 0
      · simp [hl]
      · rw [hz0 l (by have := lt_of_N_ne_zero_of_lt' hl hlow; unfold col; omega), mul_zero]
    rw [e1, e2, add_zero, abs_zero]; exact hS
  have hgrp : grp n = r := grp_eq (by omega) hn
  by_cases htop : IsTop n
  · have hn3 : n < 3 * 2 ^ r := by have := htop.2; rwa [hgrp] at this
    have hp' : n - 2 ^ (r + 1) < 2 ^ r := by omega
    have ht : n = top r (n - 2 ^ (r + 1)) := by unfold top; omega
    have hzt : z (top r (n - 2 ^ (r + 1))) = 0 := hz0 _ (by unfold top col; omega)
    rw [ht, applyN_top hp', hzt, zero_add]
    calc |∑ j' ∈ range r, sgn (n - 2 ^ (r + 1)) j' * z (col r j')|
        ≤ ∑ j' ∈ range r, |sgn (n - 2 ^ (r + 1)) j' * z (col r j')| := abs_sum_le_sum_abs _ _
      _ = ∑ j' ∈ range r, |z (col r j')| :=
          sum_congr rfl fun j' _ ↦ by rw [abs_mul, abs_sgn, one_mul]
  · rw [applyN_eq_zero_of_not_isTop htop, add_zero]
    by_cases hlt : n < col r j
    · rw [hz0 n hlt, abs_zero]; exact hS
    · have hj' : 2 ^ (r + 2) - 1 - n < r := by unfold col at hlt; omega
      have hn' : n = col r (2 ^ (r + 2) - 1 - n) := by unfold col; omega
      rw [hn']
      exact single_le_sum (f := fun j' ↦ |z (col r j')|) (fun _ _ ↦ abs_nonneg _) (mem_range.2 hj')

end Main

/-- The main step of Problem 6: no normal matrix `D` has the summability field of `T`. -/
theorem not_equiv_normal (D : ℕ → ℕ → ℝ) (hD : IsNormal D) : field D ≠ field T := by
  intro hfield
  obtain ⟨C₁, hC₁⟩ := uniform_bound (Lmap hD) (fun n ↦ 2 * n + 1) (Lmap_local hD)
    (Lmap_bdd hD hfield)
  obtain ⟨C₂, hC₂⟩ := uniform_bound (Mmap hD) (fun n ↦ 2 * n + 1) (Mmap_local hD)
    (Mmap_bdd hD hfield)
  set K := |C₁| * |C₂|
  obtain ⟨r, hr⟩ := exists_nat_gt (3 * K ^ 2)
  have hr0 : 0 < r := by
    have : (0 : ℝ) < r := lt_of_le_of_lt (by positivity) hr
    exact_mod_cast this
  obtain ⟨h1, h2, h3⟩ := pow_facts r
  -- notation
  set a : ℕ → ℕ → ℝ := fun j j' ↦ solve D (Pi.single (col r j) 1) (col r j') with ha
  set A : ℕ → ℝ := fun j ↦ ∑ j' ∈ range r, |a j j'| with hA
  set P : ℕ → ℝ := fun j ↦ ∑ p ∈ range (2 ^ r), |ssum (a j) r p| with hP
  -- lower bound: `1 ≤ |C₂| A_j`
  have hlow : ∀ j < r, 1 ≤ |C₂| * A j := by
    intro j hj
    set g : ℕ → ℝ := fun i ↦ if i < 2 ^ (r + 2) then Lmap hD (Pi.single (col r j) 1) i else 0
    have hg0 : ∀ i, 2 ^ (r + 2) ≤ i → g i = 0 := fun i hi ↦ by simp [g, not_lt.2 hi]
    set f := ofFin g (2 ^ (r + 2)) hg0
    have hf : ‖f‖ ≤ A j := by
      refine norm_ofFin_le (sum_nonneg fun _ _ ↦ abs_nonneg _) fun i ↦ ?_
      by_cases hi : i < 2 ^ (r + 2)
      · simp only [g, if_pos hi]; exact abs_Lmap_le hD hj hi
      · simp only [g, if_neg hi, abs_zero]; exact sum_nonneg fun _ _ ↦ abs_nonneg _
    have hm : col r j < 2 ^ (r + 2) := by unfold col; omega
    have hM : Mmap hD f (col r j) = 1 := by
      have := Mmap_block hD hm (⇑f) (Lmap hD (Pi.single (col r j) 1)) fun i hi ↦ by
        simp [f, g, hi]
      rw [this, Mmap_Lmap]; simp
    have := hC₂ f (col r j)
    rw [hM, abs_one] at this
    calc (1 : ℝ) ≤ C₂ * ‖f‖ := this
      _ ≤ |C₂| * ‖f‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |C₂| * A j := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
  -- upper bound: `Σ_j |S_j(p)| ≤ |C₁|`
  have hupp : ∀ p < 2 ^ r, ∑ j ∈ range r, |ssum (a j) r p| ≤ |C₁| := by
    intro p hp
    set ε : ℕ → ℝ := fun j ↦ if 0 ≤ ssum (a j) r p then 1 else -1
    set x : ℕ → ℝ := ∑ j ∈ range r, ε j • Pi.single (col r j) (1 : ℝ)
    have hx0 : ∀ i, 2 ^ (r + 2) ≤ i → x i = 0 := by
      intro i hi
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_eq_zero fun j hj ↦ ?_
      have : i ≠ col r j := by unfold col; omega
      simp [this]
    have hxb : ∀ i, |x i| ≤ 1 := by
      intro i
      simp only [x, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : ∃ j₀ ∈ range r, col r j₀ = i
      · obtain ⟨j₀, hj₀, rfl⟩ := hi
        rw [sum_eq_single j₀]
        · simp only [Pi.single_eq_same, mul_one, ε]; split_ifs <;> norm_num
        · intro b hb hne
          have : col r j₀ ≠ col r b := fun h ↦ hne ((col_injOn r) hb hj₀ h.symm)
          simp [this]
        · intro h; exact absurd hj₀ h
      · simp only [not_exists, not_and] at hi
        rw [sum_eq_zero fun j hj ↦ by simp [Ne.symm (hi j hj)]]
        norm_num
    set f := ofFin x (2 ^ (r + 2)) hx0
    have hf : ‖f‖ ≤ 1 := norm_ofFin_le zero_le_one hxb
    have hval : Lmap hD f (top r p) = ∑ j ∈ range r, |ssum (a j) r p| := by
      show Lmap hD x (top r p) = _
      simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine sum_congr rfl fun j hj ↦ ?_
      rw [Lmap_top hD hp (mem_range.1 hj)]
      simp only [ε]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg h]
      · rw [abs_of_neg (lt_of_not_ge h)]; ring
    have := hC₁ f (top r p)
    rw [hval, abs_of_nonneg (sum_nonneg fun _ _ ↦ abs_nonneg _)] at this
    calc _ ≤ C₁ * ‖f‖ := this
      _ ≤ |C₁| * ‖f‖ := mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)
      _ ≤ |C₁| * 1 := mul_le_mul_of_nonneg_left hf (abs_nonneg _)
      _ = |C₁| := mul_one _
  -- sum over `p`
  have hsumP : ∑ j ∈ range r, P j ≤ 2 ^ r * |C₁| := by
    simp only [hP]
    rw [sum_comm]
    calc ∑ p ∈ range (2 ^ r), ∑ j ∈ range r, |ssum (a j) r p|
        ≤ ∑ p ∈ range (2 ^ r), |C₁| := sum_le_sum fun p hp ↦ hupp p (mem_range.1 hp)
      _ = 2 ^ r * |C₁| := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  -- Khinchin
  set t := Real.sqrt (3 * r) with ht
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht2 : t ^ 2 = 3 * r := Real.sq_sqrt (by positivity)
  have hP0 : ∀ j, 0 ≤ P j := fun j ↦ sum_nonneg fun _ _ ↦ abs_nonneg _
  have hkey : ∀ j < r, (2 : ℝ) ^ r ≤ t * |C₂| * P j := by
    intro j hj
    have hk := four_pow_mul_sq_sum_abs_le (a j) r
    have hl := hlow j hj
    have hA0 : 0 ≤ A j := sum_nonneg fun _ _ ↦ abs_nonneg _
    have h4 : (4 : ℝ) ^ r = (2 ^ r) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    have hsq : ((2 : ℝ) ^ r) ^ 2 ≤ (t * |C₂| * P j) ^ 2 := by
      calc ((2 : ℝ) ^ r) ^ 2 = 4 ^ r * 1 := by rw [h4, mul_one]
        _ ≤ 4 ^ r * (|C₂| * A j) ^ 2 := by gcongr; nlinarith
        _ = |C₂| ^ 2 * (4 ^ r * A j ^ 2) := by ring
        _ ≤ |C₂| ^ 2 * (3 * r * P j ^ 2) := by gcongr
        _ = (t * |C₂| * P j) ^ 2 := by rw [mul_pow, mul_pow, ht2]; ring
    exact (pow_le_pow_iff_left₀ (by positivity) (by have := hP0 j; positivity) two_ne_zero).1 hsq
  have hsum : (r : ℝ) * 2 ^ r ≤ t * |C₂| * (2 ^ r * |C₁|) := by
    calc (r : ℝ) * 2 ^ r = ∑ j ∈ range r, (2 : ℝ) ^ r := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ∑ j ∈ range r, t * |C₂| * P j := sum_le_sum fun j hj ↦ hkey j (mem_range.1 hj)
      _ = t * |C₂| * ∑ j ∈ range r, P j := by rw [mul_sum]
      _ ≤ t * |C₂| * (2 ^ r * |C₁|) := by gcongr
  have h2r : (0 : ℝ) < 2 ^ r := by positivity
  have hrt : (r : ℝ) ≤ t * K := by
    have : (r : ℝ) * 2 ^ r ≤ (t * K) * 2 ^ r := by
      calc (r : ℝ) * 2 ^ r ≤ t * |C₂| * (2 ^ r * |C₁|) := hsum
        _ = (t * K) * 2 ^ r := by simp only [K]; ring
    exact le_of_mul_le_mul_right this h2r
  have hK0 : 0 ≤ K := by positivity
  have : (r : ℝ) ^ 2 ≤ 3 * r * K ^ 2 := by
    calc (r : ℝ) ^ 2 ≤ (t * K) ^ 2 := by gcongr
      _ = 3 * r * K ^ 2 := by rw [mul_pow, ht2]
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr0
  nlinarith


theorem scottish_book_6 : type_of% ScottishBook6.scottish_book_6 := by
  intro h
  obtain ⟨D, hD, hf⟩ := h T T_rowFinite T_bijective
  exact not_equiv_normal D hD hf

end Funktor.ScottishBook6
