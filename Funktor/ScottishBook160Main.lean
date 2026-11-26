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
import FormalConjectures.ScottishBook.«160»

/-!
# Scottish Book Problem 160 (1): a complete `ε`-generated metric group that is not connected

Proof of `ScottishBook160.scottish_book_160.parts.i` (negative answer). The first such example is
due to T. C. Stevens (Colloq. Math. 50 (1986); Mauldin 2015, p. 258); by Bartošová–Kwiatkowska
(arXiv:1312.7514, §3.1) it is algebraically a subgroup of `(ℝ, +)`. We have not seen Stevens'
paper; the construction below is ours. Our group is also algebraically a subgroup of `(ℝ, +)` (via
the injective map `φQ`), with a complete metric finer than the usual one (`|φQ q| ≤ ‖q‖`); we do not
claim novelty.

* `E = ℓ¹(ℕ)`, `L = {x ∈ E | x n * (n + 1) ∈ ℤ for all n}`, a closed subgroup, hence complete.
* `c n = 2 ^ 3 ^ n`, `w n = (n + 1) / c n`, `φ x = ∑ x n * w n`; on `L`, with `x n = k n / (n + 1)`,
  `φ x = ∑ k n / c n`. `K = ker φ ∩ L` is closed and `Q = L ⧸ K` (quotient norm) is complete.
* `ε`-generation: the vectors `e n = δₙ / (n + 1)` satisfy `[e n] = (c (n + j) / c n) • [e (n + j)]`
  in `Q` and `‖[e (n + j)]‖ ≤ 1 / (n + j + 1)`; every `x ∈ L` is a finite combination of the `e n`
  plus a small tail (`mem_S`).
* `φ` descends to a continuous homomorphism `Q → ℝ` whose range does not contain `√2`: the partial
  sums of `φ x` are fractions with denominator `c N` that approximate `φ x` within
  `‖x‖ (N + 2) / c N ^ 3`, which Liouville's inequality forbids for `√2` (`sqrt_two_notMem`).
  If `Q` were connected, the range would contain `[0, 1 / 2]`, hence `√2 - 1`, hence `√2`.
-/

namespace Funktor.ScottishBook160Main

noncomputable section

open Filter Topology Polynomial

/-- The ambient space `ℓ¹(ℕ)`. -/
abbrev E := lp (fun _ : ℕ ↦ ℝ) 1

/-- Denominators `c n = 2 ^ 3 ^ n`. -/
def c (n : ℕ) : ℕ := 2 ^ 3 ^ n

lemma two_le_c (n : ℕ) : 2 ≤ c n := by
  unfold c
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 3 ^ n := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_pow _ _ (by norm_num))

lemma c_pos (n : ℕ) : 0 < c n := lt_of_lt_of_le (by norm_num) (two_le_c n)

lemma c_succ (n : ℕ) : c (n + 1) = c n ^ 3 := by
  simp only [c, pow_succ 3 n, pow_mul]

lemma c_dvd {m n : ℕ} (h : m ≤ n) : c m ∣ c n :=
  Nat.pow_dvd_pow 2 (Nat.pow_le_pow_right (by norm_num) h)

lemma pow_le_c (n : ℕ) : 2 ^ n ≤ c n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.lt_pow_self (by norm_num)).le

/-- Weights `w n = (n + 1) / c n`. -/
def w (n : ℕ) : ℝ := (n + 1) / c n

lemma w_nonneg (n : ℕ) : 0 ≤ w n := by unfold w; positivity

lemma w_antitone : Antitone w := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h2 : (2 : ℝ) ≤ c n := by exact_mod_cast two_le_c n
  have hc : (0 : ℝ) < c n := by positivity
  simp only [w, c_succ, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ (by positivity) hc]
  have h4 : (4 : ℝ) ≤ (c n : ℝ) ^ 2 := by nlinarith
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  calc ((n : ℝ) + 1 + 1) * c n ≤ ((n + 1) * 4) * c n := by gcongr; linarith
    _ ≤ ((n + 1) * (c n : ℝ) ^ 2) * c n := by gcongr
    _ = (n + 1) * (c n : ℝ) ^ 3 := by ring

lemma w_le_one (n : ℕ) : w n ≤ 1 := by
  refine (w_antitone (Nat.zero_le n)).trans ?_
  norm_num [w, c]

lemma summable_abs (x : E) : Summable fun n ↦ |x n| := by
  have := (lp.memℓp x).summable (by simp : 0 < (1 : ENNReal).toReal)
  simpa [Real.norm_eq_abs] using this

lemma norm_eq_tsum (x : E) : ‖x‖ = ∑' n, |x n| := by
  rw [lp.norm_eq_tsum_rpow (by simp : 0 < (1 : ENNReal).toReal)]
  simp [Real.norm_eq_abs]

lemma summable_mul (x : E) : Summable fun n ↦ x n * w n := by
  refine Summable.of_norm_bounded (summable_abs x) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg n)]
  exact mul_le_of_le_one_right (abs_nonneg _) (w_le_one n)

/-- The functional `φ x = ∑ x n * w n`. -/
def φ : E →+ ℝ where
  toFun x := ∑' n, x n * w n
  map_zero' := by simp
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, add_mul]
    exact (summable_mul x).tsum_add (summable_mul y)

lemma φ_apply (x : E) : φ x = ∑' n, x n * w n := rfl

lemma abs_φ_le (x : E) : |φ x| ≤ ‖x‖ := by
  rw [φ_apply, norm_eq_tsum]
  refine (norm_tsum_le_tsum_norm (summable_mul x).norm).trans ?_
  refine (summable_mul x).norm.tsum_le_tsum (fun n ↦ ?_) (summable_abs x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg n)]
  exact mul_le_of_le_one_right (abs_nonneg _) (w_le_one n)

lemma φ_single (n : ℕ) (a : ℝ) : φ (lp.single 1 n a) = a * w n := by
  rw [φ_apply, tsum_eq_single n]
  · simp [lp.single_apply]
  · intro m hm
    simp [lp.single_apply, hm]

/-- The lattice `L = {x | x n * (n + 1) ∈ ℤ}`. -/
def L : AddSubgroup E where
  carrier := {x | ∀ n, ∃ k : ℤ, x n * (n + 1) = k}
  zero_mem' n := ⟨0, by simp⟩
  add_mem' {x y} hx hy n := by
    obtain ⟨a, ha⟩ := hx n
    obtain ⟨b, hb⟩ := hy n
    exact ⟨a + b, by simp [add_mul, ha, hb]⟩
  neg_mem' {x} hx n := by
    obtain ⟨a, ha⟩ := hx n
    exact ⟨-a, by simp [neg_mul, ha]⟩

lemma mem_L {x : E} : x ∈ L ↔ ∀ n, ∃ k : ℤ, x n * (n + 1) = k := Iff.rfl

instance isClosed_L : IsClosed (L : Set E) := by
  have : (L : Set E) = ⋂ n : ℕ, (fun x : E ↦ x n * (n + 1)) ⁻¹' Set.range ((↑) : ℤ → ℝ) := by
    ext x
    simp [mem_L, eq_comm]
  rw [this]
  exact isClosed_iInter fun n ↦ Int.isClosedEmbedding_coe_real.isClosed_range.preimage
    ((lp.evalCLM (E := fun _ : ℕ ↦ ℝ) ℝ 1 n).continuous.mul continuous_const)

instance : CompleteSpace L := IsClosed.completeSpace_coe (s := (L : Set E))

/-- `φ` restricted to `L`. -/
def φL : L →+ ℝ := φ.comp L.subtype

lemma abs_φL_le (x : L) : |φL x| ≤ ‖x‖ := abs_φ_le x

lemma continuous_φL : Continuous φL :=
  AddMonoidHomClass.continuous_of_bound φL 1 fun x ↦ by
    simpa [Real.norm_eq_abs] using abs_φL_le x

/-- The kernel `K = ker φ ∩ L`. -/
def K : AddSubgroup L := φL.ker

instance isClosed_K : IsClosed (K : Set L) := by
  have : (K : Set L) = φL ⁻¹' {0} := by ext x; simp [K]
  rw [this]
  exact isClosed_singleton.preimage continuous_φL

/-- The quotient `Q = L ⧸ K` with the quotient norm. -/
abbrev Q := L ⧸ K

/-- The group of the counterexample. -/
abbrev G := Multiplicative Q

instance : CompleteSpace G := inferInstanceAs (CompleteSpace Q)

/- ### `ε`-generation -/

lemma single_mem_L (n : ℕ) (k : ℤ) : lp.single 1 n ((k : ℝ) / (n + 1)) ∈ L := by
  intro m
  by_cases h : m = n
  · subst h
    exact ⟨k, by simp [lp.single_apply]; field_simp⟩
  · exact ⟨0, by simp [lp.single_apply, h]⟩

/-- The generator `e n = δₙ / (n + 1)` of `L` (with integer coefficient `k`). -/
def e (n : ℕ) (k : ℤ := 1) : L := ⟨lp.single 1 n ((k : ℝ) / (n + 1)), single_mem_L n k⟩

lemma norm_e (n : ℕ) : ‖e n‖ = 1 / (n + 1) := by
  have : ‖e n‖ = ‖(e n : E)‖ := rfl
  rw [this]
  simp only [e]
  rw [lp.norm_single (by norm_num)]
  simp [abs_of_pos (by positivity : (0 : ℝ) < n + 1)]

lemma φL_e (n : ℕ) (k : ℤ) : φL (e n k) = k / c n := by
  change φ (lp.single 1 n ((k : ℝ) / (n + 1))) = _
  rw [φ_single, w]
  field_simp

lemma e_eq_zsmul (n : ℕ) (k : ℤ) : e n k = k • e n := by
  apply Subtype.ext
  apply lp.ext
  funext m
  by_cases h : m = n
  · subst h; simp [e, lp.single_apply, div_eq_mul_inv]
  · simp [e, lp.single_apply, h]

/-- In `Q`, `[e n] = (c (n + j) / c n) • [e (n + j)]`. -/
lemma mk_e_eq (n j : ℕ) :
    (e n : Q) = ((c (n + j) / c n : ℕ) : ℤ) • (e (n + j) : Q) := by
  rw [← QuotientAddGroup.mk_zsmul, ← e_eq_zsmul, QuotientAddGroup.eq]
  change φL (-e n + e (n + j) _) = 0
  have hd : ((c (n + j) / c n : ℕ) : ℝ) = c (n + j) / c n :=
    Nat.cast_div (c_dvd (Nat.le_add_right n j)) (by exact_mod_cast (c_pos n).ne')
  have h1 : (c n : ℝ) ≠ 0 := by exact_mod_cast (c_pos n).ne'
  have h2 : (c (n + j) : ℝ) ≠ 0 := by exact_mod_cast (c_pos (n + j)).ne'
  rw [map_add, map_neg, φL_e, φL_e, Int.cast_natCast, hd]
  field_simp
  ring

/-- Sums of lists of elements of norm `< ε`. -/
def S (ε : ℝ) : AddSubgroup Q where
  carrier := {q | ∃ l : List Q, (∀ y ∈ l, ‖y‖ < ε) ∧ l.sum = q}
  zero_mem' := ⟨[], by simp, by simp⟩
  add_mem' := by
    rintro a b ⟨l₁, h₁, rfl⟩ ⟨l₂, h₂, rfl⟩
    refine ⟨l₁ ++ l₂, fun y hy ↦ ?_, by simp⟩
    rcases List.mem_append.1 hy with hy | hy
    exacts [h₁ y hy, h₂ y hy]
  neg_mem' := by
    rintro a ⟨l, h, rfl⟩
    refine ⟨l.map (- ·), fun y hy ↦ ?_, (List.sum_neg l).symm⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact lt_of_eq_of_lt (norm_neg z) (h z hz)

lemma mem_S_of_norm_lt {ε : ℝ} {q : Q} (h : ‖q‖ < ε) : q ∈ S ε := ⟨[q], by simpa using h, by simp⟩

lemma mk_e_mem_S {ε : ℝ} (hε : 0 < ε) (n : ℕ) : (e n : Q) ∈ S ε := by
  obtain ⟨j, hj⟩ := exists_nat_gt (1 / ε)
  rw [mk_e_eq n j]
  refine zsmul_mem (mem_S_of_norm_lt ?_) _
  refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
  rw [norm_e, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hj
  push_cast
  nlinarith

/-- Every element of `Q` is a finite sum of elements of norm `< ε`. -/
lemma mem_S {ε : ℝ} (hε : 0 < ε) (q : Q) : q ∈ S ε := by
  induction q using QuotientAddGroup.induction_on with | H x => ?_
  choose k hk using (x.2 : (x : E) ∈ L)
  have hx : ∀ n, (x : E) n = (k n : ℝ) / (n + 1) := fun n ↦ by
    rw [← hk n]; field_simp
  have hsum := (lp.hasSum_single ENNReal.one_ne_top (x : E)).tendsto_sum_nat
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hsum) ε hε
  have hN := hN N le_rfl
  set s : L := ∑ n ∈ Finset.range N, e n (k n)
  have hs : (s : E) = ∑ n ∈ Finset.range N, lp.single 1 n ((x : E) n) := by
    simp only [s, AddSubgroup.val_finsetSum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [hx n]; rfl
  have hxs : (x : Q) = ((x - s : L) : Q) + (s : Q) := by
    rw [← QuotientAddGroup.mk_add, sub_add_cancel]
  have hsQ : (s : Q) = ∑ n ∈ Finset.range N, (e n (k n) : Q) :=
    map_sum (QuotientAddGroup.mk' K) _ _
  rw [hxs, hsQ]
  refine add_mem (mem_S_of_norm_lt ?_) (sum_mem fun n _ ↦ ?_)
  · refine (QuotientAddGroup.norm_mk_le_norm).trans_lt ?_
    rw [AddSubgroup.coe_norm, AddSubgroup.coe_sub, hs, ← dist_eq_norm, dist_comm]
    exact hN
  · rw [e_eq_zsmul, QuotientAddGroup.mk_zsmul]
    exact zsmul_mem (mk_e_mem_S hε n) _

/- ### `√2` is not in the range of `φ` on `L` -/

lemma tsum_shift_abs_le (x : E) (k : ℕ) : ∑' i, |x (i + k)| ≤ ‖x‖ := by
  have h := (summable_abs x).sum_add_tsum_nat_add k
  rw [norm_eq_tsum, ← h]
  exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Tail estimate: `|φ x - ∑_{n < k} x n * w n| ≤ w k * ‖x‖`. -/
lemma abs_φ_sub_sum_le (x : E) (k : ℕ) :
    |φ x - ∑ n ∈ Finset.range k, x n * w n| ≤ w k * ‖x‖ := by
  have h := (summable_mul x).sum_add_tsum_nat_add k
  rw [φ_apply, ← h, add_sub_cancel_left]
  have hs : Summable fun i ↦ x (i + k) * w (i + k) :=
    (summable_nat_add_iff k).2 (summable_mul x)
  have hs' : Summable fun i ↦ |x (i + k)| := (summable_nat_add_iff k).2 (summable_abs x)
  calc |∑' i, x (i + k) * w (i + k)| ≤ ∑' i, ‖x (i + k) * w (i + k)‖ :=
        norm_tsum_le_tsum_norm hs.norm
    _ ≤ ∑' i, w k * |x (i + k)| := by
        refine hs.norm.tsum_le_tsum (fun i ↦ ?_) (hs'.mul_left _)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (w_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (w_antitone (Nat.le_add_left k i)) (abs_nonneg _)
    _ = w k * ∑' i, |x (i + k)| := tsum_mul_left
    _ ≤ w k * ‖x‖ := mul_le_mul_of_nonneg_left (tsum_shift_abs_le x k) (w_nonneg k)

/-- The partial sums of `φ` on `L` are fractions with denominator `c N`. -/
lemma exists_int_sum_eq (x : L) (N : ℕ) :
    ∃ P : ℤ, ∑ n ∈ Finset.range (N + 1), (x : E) n * w n = P / c N := by
  choose k hk using (x.2 : (x : E) ∈ L)
  refine ⟨∑ n ∈ Finset.range (N + 1), k n * ((c N / c n : ℕ) : ℤ), ?_⟩
  have hcN : (c N : ℝ) ≠ 0 := by exact_mod_cast (c_pos N).ne'
  rw [eq_div_iff hcN, Finset.sum_mul]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hnN : n ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hn)
  have hcn : (c n : ℝ) ≠ 0 := by exact_mod_cast (c_pos n).ne'
  rw [Nat.cast_div (c_dvd hnN) hcn, ← hk n, w]
  field_simp

lemma sqrt_two_notMem (x : L) : φL x ≠ √2 := by
  intro hx
  obtain ⟨A, hA, hLiou⟩ := Liouville.exists_pos_real_of_irrational_root irrational_sqrt_two
    (f := X ^ 2 - C 2) (X_pow_sub_C_ne_zero (by norm_num) 2) (by simp)
  rw [natDegree_X_pow_sub_C] at hLiou
  set M := ‖x‖
  have hM : 0 ≤ M := norm_nonneg _
  -- an `N` with `A * M * (N + 2) < 2 ^ N`
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨N, hN⟩ := ((hlim.eventually (gt_mem_nhds (by positivity :
    (0 : ℝ) < 1 / (3 * A * M + 1)))).and (eventually_ge_atTop 1)).exists
  obtain ⟨hN, hN1⟩ := hN
  have h2N : (0 : ℝ) < 2 ^ N := by positivity
  rw [pow_one, div_lt_div_iff₀ h2N (by positivity), one_mul] at hN
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hkey : A * M * (N + 2) < c N := by
    have : (2 : ℝ) ^ N ≤ c N := by exact_mod_cast pow_le_c N
    nlinarith [mul_nonneg hA.le hM]
  obtain ⟨P, hP⟩ := exists_int_sum_eq x N
  have htail := abs_φ_sub_sum_le (x : E) (N + 1)
  change |φL x - _| ≤ _ at htail
  rw [hx, hP] at htail
  have hc : (0 : ℝ) < c N := by exact_mod_cast c_pos N
  have hcpred : ((c N - 1 : ℕ) : ℝ) + 1 = c N := by
    rw [Nat.cast_pred (c_pos N)]; ring
  have h1 := hLiou P (c N - 1)
  rw [hcpred] at h1
  have hw : w (N + 1) = (N + 2) / (c N : ℝ) ^ 3 := by
    rw [w, c_succ]; push_cast; ring
  rw [hw] at htail
  have : (c N : ℝ) ^ 2 * (|√2 - P / c N| * A) ≤ A * M * (N + 2) / c N := by
    calc (c N : ℝ) ^ 2 * (|√2 - P / c N| * A)
        ≤ (c N : ℝ) ^ 2 * ((N + 2) / (c N : ℝ) ^ 3 * M * A) := by gcongr; exact htail
      _ = A * M * (N + 2) / c N := by field_simp
  have h3 : A * M * (N + 2) / c N < 1 := (div_lt_one hc).2 hkey
  linarith

/- ### The quotient is not connected -/

/-- `φ` on the quotient. -/
def φQ : Q →+ ℝ := QuotientAddGroup.lift K φL le_rfl

lemma φQ_mk (x : L) : φQ x = φL x := rfl

lemma continuous_φQ : Continuous φQ := by
  refine AddMonoidHomClass.continuous_of_bound φQ 1 fun q ↦ ?_
  rw [one_mul, Real.norm_eq_abs]
  refine (QuotientAddGroup.le_norm_iff).2 fun m hm ↦ ?_
  rw [← hm, φQ_mk]
  exact abs_φL_le m

lemma not_connectedSpace : ¬ ConnectedSpace Q := by
  intro hQ
  have hpre : IsPreconnected (Set.range φQ) := isPreconnected_range continuous_φQ
  have h0 : (0 : ℝ) ∈ Set.range φQ := ⟨0, map_zero φQ⟩
  have he : φQ (e 0) = 1 / 2 := by rw [φQ_mk, φL_e]; norm_num [c]
  have h12 : (1 / 2 : ℝ) ∈ Set.range φQ := ⟨_, he⟩
  have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hs0 := Real.sqrt_nonneg 2
  have hs1 : 1 ≤ √2 := by nlinarith
  have hs2 : √2 ≤ 3 / 2 := by nlinarith
  obtain ⟨q, hq⟩ := hpre.Icc_subset h0 h12
    (show √2 - 1 ∈ Set.Icc (0 : ℝ) (1 / 2) from ⟨by linarith, by linarith⟩)
  induction q using QuotientAddGroup.induction_on with | H x => ?_
  apply sqrt_two_notMem (x + 2 • e 0)
  rw [map_add, map_nsmul, ← φQ_mk, hq, ← φQ_mk, he]
  ring

/- ### The answer -/

lemma epsGenerated : ScottishBook160.IsEpsGenerated G := by
  intro ε hε a
  obtain ⟨l, hl, hsum⟩ := mem_S hε (Multiplicative.toAdd a)
  refine ⟨l.map Multiplicative.ofAdd, fun y hy ↦ ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    have : dist (Multiplicative.ofAdd z) (1 : G) = ‖z‖ := dist_zero_right z
    rw [this]
    exact hl z hz
  · rw [← ofAdd_list_prod, hsum]
    rfl

/-- Scottish Book Problem 160 (1): negative answer. -/
theorem scottish_book_160.parts.i :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G],
      ScottishBook160.IsEpsGenerated G → ConnectedSpace G := by
  intro h
  exact not_connectedSpace (h G epsGenerated)

example :
    type_of% @scottish_book_160.parts.i = type_of% @ScottishBook160.scottish_book_160.parts.i :=
  rfl

end

end Funktor.ScottishBook160Main
