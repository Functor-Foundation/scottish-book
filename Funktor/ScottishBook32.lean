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
import FormalConjectures.ScottishBook.«32»

/-!
# Scottish Book Problem 32: the literal question and two positive cases

Proofs of `ScottishBook32.scottish_book_32` and of the variants `circle` and `finite`, and the
reduction of `variants.dense` to `variants.unit_quaternions`. As stated, the question does not ask
the finite system to be dense in `G`, so the trivial group mapped to the identity of `G` is an exact
solution. The intended question (`variants.dense`, Turing 1938) is not proved here; for the circle
group its positive answer (`variants.circle`) follows from the roots of unity.
-/

open ScottishBook32

namespace Funktor.ScottishBook32

/-- The literal question: the trivial group mapped to the identity of `G` is an exact solution. -/
@[nolint unusedArguments] -- the type is fixed by the statement of the problem
theorem scottish_book_32 (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Type) (_ : Fintype F) (_ : Group F) (φ : F → G), IsApproxSubgroup ε F φ :=
  ⟨Unit, inferInstance, inferInstance, fun _ ↦ 1, fun _ _ _ ↦ rfl, by simpa using hε,
    by simpa using hε⟩

section Circle

open Real Complex

/-- `Circle.exp` is `1`-Lipschitz. -/
theorem dist_circleExp_le (s t : ℝ) : dist (Circle.exp s) (Circle.exp t) ≤ |s - t| := by
  have h : (Circle.exp s : ℂ) - Circle.exp t =
      Circle.exp t * (Complex.exp (I * ((s - t : ℝ) : ℂ)) - 1) := by
    rw [Circle.coe_exp, Circle.coe_exp, mul_sub, ← Complex.exp_add, mul_one]
    push_cast; ring_nf
  change dist (Circle.exp s : ℂ) _ ≤ _
  rw [dist_eq_norm, h, norm_mul, Circle.norm_coe, one_mul, ← Real.norm_eq_abs]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The `k`-th `N`-th root of unity as a value of `Circle.exp`. -/
theorem toCircle_intCast_eq_circleExp (N : ℕ) [NeZero N] (k : ℤ) :
    ZMod.toCircle (k : ZMod N) = Circle.exp (2 * π * k / N) := by
  ext; rw [ZMod.toCircle_intCast, Circle.coe_exp]; push_cast; ring_nf

/-- The distance from `exp (i t)` to the `k`-th `N`-th root of unity is at most the distance of
the angles. -/
theorem dist_circleExp_toCircle_le (N : ℕ) [NeZero N] (t : ℝ) (k : ℤ) :
    dist (Circle.exp t) (ZMod.toCircle (k : ZMod N)) ≤ |t - 2 * π * k / N| := by
  rw [toCircle_intCast_eq_circleExp]; exact dist_circleExp_le _ _

/-- The `N`-th roots of unity, for `2π / N < ε`, answer the intended question for the circle. -/
theorem scottish_book_32.variants.circle :
    type_of% @ScottishBook32.scottish_book_32.variants.circle := by
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * π / ε)
  set N := n + 1
  have hN : (0 : ℝ) < N := by positivity
  have hNε : 2 * π / N < ε := (div_lt_comm₀ hN hε).2 (hn.trans (by simp [N]))
  refine ⟨Multiplicative (ZMod N), inferInstance, inferInstance,
    fun a ↦ ZMod.toCircle a.toAdd, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact ZMod.injective_toCircle.comp Multiplicative.toAdd.injective
  · intro a b
    simpa [AddChar.map_add_eq_mul] using hε
  · intro a
    simpa [AddChar.map_neg_eq_inv] using hε
  · intro g
    obtain ⟨t, rfl⟩ := Circle.exp_surjective g
    set x := t * N / (2 * π)
    refine ⟨Multiplicative.ofAdd ((⌊x⌋ : ℤ) : ZMod N), ?_⟩
    refine (dist_circleExp_toCircle_le N t _).trans_lt (lt_of_le_of_lt ?_ hNε)
    have e : t - 2 * π * ⌊x⌋ / N = 2 * π / N * Int.fract x := by
      simp only [Int.fract, x]; field_simp
    have : 0 < 2 * π / N := by positivity
    rw [e, abs_of_nonneg (mul_nonneg this.le (Int.fract_nonneg x))]
    exact mul_le_of_le_one_right this.le (Int.fract_lt_one x).le

end Circle

/-- A finite group answers the intended question for itself, exactly. -/
theorem scottish_book_32.variants.finite :
    type_of% @ScottishBook32.scottish_book_32.variants.finite := by
  intro G _ _ _ ε hε
  have := Fintype.ofFinite G
  exact ⟨G, this, inferInstance, id, ⟨Function.injective_id, fun _ _ ↦ by simpa using hε,
    fun _ ↦ by simpa using hε⟩, fun g ↦ ⟨g, by simpa using hε⟩⟩

/-- Turing's theorem for the unit quaternions implies the negative answer to the intended
question. -/
theorem scottish_book_32.dense_of_unit_quaternions
    (h : type_of% @ScottishBook32.scottish_book_32.variants.unit_quaternions) :
    type_of% @ScottishBook32.scottish_book_32.variants.dense :=
  fun H ↦ h fun ε hε ↦ H _ ε hε

end Funktor.ScottishBook32
