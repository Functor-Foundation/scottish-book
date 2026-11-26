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
import FormalConjectures.ScottishBook.«33»
import FormalConjecturesForMathlib.MeasureTheory.Measure.Lebesgue.CantorSet

/-!
# Scottish Book Problem 33 (b): a measurable sequence not equivalent to a Borel sequence

Proof of `ScottishBook33.scottish_book_33`, by counting. For a sequence `A` of sets and a point
`x`, the pattern of `x` is `{n | x ∈ A n}`. A bijection carrying `A` onto `B` carries patterns
to patterns, so the set of patterns occurring in `A` is an invariant. On the Cantor set `K`
(Lebesgue null, in bijection with `ℕ → Bool`) we build, for every family `T` of `0-1` sequences,
a sequence `A^T` of subsets of `K` whose occurring patterns encode `T`; all `A^T n` are null,
hence Lebesgue measurable. There are `2^𝔠` families `T`, but at most `𝔠^ℵ₀ = 𝔠` sequences of
Borel sets, so some `A^T` is not equivalent to any Borel sequence. That `K` is null is
`Real.volume_cantorSet` from the library.
-/

open ScottishBook33

namespace Funktor.ScottishBook33

open MeasureTheory Set Cardinal

-- ### Patterns

/-- The pattern of `x` in the sequence `A`: the indices of the sets containing `x`. -/
def pattern (A : ℕ → Set ℝ) (x : ℝ) : Set ℕ := {n | x ∈ A n}

lemma range_pattern_eq {A B : ℕ → Set ℝ} (h : SeqEquiv A B) :
    range (pattern A) = range (pattern B) := by
  obtain ⟨f, hf⟩ := h
  have key : ∀ x, pattern B (f x) = pattern A x := by
    intro x
    ext n
    simp only [pattern, mem_ofPred_eq, ← hf n, f.injective.mem_set_image]
  ext s
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, key x⟩
  · rintro ⟨y, rfl⟩
    exact ⟨f.symm y, by rw [← key, f.apply_symm_apply]⟩

/-- Under an injection `f` (not necessarily onto) carrying `A` onto `B`, the nonempty patterns
occurring in `A` and in `B` coincide (points outside the range of `f` have the empty pattern). -/
lemma mem_range_pattern_iff_of_injective {A B : ℕ → Set ℝ} {f : ℝ → ℝ}
    (hf : Function.Injective f) (hAB : ∀ n, f '' A n = B n) {s : Set ℕ} (hs : s.Nonempty) :
    s ∈ range (pattern A) ↔ s ∈ range (pattern B) := by
  have key : ∀ x, pattern B (f x) = pattern A x := by
    intro x
    ext n
    simp only [pattern, mem_ofPred_eq, ← hAB n, hf.mem_set_image]
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨f x, key x⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨n, hn⟩ := hs
    obtain ⟨x, -, rfl⟩ : y ∈ f '' A n := (hAB n).symm ▸ hn
    exact ⟨x, (key x).symm⟩

-- ### The sequences `A^T`

/-- The code of a `0-1` sequence `b`: `0` together with `k + 1` for each `k` with `b k`. -/
def code (b : ℕ → Bool) : Set ℕ := insert 0 ((· + 1) '' {k | b k = true})

lemma code_injective : Function.Injective code := by
  intro b b' h
  funext k
  have hk : k + 1 ∈ code b ↔ k + 1 ∈ code b' := by rw [h]
  simp only [code, mem_insert_iff, Nat.succ_ne_zero, false_or, mem_image, mem_ofPred_eq,
    Nat.add_right_cancel_iff, exists_eq_right] at hk
  cases hb : b k <;> cases hb' : b' k <;> simp_all

/-- The Cantor set as `0-1` sequences. -/
noncomputable abbrev e : cantorSet ≃ (ℕ → Bool) := cantorSetEquivNatToBool

/-- The sequence `A^T`: `A^T n` is the set of points `x` of the Cantor set whose `0-1` sequence
`b = e x` lies in `T` and satisfies `n ∈ code b`. -/
def seqA (T : Set (ℕ → Bool)) (n : ℕ) : Set ℝ :=
  {x | ∃ h : x ∈ cantorSet, e ⟨x, h⟩ ∈ T ∧ n ∈ code (e ⟨x, h⟩)}

lemma seqA_subset (T : Set (ℕ → Bool)) (n : ℕ) : seqA T n ⊆ cantorSet := fun _ ⟨h, _⟩ ↦ h

lemma pattern_seqA {T : Set (ℕ → Bool)} {x : ℝ} (h : x ∈ cantorSet) (hT : e ⟨x, h⟩ ∈ T) :
    pattern (seqA T) x = code (e ⟨x, h⟩) := by
  ext n
  exact ⟨fun ⟨_, _, hn⟩ ↦ hn, fun hn ↦ ⟨h, hT, hn⟩⟩

lemma mem_iff_code_mem_range (T : Set (ℕ → Bool)) (b : ℕ → Bool) :
    b ∈ T ↔ code b ∈ range (pattern (seqA T)) := by
  constructor
  · intro hb
    have hx : e ⟨(e.symm b : ℝ), (e.symm b).2⟩ = b := e.apply_symm_apply b
    refine ⟨(e.symm b : ℝ), ?_⟩
    rw [pattern_seqA (e.symm b).2 (by rw [hx]; exact hb), hx]
  · rintro ⟨x, hx⟩
    have h0 : 0 ∈ pattern (seqA T) x := hx ▸ mem_insert 0 _
    obtain ⟨h, hT, -⟩ := h0
    rw [pattern_seqA h hT] at hx
    rwa [← code_injective hx]

lemma cardinal_measurableSet_le : #{t : Set ℝ | MeasurableSet t} ≤ 𝔠 := by
  have h := MeasurableSpace.cardinal_measurableSet_le_continuum (α := ℝ)
    (s := MeasurableSpace.countableGeneratingSet ℝ)
    ((le_aleph0_iff_set_countable.mpr MeasurableSpace.countable_countableGeneratingSet).trans
      aleph0_le_continuum)
  rwa [MeasurableSpace.generateFrom_countableGeneratingSet] at h

theorem scottish_book_33 : type_of% ScottishBook33.scottish_book_33 := by
  by_contra hcon
  push Not at hcon
  have hnull : ∀ T n, NullMeasurableSet (seqA T n) volume := fun T n ↦
    NullMeasurableSet.of_null (measure_mono_null (seqA_subset T n) Real.volume_cantorSet)
  choose B hBm hBeq using fun T ↦ hcon (seqA T) (hnull T)
  let F : Set (ℕ → Bool) → ℕ → {t : Set ℝ | MeasurableSet t} := fun T n ↦ ⟨B T n, hBm T n⟩
  have hF : Function.Injective F := by
    intro T T' hTT'
    have hB : B T = B T' := funext fun n ↦ congrArg Subtype.val (congrFun hTT' n)
    have hR : range (pattern (seqA T)) = range (pattern (seqA T')) := by
      rw [range_pattern_eq (hBeq T), range_pattern_eq (hBeq T'), hB]
    ext b
    rw [mem_iff_code_mem_range, mem_iff_code_mem_range, hR]
  have h1 := mk_le_of_injective hF
  rw [mk_set, mk_arrow, mk_arrow, mk_nat, Cardinal.mk_bool] at h1
  simp only [lift_id] at h1
  rw [two_power_aleph0] at h1
  have h2 : #{t : Set ℝ | MeasurableSet t} ^ ℵ₀ ≤ 𝔠 :=
    (power_le_power_right cardinal_measurableSet_le).trans continuum_power_aleph0.le
  exact (cantor 𝔠).not_ge (h1.trans h2)

/-- The variant `injective`: the same counting works when `f` is only injective, because every
code contains `0`, so the empty pattern of the points outside the range of `f` is irrelevant. -/
theorem scottish_book_33.variants.injective :
    type_of% ScottishBook33.scottish_book_33.variants.injective := by
  by_contra hcon
  push Not at hcon
  have hnull : ∀ T n, NullMeasurableSet (seqA T n) volume := fun T n ↦
    NullMeasurableSet.of_null (measure_mono_null (seqA_subset T n) Real.volume_cantorSet)
  choose B hBm f hf hfB using fun T ↦ hcon (seqA T) (hnull T)
  let F : Set (ℕ → Bool) → ℕ → {t : Set ℝ | MeasurableSet t} := fun T n ↦ ⟨B T n, hBm T n⟩
  have hcode : ∀ b, (code b).Nonempty := fun b ↦ ⟨0, mem_insert 0 _⟩
  have hF : Function.Injective F := by
    intro T T' hTT'
    have hB : B T = B T' := funext fun n ↦ congrArg Subtype.val (congrFun hTT' n)
    ext b
    rw [mem_iff_code_mem_range, mem_iff_code_mem_range,
      mem_range_pattern_iff_of_injective (hf T) (hfB T) (hcode b),
      mem_range_pattern_iff_of_injective (hf T') (hfB T') (hcode b), hB]
  have h1 := mk_le_of_injective hF
  rw [mk_set, mk_arrow, mk_arrow, mk_nat, Cardinal.mk_bool] at h1
  simp only [lift_id] at h1
  rw [two_power_aleph0] at h1
  have h2 : #{t : Set ℝ | MeasurableSet t} ^ ℵ₀ ≤ 𝔠 :=
    (power_le_power_right cardinal_measurableSet_le).trans continuum_power_aleph0.le
  exact (cantor 𝔠).not_ge (h1.trans h2)

end Funktor.ScottishBook33
