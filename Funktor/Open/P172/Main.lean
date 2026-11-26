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
import FormalConjectures.ScottishBook.«172»

/-!
# Scottish Book Problem 172, the literal reading (arbitrary sets of functionals)

If property (a) is required for arbitrary sets of functionals, it fails in every
infinite-dimensional separable Banach space, so the question of the problem has a positive answer
for a trivial reason.

* `exists_vanishing`: in an infinite-dimensional normed space there is a functional of norm one
  vanishing on a given finite set.
* `exists_seq`: in an infinite-dimensional separable normed space there is a sequence of
  functionals of norm one converging weak* to zero.
* `zero_notMem`: for such a sequence `f`, zero is not a weak* sequential limit of the set
  `badSet f = {fₘ + m fₙ : m ≥ 2}`.
* `not_propASet`: property (a) for arbitrary sets fails in every infinite-dimensional separable
  Banach space.
* `propB_of_finiteDimensional`: property (b) holds in every finite-dimensional space.
* `tendsto_of_pointwise`, `propASet_of_finiteDimensional`: in a finite-dimensional space weak*
  convergence is convergence in norm, so property (a) holds for arbitrary sets.
* `main`, `iff_finiteDimensional`: the statements `scottish_book_172.variants.arbitrary_sets` and
  `scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional`.
-/

namespace Funktor.Open.P172

open ScottishBook172 Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In an infinite-dimensional normed space there is a functional of norm one vanishing on a given
finite set. -/
theorem exists_vanishing (hE : ¬ FiniteDimensional ℝ E) (s : Finset E) :
    ∃ f : StrongDual ℝ E, ‖f‖ = 1 ∧ ∀ x ∈ s, f x = 0 := by
  classical
  set S : Submodule ℝ E := Submodule.span ℝ (s : Set E) with hS
  have : FiniteDimensional ℝ S := FiniteDimensional.span_finset ℝ s
  have hcl : IsClosed (S : Set E) := S.closed_of_finiteDimensional
  obtain ⟨y, hy⟩ : ∃ y, y ∉ S := by
    by_contra hc
    exact hE ⟨⟨s, eq_top_iff.2 fun x _ ↦ by_contra fun hx ↦ hc ⟨x, hx⟩⟩⟩
  have hy' : ‖S.mkQ y‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    simpa using hy
  obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ (S.mkQ y) hy'
  set h : StrongDual ℝ E := g.comp S.mkQL with hh
  have hne : h ≠ 0 := by
    intro h0
    have : h y = ‖S.mkQ y‖ := hg
    rw [h0] at this
    exact hy' this.symm
  have hnorm : ‖h‖ ≠ 0 := norm_ne_zero_iff.2 hne
  refine ⟨‖h‖⁻¹ • h, ?_, fun x hx ↦ ?_⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
  · have hx' : S.mkQ x = 0 := by
      simpa using Submodule.subset_span (s := (s : Set E)) hx
    have : h x = g (S.mkQ x) := rfl
    simp [this, hx']

/-- In an infinite-dimensional separable normed space there is a sequence of functionals of norm
one converging weak* to zero. -/
theorem exists_seq [TopologicalSpace.SeparableSpace E] (hE : ¬ FiniteDimensional ℝ E) :
    ∃ f : ℕ → StrongDual ℝ E, (∀ n, ‖f n‖ = 1) ∧ ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0) := by
  classical
  have : Nonempty E := ⟨0⟩
  have hd : DenseRange (TopologicalSpace.denseSeq E) := TopologicalSpace.denseRange_denseSeq E
  choose f hf1 hf0 using
    fun n ↦ exists_vanishing hE ((Finset.range n).image (TopologicalSpace.denseSeq E))
  refine ⟨f, hf1, fun x ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := hd.exists_dist_lt x hε
  refine ⟨k + 1, fun n hn ↦ ?_⟩
  have h0 : f n (TopologicalSpace.denseSeq E k) = 0 :=
    hf0 n _ (Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega)))
  rw [Real.dist_eq, sub_zero]
  calc |f n x| = ‖f n (x - TopologicalSpace.denseSeq E k)‖ := by
        rw [map_sub, h0, sub_zero, Real.norm_eq_abs]
    _ ≤ ‖f n‖ * ‖x - TopologicalSpace.denseSeq E k‖ := (f n).le_opNorm _
    _ = ‖x - TopologicalSpace.denseSeq E k‖ := by rw [hf1, one_mul]
    _ < ε := by rwa [← dist_eq_norm]

/-- The set `{fₘ + m fₙ : m ≥ 2}`. -/
def badSet (f : ℕ → StrongDual ℝ E) : Set (StrongDual ℝ E) :=
  {g | ∃ m n : ℕ, 2 ≤ m ∧ g = f m + (m : ℝ) • f n}

/-- Zero is not a weak* sequential limit of the set `{fₘ + m fₙ : m ≥ 2}` when the `fₙ` have norm
one and converge weak* to zero. -/
theorem zero_notMem [CompleteSpace E] {f : ℕ → StrongDual ℝ E} (hf1 : ∀ n, ‖f n‖ = 1)
    (hf0 : ∀ x, Tendsto (fun n ↦ f n x) atTop (𝓝 0)) :
    (0 : StrongDual ℝ E) ∉ weakStarSeqClosure E (badSet f) := by
  rintro ⟨g, hg, hlim⟩
  choose m n hm hgmn using hg
  -- the sequence `g` is bounded in norm, hence `m` is bounded
  obtain ⟨C, hC⟩ : ∃ C, ∀ k, ‖g k‖ ≤ C := by
    refine banach_steinhaus fun x ↦ ?_
    obtain ⟨C, hC⟩ := (hlim x).norm.bddAbove_range
    exact ⟨C, fun k ↦ hC ⟨k, rfl⟩⟩
  have hmC : ∀ k, m k ≤ ⌈C + 1⌉₊ := by
    intro k
    have h1 : ‖(m k : ℝ) • f (n k)‖ = m k := by
      rw [norm_smul, hf1, mul_one, Real.norm_natCast]
    have h2 : (m k : ℝ) • f (n k) = g k - f (m k) := by rw [hgmn k]; abel
    have h3 : (m k : ℝ) ≤ C + 1 := by
      calc (m k : ℝ) = ‖g k - f (m k)‖ := by rw [← h1, h2]
        _ ≤ ‖g k‖ + ‖f (m k)‖ := norm_sub_le _ _
        _ ≤ C + 1 := by rw [hf1]; linarith [hC k]
    exact Nat.cast_le.1 (h3.trans (Nat.le_ceil _))
  -- some value `m₀` of `m` is taken infinitely often
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∃ᶠ k in atTop, m k = m₀ := by
    by_contra hcon
    have hev : ∀ᶠ k in atTop, ∀ m₀ ∈ Finset.range (⌈C + 1⌉₊ + 1), m k ≠ m₀ :=
      (eventually_all_finset _).2 fun m₀ _ ↦ not_frequently.1 fun h ↦ hcon ⟨m₀, h⟩
    obtain ⟨k, hk⟩ := hev.exists
    exact hk (m k) (Finset.mem_range.2 (Nat.lt_succ_of_le (hmC k))) rfl
  have h2m : 2 ≤ m₀ := by
    obtain ⟨k, hk⟩ := hm₀.exists
    exact hk ▸ hm k
  have h2m' : (2 : ℝ) ≤ m₀ := by exact_mod_cast h2m
  by_cases hn : ∃ n₀, ∃ᶠ k in atTop, m k = m₀ ∧ n k = n₀
  · -- a single element of the set occurs infinitely often, so it is zero
    obtain ⟨n₀, hn₀⟩ := hn
    have hzero : f m₀ + (m₀ : ℝ) • f n₀ = 0 := by
      ext y
      by_contra hne
      have hev : ∀ᶠ k in atTop, g k y ≠ (f m₀ + (m₀ : ℝ) • f n₀) y :=
        (hlim y).eventually_ne (Ne.symm hne)
      obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := (hn₀.and_eventually hev).exists
      exact hk3 (by rw [hgmn k, hk1, hk2])
    have h1 : ‖(m₀ : ℝ) • f n₀‖ = m₀ := by
      rw [norm_smul, hf1, mul_one, Real.norm_natCast]
    have h2 : (m₀ : ℝ) • f n₀ = -f m₀ := eq_neg_of_add_eq_zero_right hzero
    rw [h2, norm_neg, hf1] at h1
    linarith
  · -- otherwise `n` tends to infinity along the indices with `m = m₀`
    obtain ⟨x, hx⟩ : ∃ x, f m₀ x ≠ 0 := by
      by_contra hcon
      have : f m₀ = 0 := by
        ext y
        by_contra hy
        exact hcon ⟨y, hy⟩
      have h1 := hf1 m₀
      rw [this, norm_zero] at h1
      exact zero_ne_one h1
    have hpos : 0 < |f m₀ x| := abs_pos.2 hx
    have hm₀pos : (0 : ℝ) < m₀ := by linarith
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (hf0 x) (|f m₀ x| / (2 * m₀)) (by positivity)
    have hev1 : ∀ᶠ k in atTop, ∀ n₀ ∈ Finset.range N, ¬(m k = m₀ ∧ n k = n₀) :=
      (eventually_all_finset _).2 fun n₀ _ ↦ not_frequently.1 fun h ↦ hn ⟨n₀, h⟩
    have hev2 : ∀ᶠ k in atTop, |g k x| < |f m₀ x| / 2 := by
      have := Metric.tendsto_atTop.1 (hlim x) (|f m₀ x| / 2) (by positivity)
      obtain ⟨K, hK⟩ := this
      filter_upwards [eventually_ge_atTop K] with k hk
      simpa [Real.dist_eq] using hK k hk
    obtain ⟨k, hk1, hk2, hk3⟩ := (hm₀.and_eventually (hev1.and hev2)).exists
    have hnk : N ≤ n k := by
      by_contra hlt
      exact hk2 (n k) (Finset.mem_range.2 (not_le.1 hlt)) ⟨hk1, rfl⟩
    have hsmall : |f (n k) x| < |f m₀ x| / (2 * m₀) := by
      simpa [Real.dist_eq] using hN (n k) hnk
    have hval : g k x = f m₀ x + m₀ * f (n k) x := by
      rw [hgmn k, hk1]; simp
    have hprod : |(m₀ : ℝ) * f (n k) x| < |f m₀ x| / 2 := by
      rw [abs_mul, abs_of_pos hm₀pos]
      calc (m₀ : ℝ) * |f (n k) x| < m₀ * (|f m₀ x| / (2 * m₀)) :=
            mul_lt_mul_of_pos_left hsmall hm₀pos
        _ = |f m₀ x| / 2 := by field_simp
    have htri : |f m₀ x| ≤ |g k x| + |(m₀ : ℝ) * f (n k) x| := by
      have : f m₀ x = g k x - m₀ * f (n k) x := by rw [hval]; ring
      calc |f m₀ x| = |g k x - m₀ * f (n k) x| := by rw [← this]
        _ ≤ |g k x| + |(m₀ : ℝ) * f (n k) x| := abs_sub _ _
    linarith

/-- Property (a) for arbitrary sets fails in every infinite-dimensional separable Banach space. -/
theorem not_propASet [CompleteSpace E] [TopologicalSpace.SeparableSpace E]
    (hE : ¬ FiniteDimensional ℝ E) : ¬ PropASet E := by
  obtain ⟨f, hf1, hf0⟩ := exists_seq hE
  intro h
  refine zero_notMem hf1 hf0 (h (badSet f) ⟨fun k ↦ f (k + 2), fun k ↦ ?_, fun x ↦ ?_⟩)
  · refine ⟨fun n ↦ f (k + 2) + ((k + 2 : ℕ) : ℝ) • f n, fun n ↦ ⟨k + 2, n, by omega, rfl⟩,
      fun x ↦ ?_⟩
    simpa using ((hf0 x).const_mul (((k + 2 : ℕ) : ℝ))).const_add (f (k + 2) x)
  · exact (hf0 x).comp (tendsto_add_atTop_nat 2)

/-- Property (b) holds in every finite-dimensional space: every element of the second dual is an
evaluation at a point. -/
theorem propB_of_finiteDimensional [FiniteDimensional ℝ E] : PropB E := by
  intro g f hgf φ
  let ψ : Module.Dual ℝ (Module.Dual ℝ E) :=
    φ.toLinearMap ∘ₗ
      (LinearMap.toContinuousLinearMap : (E →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (E →L[ℝ] ℝ)).toLinearMap
  obtain ⟨x, hx⟩ := (Module.evalEquiv ℝ E).surjective ψ
  have key : ∀ h : StrongDual ℝ E, φ h = h x := by
    intro h
    have h1 : ψ (h : E →ₗ[ℝ] ℝ) = φ h := by
      have e : LinearMap.toContinuousLinearMap (h : E →ₗ[ℝ] ℝ) = h := by ext y; simp
      simp [ψ, e]
    rw [← h1, ← hx]
    simp
  simpa [key] using hgf x

/-- In a finite-dimensional space weak* convergence of functionals is convergence in norm. -/
theorem tendsto_of_pointwise [FiniteDimensional ℝ E] {g : ℕ → StrongDual ℝ E}
    {f : StrongDual ℝ E} (h : ∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) :
    Tendsto g atTop (𝓝 f) := by
  classical
  let b := Module.finBasis ℝ E
  let T : StrongDual ℝ E →ₗ[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
    { toFun := fun h i ↦ h (b i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hT : LinearMap.ker T = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro h hh
    have h0 : (h : E →ₗ[ℝ] ℝ) = 0 := b.ext fun i ↦ by simpa [T] using congrFun hh i
    ext x
    simpa using congrArg (fun F : E →ₗ[ℝ] ℝ ↦ F x) h0
  obtain ⟨K, -, hK⟩ := T.exists_antilipschitzWith hT
  have hTg : Tendsto (fun n ↦ T (g n)) atTop (𝓝 (T f)) := tendsto_pi_nhds.2 fun i ↦ h (b i)
  rw [tendsto_iff_dist_tendsto_zero] at hTg ⊢
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hK.le_mul_dist (g n) f) ?_
  simpa using hTg.const_mul (K : ℝ)

/-- Property (a) for arbitrary sets holds in every finite-dimensional space. -/
theorem propASet_of_finiteDimensional [FiniteDimensional ℝ E] : PropASet E := by
  rintro W f ⟨h, hh, hlim⟩
  choose g hgW hg using hh
  have hnorm : ∀ k, Tendsto (g k) atTop (𝓝 (h k)) := fun k ↦ tendsto_of_pointwise (hg k)
  have hex : ∀ k : ℕ, ∃ n, dist (g k n) (h k) < 1 / ((k : ℝ) + 1) := fun k ↦
    ((Metric.tendsto_atTop.1 (hnorm k)) _ (by positivity)).imp fun N hN ↦ hN N le_rfl
  choose n hn using hex
  refine ⟨fun k ↦ g k (n k), fun k ↦ hgW k (n k), fun x ↦ ?_⟩
  have hf : Tendsto h atTop (𝓝 f) := tendsto_of_pointwise hlim
  have hd : Tendsto (fun k ↦ g k (n k)) atTop (𝓝 f) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (g := fun k : ℕ ↦ 1 / ((k : ℝ) + 1) + dist (h k) f)
      (fun k ↦ ?_) ?_
    · have := dist_triangle (g k (n k)) (h k) f
      linarith [hn k]
    · simpa using tendsto_one_div_add_atTop_nhds_zero_nat.add (tendsto_iff_dist_tendsto_zero.1 hf)
  exact ((ContinuousLinearMap.apply ℝ ℝ x).continuous.tendsto f).comp hd

/-- A separable Banach space has property (a) for arbitrary sets if and only if it is
finite-dimensional: `scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional`. -/
theorem iff_finiteDimensional :
    type_of% @scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional := by
  intro E _ _ _ _
  refine ⟨fun h ↦ ?_, fun h ↦ propASet_of_finiteDimensional⟩
  by_contra hE
  exact not_propASet hE h

/-- The literal reading of Scottish Book Problem 172:
`scottish_book_172.variants.arbitrary_sets`. -/
theorem main : type_of% @scottish_book_172.variants.arbitrary_sets := by
  intro E _ _ _ _ hA
  have : FiniteDimensional ℝ E := (iff_finiteDimensional E).1 hA
  exact propB_of_finiteDimensional

end Funktor.Open.P172

#print axioms Funktor.Open.P172.main
#print axioms Funktor.Open.P172.iff_finiteDimensional
