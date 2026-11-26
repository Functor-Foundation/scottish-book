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

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# `ℓ²`-splittings of a metric space

An `ℓ²`-splitting of a metric space `X` at a base point `o` is a pair of self-maps `fst`, `snd`
of `X` which identify `X` with the `ℓ²`-product of the fibres `fst '' univ` and `snd '' univ`
through `o`. These are the *factor projections* of A. Lytchak, *A question of Ulam and a theorem
of de Rham* (arXiv:2610.00200, 2026), Subsection 2.1.

Following Section 3 of that paper we introduce the centred squared-distance kernel
`k x z = (d(o, x)² + d(o, z)² - d(x, z)²) / 2` and its linear span `V` in `X → ℝ`. A splitting
acts on `V` by pull-back, every `f ∈ V` satisfies `f = f ∘ fst + f ∘ snd`, and `x ↦ k x` is
injective.

## Main definitions

* `Metric.L2Splitting X o`: an `ℓ²`-splitting of `X` at `o`.
* `Metric.L2Splitting.ofIsometryEquiv`: the splitting of `X` induced by an isometry
  `X ≃ᵢ WithLp 2 (A × B)`.
* `Metric.sqDistKernel o x z`: the centred squared-distance kernel.
* `Metric.sqDistKernelSpan o`: the span `V` of the kernel functions.

## Main statements

* `Metric.L2Splitting.dist_sq_fst_add`: `fst` is the nearest-point projection onto its image.
* `Metric.L2Splitting.sqDistKernel_fst`: `k x (fst z) = k (fst x) z`.
* `Metric.L2Splitting.eq_comp_fst_add_comp_snd`: `f = f ∘ fst + f ∘ snd` for `f ∈ V`.
* `Metric.sqDistKernel_injective`: `x ↦ k x` is injective.
-/

@[expose] public section

open WithLp

namespace Metric

variable {X : Type*} [MetricSpace X]

/-- An `ℓ²`-splitting of the metric space `X` at the base point `o`: two self-maps `fst`, `snd`
(the factor projections) such that `x ↦ (fst x, snd x)` is an isometry from `X` onto the
`ℓ²`-product of the two fibres through `o`. -/
structure L2Splitting (X : Type*) [MetricSpace X] (o : X) where
  /-- The projection onto the first factor fibre. -/
  fst : X → X
  /-- The projection onto the second factor fibre. -/
  snd : X → X
  dist_sq : ∀ x y, dist x y ^ 2 = dist (fst x) (fst y) ^ 2 + dist (snd x) (snd y) ^ 2
  fst_fst : ∀ x, fst (fst x) = fst x
  snd_snd : ∀ x, snd (snd x) = snd x
  fst_snd : ∀ x, fst (snd x) = o
  snd_fst : ∀ x, snd (fst x) = o
  exists_fst_snd : ∀ x y, ∃ z, fst z = fst x ∧ snd z = snd y

namespace L2Splitting

variable {o : X} (s : L2Splitting X o)

/-- The splitting with the two factors exchanged. -/
@[simps]
def swap : L2Splitting X o where
  fst := s.snd
  snd := s.fst
  dist_sq x y := by rw [s.dist_sq]; ring
  fst_fst := s.snd_snd
  snd_snd := s.fst_fst
  fst_snd := s.snd_fst
  snd_fst := s.fst_snd
  exists_fst_snd x y := by
    obtain ⟨z, h1, h2⟩ := s.exists_fst_snd y x
    exact ⟨z, h2, h1⟩

@[simp] lemma fst_base : s.fst o = o := by
  simpa [s.snd_fst o] using s.fst_snd (s.fst o)

@[simp] lemma snd_base : s.snd o = o := s.swap.fst_base

lemma ext_point {x y : X} (h1 : s.fst x = s.fst y) (h2 : s.snd x = s.snd y) : x = y := by
  have h := s.dist_sq x y
  rw [h1, h2, dist_self, dist_self] at h
  have : dist x y = 0 := by nlinarith [dist_nonneg (x := x) (y := y)]
  exact dist_eq_zero.mp this

lemma dist_fst_le (x y : X) : dist (s.fst x) (s.fst y) ≤ dist x y := by
  have h := s.dist_sq x y
  have := sq_nonneg (dist (s.snd x) (s.snd y))
  exact (pow_le_pow_iff_left₀ dist_nonneg dist_nonneg two_ne_zero).mp (by nlinarith)

lemma dist_snd_le (x y : X) : dist (s.snd x) (s.snd y) ≤ dist x y := s.swap.dist_fst_le x y

lemma lipschitzWith_fst : LipschitzWith 1 s.fst :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa using s.dist_fst_le x y

lemma lipschitzWith_snd : LipschitzWith 1 s.snd := s.swap.lipschitzWith_fst

lemma continuous_fst : Continuous s.fst := s.lipschitzWith_fst.continuous

lemma continuous_snd : Continuous s.snd := s.lipschitzWith_snd.continuous

/-- Squared distance to the base point splits. -/
lemma dist_base_sq (x : X) : dist x o ^ 2 = dist (s.fst x) o ^ 2 + dist (s.snd x) o ^ 2 := by
  simpa using s.dist_sq x o

/-- `fst` is the nearest-point projection onto its image (Lytchak, Subsection 2.1). -/
lemma dist_sq_fst_add (x : X) {a : X} (ha : s.fst a = a) :
    dist x a ^ 2 = dist (s.fst x) a ^ 2 + dist x (s.fst x) ^ 2 := by
  have h1 := s.dist_sq x a
  have h2 := s.dist_sq x (s.fst x)
  have hsa : s.snd a = o := by rw [← ha]; exact s.snd_fst a
  rw [ha, hsa] at h1
  rw [s.fst_fst, s.snd_fst, dist_self] at h2
  linarith

/-- The point with prescribed coordinates. -/
noncomputable def point (x y : X) : X := (s.exists_fst_snd x y).choose

@[simp] lemma fst_point (x y : X) : s.fst (s.point x y) = s.fst x :=
  (s.exists_fst_snd x y).choose_spec.1

@[simp] lemma snd_point (x y : X) : s.snd (s.point x y) = s.snd y :=
  (s.exists_fst_snd x y).choose_spec.2

/-- A point lies in the first fibre iff its second coordinate is the base point. -/
lemma fst_eq_self_iff {x : X} : s.fst x = x ↔ s.snd x = o := by
  constructor
  · intro h; rw [← h]; exact s.snd_fst x
  · intro h; exact s.ext_point (s.fst_fst x) (by rw [s.snd_fst, h])

end L2Splitting

/-! ### Splittings from isometries with `ℓ²`-products -/

section OfIsometry

variable {A B : Type*} [MetricSpace A] [MetricSpace B]

lemma dist_withLp_two_sq (x y : WithLp 2 (A × B)) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + dist x.snd y.snd ^ 2 := by
  have hp : 0 < (2 : ENNReal).toReal := by norm_num
  rw [prod_dist_eq_add hp]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (by positivity)]

/-- The splitting of `X` induced by an isometry `e : X ≃ᵢ WithLp 2 (A × B)`, at the base point
`e.symm (toLp 2 (a, b))`. -/
noncomputable def L2Splitting.ofIsometryEquiv (e : X ≃ᵢ WithLp 2 (A × B)) (a : A) (b : B) :
    L2Splitting X (e.symm (toLp 2 (a, b))) where
  fst x := e.symm (toLp 2 ((e x).fst, b))
  snd x := e.symm (toLp 2 (a, (e x).snd))
  dist_sq x y := by
    rw [← e.dist_eq x y, dist_withLp_two_sq, e.symm.dist_eq, e.symm.dist_eq,
      dist_withLp_two_sq, dist_withLp_two_sq]
    simp
  fst_fst x := by simp
  snd_snd x := by simp
  fst_snd x := by simp
  snd_fst x := by simp
  exists_fst_snd x y := ⟨e.symm (toLp 2 ((e x).fst, (e y).snd)), by simp, by simp⟩

end OfIsometry

/-! ### The centred squared-distance kernel -/

/-- The centred squared-distance kernel `k x z = (d(o, x)² + d(o, z)² - d(x, z)²) / 2`
(Lytchak, (3.1)). -/
noncomputable def sqDistKernel (o x z : X) : ℝ :=
  (dist o x ^ 2 + dist o z ^ 2 - dist x z ^ 2) / 2

/-- The linear span of the kernel functions `k x`, `x ∈ X`, in `X → ℝ`. -/
noncomputable def sqDistKernelSpan (o : X) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range (sqDistKernel o))

variable (o : X)

lemma sqDistKernel_comm (x z : X) : sqDistKernel o x z = sqDistKernel o z x := by
  simp only [sqDistKernel, dist_comm x z]; ring

@[simp] lemma sqDistKernel_self (x : X) : sqDistKernel o x x = dist o x ^ 2 := by
  simp [sqDistKernel]

@[simp] lemma sqDistKernel_base (x : X) : sqDistKernel o x o = 0 := by
  simp [sqDistKernel, dist_comm]

lemma dist_sq_eq_sqDistKernel (x y : X) :
    dist x y ^ 2 = sqDistKernel o x x + sqDistKernel o y y - 2 * sqDistKernel o x y := by
  simp [sqDistKernel]; ring

/-- The kernel functions determine the point (Lytchak, Lemma 3.1, without the bilinear form). -/
theorem sqDistKernel_injective : Function.Injective (sqDistKernel o) := by
  intro x y h
  have h1 : sqDistKernel o x x = sqDistKernel o y x := congrFun h x
  have h2 : sqDistKernel o x y = sqDistKernel o y y := congrFun h y
  have h3 := sqDistKernel_comm o x y
  have hd := dist_sq_eq_sqDistKernel o x y
  have : dist x y ^ 2 = 0 := by rw [hd]; linarith
  exact dist_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)

lemma apply_base_eq_zero {f : X → ℝ} (hf : f ∈ sqDistKernelSpan o) : f o = 0 := by
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨x, rfl⟩ := hg; simp
  | zero => rfl
  | add f g _ _ hf hg => simp [hf, hg]
  | smul c f _ hf => simp [hf]

namespace L2Splitting

variable {o} (s : L2Splitting X o)

/-- `k x ∘ fst = k (fst x)` (Lytchak, proof of Lemma 3.2). -/
lemma sqDistKernel_fst (x z : X) : sqDistKernel o x (s.fst z) = sqDistKernel o (s.fst x) z := by
  have hx := s.dist_base_sq x
  have hz := s.dist_base_sq z
  have h1 := s.dist_sq x (s.fst z)
  have h2 := s.dist_sq (s.fst x) z
  simp only [s.fst_fst, s.snd_fst] at h1 h2
  simp only [sqDistKernel, dist_comm o] at *
  have := s.dist_base_sq (s.fst z)
  simp only [s.fst_fst, s.snd_fst, dist_self] at this
  have := s.dist_base_sq (s.fst x)
  simp only [s.fst_fst, s.snd_fst, dist_self] at this
  nlinarith

lemma sqDistKernel_snd (x z : X) : sqDistKernel o x (s.snd z) = sqDistKernel o (s.snd x) z :=
  s.swap.sqDistKernel_fst x z

/-- `k x = k x ∘ fst + k x ∘ snd` (Lytchak, proof of Lemma 3.2). -/
lemma sqDistKernel_eq_add (x z : X) :
    sqDistKernel o x z = sqDistKernel o x (s.fst z) + sqDistKernel o x (s.snd z) := by
  have hx := s.dist_base_sq x
  have hz := s.dist_base_sq z
  have h := s.dist_sq x z
  have h1 := s.dist_sq x (s.fst z)
  have h2 := s.dist_sq x (s.snd z)
  have h3 := s.dist_base_sq (s.fst z)
  have h4 := s.dist_base_sq (s.snd z)
  simp only [s.fst_fst, s.snd_fst, s.fst_snd, s.snd_snd, dist_self] at h1 h2 h3 h4
  simp only [sqDistKernel, dist_comm o] at *
  nlinarith

/-- Pull-back by `fst` preserves the span of the kernel functions (Lytchak, Lemma 3.2 (1)). -/
lemma comp_fst_mem {f : X → ℝ} (hf : f ∈ sqDistKernelSpan o) :
    f ∘ s.fst ∈ sqDistKernelSpan o := by
  induction hf using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨x, rfl⟩ := hg
    have : sqDistKernel o x ∘ s.fst = sqDistKernel o (s.fst x) := by
      ext z; exact s.sqDistKernel_fst x z
    rw [this]; exact Submodule.subset_span ⟨_, rfl⟩
  | zero => exact Submodule.zero_mem _
  | add f g _ _ hf hg => exact Submodule.add_mem _ hf hg
  | smul c f _ hf => exact Submodule.smul_mem _ c hf

lemma comp_snd_mem {f : X → ℝ} (hf : f ∈ sqDistKernelSpan o) :
    f ∘ s.snd ∈ sqDistKernelSpan o := s.swap.comp_fst_mem hf

/-- Every `f ∈ V` satisfies `f = f ∘ fst + f ∘ snd` (Lytchak, Lemma 3.2 (2)). -/
lemma eq_comp_fst_add_comp_snd {f : X → ℝ} (hf : f ∈ sqDistKernelSpan o) (z : X) :
    f z = f (s.fst z) + f (s.snd z) := by
  induction hf using Submodule.span_induction with
  | mem g hg => obtain ⟨x, rfl⟩ := hg; exact s.sqDistKernel_eq_add x z
  | zero => simp
  | add f g _ _ hf hg => simp only [Pi.add_apply, hf, hg]; ring
  | smul c f _ hf => simp only [Pi.smul_apply, smul_eq_mul, hf]; ring

/-- The pull-back by `fst` as a linear endomorphism of `V` (Lytchak, Lemma 3.2 (3)). -/
noncomputable def pullback : sqDistKernelSpan o →ₗ[ℝ] sqDistKernelSpan o where
  toFun f := ⟨f.1 ∘ s.fst, s.comp_fst_mem f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] lemma pullback_apply (f : sqDistKernelSpan o) (z : X) :
    (s.pullback f : X → ℝ) z = (f : X → ℝ) (s.fst z) := rfl

lemma pullback_pullback (f : sqDistKernelSpan o) : s.pullback (s.pullback f) = s.pullback f := by
  ext z; simp [s.fst_fst]

/-- The complementary projection is the pull-back by `snd`. -/
lemma sub_pullback (f : sqDistKernelSpan o) : f - s.pullback f = s.swap.pullback f := by
  ext z
  simp [s.eq_comp_fst_add_comp_snd f.2 z]

end L2Splitting

end Metric
