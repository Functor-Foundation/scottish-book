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
import FormalConjectures.ScottishBook.«173»

/-!
# Scottish Book Problem 173: invertible operators are not dense

Proof of `ScottishBook173.scottish_book_173` on `ℓ^∞ = ℕ →ᵇ ℝ`: the right shift `S` has a left
inverse, the left shift `L`, with `L e₀ = 0`. The units `T` with `L T` a unit form an open set
containing `S`; an invertible `T` there would make `L` invertible, which it is not.
The finite-dimensional variant: the spectrum of `T` is finite, so `T - t` is invertible for some
small `t`. The variant `boundedBelow` (Banach's notion of inverse, on the range) swaps the roles:
an injective `T` near `L` with `T S` invertible would put `e₀` in the range of `S`. The variant
`hilbert` (the 2015 commentary) runs the first argument on `ℓ²(w)` for a Hilbert basis `w`, with
the shift along a non-surjective injection `w → w`.
-/

open ScottishBook173 BoundedContinuousFunction

namespace Funktor.ScottishBook173

/-- In a complete normed ring, `L * S = 1` with `L` not a unit shows that the units are not
dense: the units `T` with `L * T` a unit form an open set containing `S`. -/
theorem not_dense_isUnit_of_mul_eq_one {R : Type*} [NormedRing R] [CompleteSpace R] {L S : R}
    (h : L * S = 1) (hL : ¬ IsUnit L) : ¬ Dense {T : R | IsUnit T} := fun hD ↦ by
  have hU : IsOpen {T : R | IsUnit (L * T)} := Units.isOpen.preimage (continuous_const_mul L)
  obtain ⟨T, hT, u, rfl⟩ := hD.inter_open_nonempty _ hU ⟨S, by simp [h]⟩
  exact hL ((Units.isUnit_mul_units L u).1 hT)

/-- If `L S = 1` and `L` is not injective, the invertible operators are not dense. -/
lemma not_dense_of_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L S : F →L[ℝ] F) (hLS : ∀ x, L (S x) = x) (e : F) (he : e ≠ 0) (hLe : L e = 0) :
    ¬ Dense {T : F →L[ℝ] F | IsUnit T} :=
  not_dense_isUnit_of_mul_eq_one (ContinuousLinearMap.ext hLS) fun hL ↦
    he ((ContinuousLinearMap.isUnit_iff_bijective.1 hL).1 (hLe.trans (map_zero L).symm))

/-- `ℓ^∞` as bounded functions on `ℕ`. -/
abbrev E := ℕ →ᵇ ℝ

/-- Left shift `(x₀, x₁, …) ↦ (x₁, x₂, …)`. -/
noncomputable def L : E →L[ℝ] E := compContinuousCLM ℝ ℝ ⟨Nat.succ, continuous_of_discreteTopology⟩

lemma L_apply (x : E) (n : ℕ) : L x n = x (n + 1) := rfl

/-- Right shift `(x₀, x₁, …) ↦ (0, x₀, x₁, …)`. -/
noncomputable def S : E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ofNormedAddCommGroupDiscrete (fun n ↦ if n = 0 then 0 else x (n - 1)) ‖x‖
        (fun n ↦ by
          split_ifs
          · simp
          · exact x.norm_coe_le_norm _)
      map_add' := by intro x y; ext n; simp only [coe_ofNormedAddCommGroupDiscrete, coe_add,
        Pi.add_apply]; split_ifs <;> simp
      map_smul' := by intro c x; ext n; simp only [coe_ofNormedAddCommGroupDiscrete, coe_smul,
        RingHom.id_apply, smul_eq_mul]; split_ifs <;> simp }
    1 (fun x ↦ by
      rw [one_mul]
      refine (norm_le (norm_nonneg _)).2 fun n ↦ ?_
      simp only [LinearMap.coe_mk, AddHom.coe_mk, coe_ofNormedAddCommGroupDiscrete]
      split_ifs
      · simp
      · exact x.norm_coe_le_norm _)

lemma S_apply_succ (x : E) (n : ℕ) : S x (n + 1) = x n := by
  simp [S]

lemma L_S (x : E) : L (S x) = x := by
  ext n
  simp [L_apply, S_apply_succ]

/-- `e₀ = (1, 0, 0, …)`. -/
noncomputable def e₀ : E :=
  ofNormedAddCommGroupDiscrete (fun n ↦ if n = 0 then (1 : ℝ) else 0) 1
    (fun n ↦ by split_ifs <;> simp)

lemma L_e₀ : L e₀ = 0 := by
  ext n; simp [L_apply, e₀]

lemma e₀_ne : e₀ ≠ 0 := fun h ↦ by
  have := congrArg (fun f : E ↦ f 0) h
  simp [e₀] at this

/-- Scottish Book Problem 173 (Eidelheit): the negative answer. -/
theorem scottish_book_173 :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      Dense {T : E →L[ℝ] E | IsUnit T} :=
  fun H ↦ not_dense_of_shift L S L_S e₀ e₀_ne L_e₀ (H E)

/-- In finite dimension the invertible operators are dense, over any complete nontrivially normed
field: the spectrum of `T` is finite, so `T - t` is invertible for some small `t`. -/
theorem dense_isUnit_of_finiteDimensional {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
    [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :
    Dense {T : E →L[𝕜] E | IsUnit T} := by
  have := FiniteDimensional.complete 𝕜 E
  refine Metric.dense_iff.2 fun T r hr ↦ ?_
  have hfin : (spectrum 𝕜 T).Finite := by
    rw [ContinuousLinearMap.spectrum_eq]; exact Module.End.finite_spectrum _
  obtain ⟨t, htr, hts⟩ :=
    ((infinite_of_mem_nhds (0 : 𝕜) (Metric.ball_mem_nhds 0 hr)).sdiff hfin).nonempty
  refine ⟨T - algebraMap 𝕜 _ t, ?_, by simpa using (spectrum.notMem_iff.1 hts).neg⟩
  rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg,
    Algebra.algebraMap_eq_smul_one]
  exact (norm_smul_le _ _).trans_lt <| (mul_le_of_le_one_right (norm_nonneg t)
    ContinuousLinearMap.norm_id_le).trans_lt (mem_ball_zero_iff.1 htr)

/-- In finite dimension the invertible operators are dense. -/
theorem scottish_book_173.variants.finiteDimensional (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    Dense {T : E →L[ℝ] E | IsUnit T} :=
  dense_isUnit_of_finiteDimensional

/- ### Banach's reading: operators bounded below -/

/-- If `L S = 1` and `S` is not surjective, the operators bounded below are not dense: near `L`
every `T` has `T S` invertible, and if `T` is also injective, every point lies in the range of
`S`. -/
lemma not_dense_boundedBelow_of_shift {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (L S : F →L[ℝ] F) (hLS : ∀ x, L (S x) = x) (e : F) (he : ∀ x, S x ≠ e) :
    ¬ Dense {T : F →L[ℝ] F | ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖} := fun hD ↦ by
  have hLS' : L * S = 1 := ContinuousLinearMap.ext hLS
  have hU : IsOpen {T : F →L[ℝ] F | IsUnit (T * S)} :=
    Units.isOpen.preimage (continuous_mul_const S)
  obtain ⟨T, ⟨u, hu⟩, c, hc, hT⟩ := hD.inter_open_nonempty _ hU ⟨L, by simp [hLS']⟩
  have hinj : Function.Injective T := fun x y hxy ↦ by
    have h := hT (x - y)
    rw [map_sub, hxy, sub_self, norm_zero] at h
    have h0 : ‖x - y‖ ≤ 0 := by nlinarith [norm_nonneg (x - y)]
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h0)
  refine he ((↑u⁻¹ : F →L[ℝ] F) (T e)) (hinj ?_)
  have : ((T * S) * ↑u⁻¹ : F →L[ℝ] F) (T e) = T e := by rw [← hu, Units.mul_inv]; rfl
  exact this

/-- `e₀` is not in the range of the right shift. -/
lemma S_ne_e₀ (x : E) : S x ≠ e₀ := fun h ↦ by
  have := congrArg (fun f : E ↦ f 0) h
  simp [S, e₀] at this

/-- Banach's reading (inverse on the range): the operators bounded below are not dense on `ℓ^∞`. -/
theorem scottish_book_173.variants.boundedBelow :
    ¬ ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E],
      Dense {T : E →L[ℝ] E | ∃ c > 0, ∀ x, c * ‖x‖ ≤ ‖T x‖} :=
  fun H ↦ not_dense_boundedBelow_of_shift L S L_S e₀ S_ne_e₀ (H E)

/- ### Every infinite-dimensional Hilbert space (the commentary) -/

local notation "ℓ²(" ι ")" => lp (fun _ : ι ↦ ℝ) 2

namespace Hilbert

open Function

variable {ι : Type*} {σ : ι → ι}

lemma two_toReal_pos : 0 < (2 : ENNReal).toReal := by norm_num

lemma sum_comp_le (hσ : Injective σ) (x : ℓ²(ι)) (s : Finset ι) :
    ∑ i ∈ s, ‖x (σ i)‖ ^ (2 : ENNReal).toReal ≤ ‖x‖ ^ (2 : ENNReal).toReal := by
  have := lp.sum_rpow_le_norm_rpow two_toReal_pos x (s.map ⟨σ, hσ⟩)
  rwa [Finset.sum_map] at this

/-- Restriction along `σ`: `x ↦ x ∘ σ`, of norm at most `1`. -/
noncomputable def restr (hσ : Injective σ) : ℓ²(ι) →L[ℝ] ℓ²(ι) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨x ∘ σ, memℓp_gen' (sum_comp_le hσ x)⟩
      map_add' := fun x y ↦ rfl
      map_smul' := fun c x ↦ rfl }
    1 (fun x ↦ by
      rw [one_mul]
      exact lp.norm_le_of_forall_sum_le two_toReal_pos (norm_nonneg _) (sum_comp_le hσ x))

lemma restr_apply (hσ : Injective σ) (x : ℓ²(ι)) (i : ι) : restr hσ x i = x (σ i) := rfl

lemma norm_extend_rpow (x : ℓ²(ι)) :
    (fun j ↦ ‖extend σ (⇑x) 0 j‖ ^ (2 : ENNReal).toReal) =
      extend σ (fun i ↦ ‖x i‖ ^ (2 : ENNReal).toReal) 0 := by
  ext j
  rw [apply_extend (fun t : ℝ ↦ ‖t‖ ^ (2 : ENNReal).toReal)]
  congr 1
  ext; simp

lemma memℓp_extend (hσ : Injective σ) (x : ℓ²(ι)) : Memℓp (extend σ (⇑x) 0) 2 := by
  refine memℓp_gen ?_
  rw [norm_extend_rpow, summable_extend_zero hσ]
  exact (lp.memℓp x).summable two_toReal_pos

/-- Extension by zero along `σ`: an isometry with `restr ∘ ext = id`. -/
noncomputable def ext (hσ : Injective σ) : ℓ²(ι) →L[ℝ] ℓ²(ι) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨extend σ (⇑x) 0, memℓp_extend hσ x⟩
      map_add' := fun x y ↦ by
        ext j
        change extend σ (⇑(x + y)) 0 j = extend σ x 0 j + extend σ y 0 j
        by_cases h : ∃ i, σ i = j
        · obtain ⟨i, rfl⟩ := h
          rw [hσ.extend_apply, hσ.extend_apply, hσ.extend_apply]
          rfl
        · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h, extend_apply' _ _ _ h]
          simp
      map_smul' := fun c x ↦ by
        ext j
        change extend σ (⇑(c • x)) 0 j = c * extend σ x 0 j
        by_cases h : ∃ i, σ i = j
        · obtain ⟨i, rfl⟩ := h
          rw [hσ.extend_apply, hσ.extend_apply]
          rfl
        · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ h]
          simp }
    1 (fun x ↦ by
      rw [one_mul]
      refine lp.norm_le_of_tsum_le two_toReal_pos (norm_nonneg _) ?_
      change ∑' j, ‖extend σ (⇑x) 0 j‖ ^ (2 : ENNReal).toReal ≤ _
      rw [show (fun j ↦ ‖extend σ (⇑x) 0 j‖ ^ (2 : ENNReal).toReal) = _ from
        norm_extend_rpow x, tsum_extend_zero hσ, lp.norm_rpow_eq_tsum two_toReal_pos])

lemma restr_ext (hσ : Injective σ) (x : ℓ²(ι)) : restr hσ (ext hσ x) = x := by
  ext i
  exact hσ.extend_apply _ _ i

end Hilbert

open Function in
/-- In every infinite-dimensional real Hilbert space the invertible operators are not dense: a
Hilbert basis identifies `E` with `ℓ²(w)`, and `w ≃ Option w` gives a non-surjective injection of
`w` into itself. -/
theorem scottish_book_173.variants.hilbert (E : Type) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hE : ¬ FiniteDimensional ℝ E) :
    ¬ Dense {T : E →L[ℝ] E | IsUnit T} := by
  classical
  obtain ⟨w, b, -⟩ := exists_hilbertBasis ℝ E
  have hw : Infinite w := by
    rw [← not_finite_iff_infinite]
    intro hfin
    have := Fintype.ofFinite w
    exact hE (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)
  obtain ⟨e⟩ : Nonempty (Option w ≃ w) := Cardinal.eq.1 <| by
    rw [Cardinal.mk_option, Cardinal.add_one_eq (Cardinal.aleph0_le_mk w)]
  have hσ : Injective fun i ↦ e (some i) := e.injective.comp (Option.some_injective _)
  have hj : ∀ i, e (some i) ≠ e none := fun i h ↦ by simpa using e.injective h
  let R : E →L[ℝ] ℓ²(w) := b.repr.toContinuousLinearEquiv
  let R' : ℓ²(w) →L[ℝ] E := b.repr.symm.toContinuousLinearEquiv
  refine not_dense_of_shift (R' ∘L Hilbert.restr hσ ∘L R) (R' ∘L Hilbert.ext hσ ∘L R)
    (fun x ↦ by simp [R, R', Hilbert.restr_ext]) (b.repr.symm (lp.single 2 (e none) 1))
    (fun h ↦ ?_) ?_
  · have := congrArg (fun y ↦ b.repr y (e none)) h
    simp [HilbertBasis.repr_self] at this
  · have h0 : Hilbert.restr hσ (lp.single 2 (e none) (1 : ℝ)) = 0 := by
      ext i
      simp [Hilbert.restr_apply, hj i]
    simp [R, R', HilbertBasis.repr_self, h0]

end Funktor.ScottishBook173
