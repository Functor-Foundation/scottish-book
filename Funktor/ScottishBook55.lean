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
import FormalConjectures.ScottishBook.«55»
import FormalConjecturesForMathlib.Algebra.Group.FrechetDegree
import FormalConjecturesForMathlib.Order.CompleteLattice.WellFoundedFinset

/-!
# Scottish Book Problem 55: polynomials bounded near a set factor through a bounded projection

Proof of `ScottishBook55.scottish_book_55` and of the variant `system` (the positive answer of
Auerbach's addendum for Euclidean spaces, for a finite system of polynomials), details in our
words. Work with functions of Fréchet degree `≤ d` (all mixed differences of order `d + 1`
vanish); a polynomial of total degree `d` is one (its restriction to a line is a polynomial of
degree `≤ d` in one variable), and a difference `Δ_h f` lowers the Fréchet degree.

Main claim (`exists_periods`), by induction on the degree: if a continuous `f` is bounded on the
`ε`-neighbourhood of `R`, there is a subspace `N` of periods of `f` (`f (x + v) = f x` for
`v ∈ N`) such that `R` lies within bounded distance of `N`. For the step, every `Δ_h f` with
`‖h‖ < ε / 2` is bounded on the `ε / 2`-neighbourhood of `R`, so the induction gives subspaces
`N_h`; finitely many of them already have the full intersection `K`, and `R` stays within bounded
distance of `K`. For `k ∈ K` the function `x ↦ f (x + k) - f x` is invariant under all small
translations, hence constant `c k`; `c` is additive and continuous, hence linear, and its kernel
consists of periods of `f`. Since `f` is bounded on `R` and on bounded sets, `c` is bounded on
points `k ∈ K` within bounded distance of points of `R`; writing `k = (k - c k • u) + c k • u` with
`c u = 1` then shows that `R` lies within bounded distance of `ker c`.

For a system, intersect the subspaces of periods of the `Wᵢ` (`BddMod.biInf`). Finally the
orthogonal projection onto `Nᗮ`, in coordinates, is the required `φ` (surjective; `m < n` unless
`N = ⊥`, which would make `R` bounded), and `Vᵢ` is `Wᵢ` composed with the inverse coordinates.

General pieces live in the library: `FrechetDegreeLE` and `MvPolynomial.frechetDegreeLE_eval`
(`FormalConjecturesForMathlib/Algebra/Group/FrechetDegree`) and
`WellFoundedLT.exists_finset_iInf_eq`
(`FormalConjecturesForMathlib/Order/CompleteLattice/WellFoundedFinset`).
-/

open ScottishBook55

namespace Funktor.ScottishBook55

open Finset

section LinAlg

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `R` lies within bounded distance of the subspace `N`. -/
def BddMod (N : Submodule ℝ V) (R : Set V) : Prop := ∃ C, ∀ r ∈ R, ∃ v ∈ N, ‖r - v‖ ≤ C

lemma projO_eq_zero {N : Submodule ℝ V} {v : V} (hv : v ∈ N) : Nᗮ.starProjection v = 0 := by
  rw [Submodule.starProjection_orthogonal_val (K := N), (Submodule.starProjection_eq_self_iff).2 hv,
    sub_self]

lemma norm_projO_le {N : Submodule ℝ V} {r v : V} (hv : v ∈ N) :
    ‖Nᗮ.starProjection r‖ ≤ ‖r - v‖ := by
  have h : Nᗮ.starProjection r = Nᗮ.starProjection (r - v) := by
    rw [map_sub, projO_eq_zero hv, sub_zero]
  rw [h]
  exact Submodule.norm_starProjection_apply_le _ _

lemma mem_of_projO_eq_zero {N : Submodule ℝ V} {v : V} (hv : Nᗮ.starProjection v = 0) : v ∈ N := by
  rw [Submodule.starProjection_orthogonal_val (K := N), sub_eq_zero] at hv
  rw [hv]
  exact N.starProjection_apply_mem v

omit [FiniteDimensional ℝ V] in
lemma bddMod_top (R : Set V) : BddMod ⊤ R := ⟨0, fun r _ ↦ ⟨r, trivial, by simp⟩⟩

lemma BddMod.inf {N₁ N₂ : Submodule ℝ V} {R : Set V} (h₁ : BddMod N₁ R) (h₂ : BddMod N₂ R) :
    BddMod (N₁ ⊓ N₂) R := by
  obtain ⟨C₁, hC₁⟩ := h₁
  obtain ⟨C₂, hC₂⟩ := h₂
  set S := (N₁ ⊓ N₂)ᗮ with hS
  set T : S →ₗ[ℝ] V × V := LinearMap.prod (N₁ᗮ.starProjection.toLinearMap ∘ₗ S.subtype)
    (N₂ᗮ.starProjection.toLinearMap ∘ₗ S.subtype) with hTdef
  have hT : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro y hy
    rw [LinearMap.mem_ker, hTdef, LinearMap.prod_apply, Prod.mk_eq_zero] at hy
    have m : (y : V) ∈ N₁ ⊓ N₂ := ⟨mem_of_projO_eq_zero hy.1, mem_of_projO_eq_zero hy.2⟩
    have hb : (y : V) ∈ (N₁ ⊓ N₂) ⊓ (N₁ ⊓ N₂)ᗮ := ⟨m, y.2⟩
    rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hb
    exact Subtype.ext hb
  obtain ⟨K', -, hK'⟩ := T.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hT)
  set K : ℝ := (K' : ℝ)
  have hK0 : 0 ≤ K := K'.2
  have hK : ∀ y, ‖y‖ ≤ K * ‖T y‖ := fun y ↦ ZeroHomClass.bound_of_antilipschitz T hK' y
  refine ⟨K * max C₁ C₂, fun r hr ↦ ?_⟩
  obtain ⟨v₁, hv₁, h1⟩ := hC₁ r hr
  obtain ⟨v₂, hv₂, h2⟩ := hC₂ r hr
  set y : S := ⟨S.starProjection r, S.starProjection_apply_mem r⟩
  have hry : r - (y : V) ∈ N₁ ⊓ N₂ := by
    have := S.sub_starProjection_mem_orthogonal r
    have hSS : Sᗮ = N₁ ⊓ N₂ := by
      rw [hS]
      exact Submodule.orthogonal_orthogonal (K := N₁ ⊓ N₂)
    rwa [hSS] at this
  refine ⟨r - y, hry, ?_⟩
  rw [sub_sub_cancel]
  have e1 : N₁ᗮ.starProjection (y : V) = N₁ᗮ.starProjection r := by
    have := projO_eq_zero (N := N₁) hry.1
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have e2 : N₂ᗮ.starProjection (y : V) = N₂ᗮ.starProjection r := by
    have := projO_eq_zero (N := N₂) hry.2
    rw [map_sub, sub_eq_zero] at this
    exact this.symm
  have hTy : ‖T y‖ ≤ max C₁ C₂ := by
    have hT1 : (T y).1 = N₁ᗮ.starProjection (y : V) := rfl
    have hT2 : (T y).2 = N₂ᗮ.starProjection (y : V) := rfl
    rw [Prod.norm_def, hT1, hT2, e1, e2]
    exact max_le_max ((norm_projO_le hv₁).trans h1) ((norm_projO_le hv₂).trans h2)
  exact (hK y).trans (mul_le_mul_of_nonneg_left hTy hK0)

lemma BddMod.biInf {ι : Type*} (s : Finset ι) (N : ι → Submodule ℝ V) {R : Set V}
    (h : ∀ i ∈ s, BddMod (N i) R) : BddMod (⨅ i ∈ s, N i) R := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bddMod_top R
  | insert a s ha ih =>
    rw [Finset.iInf_insert]
    exact (h a (mem_insert_self _ _)).inf (ih fun i hi ↦ h i (mem_insert_of_mem hi))

end LinAlg

section Main

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- `N` consists of periods of `f`. -/
def IsPeriods (f : V → ℝ) (N : Submodule ℝ V) : Prop := ∀ v ∈ N, ∀ x, f (x + v) = f x

omit [FiniteDimensional ℝ V] in
/-- A function invariant under all small translations is constant. -/
lemma eq_of_forall_small {g : V → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ x h, ‖h‖ < δ → g (x + h) = g x) (x y : V) : g y = g x := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖y - x‖ / δ)
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  set v : V := ((N : ℝ) + 1)⁻¹ • (y - x) with hv
  have hvδ : ‖v‖ < δ := by
    rw [hv, norm_smul, norm_inv, Real.norm_of_nonneg hN1.le, inv_mul_lt_iff₀ hN1]
    rw [div_lt_iff₀ hδ] at hN
    nlinarith [norm_nonneg (y - x)]
  have hk : ∀ k : ℕ, g (x + (k : ℝ) • v) = g x := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_smul, one_smul, ← add_assoc, hg _ _ hvδ, ih]
  have hy : y = x + ((N + 1 : ℕ) : ℝ) • v := by
    rw [hv, smul_smul]
    push_cast
    rw [mul_inv_cancel₀ hN1.ne', one_smul, add_sub_cancel]
  rw [hy, hk]

/-- **Main claim.** A continuous function of Fréchet degree `≤ d`, bounded on the
`ε`-neighbourhood of `R`, has a subspace of periods within bounded distance of `R`. -/
theorem exists_periods (d : ℕ) :
    ∀ (f : V → ℝ), FrechetDegreeLE d f → Continuous f → ∀ (R : Set V) (ε : ℝ),
    0 < ε → (∃ M, ∀ x ∈ Metric.thickening ε R, |f x| ≤ M) →
      ∃ N : Submodule ℝ V, IsPeriods f N ∧ BddMod N R := by
  induction d with
  | zero =>
    intro f hf _ R _ _ _
    exact ⟨⊤, fun v _ x ↦ hf.eq_of_zero _ _, bddMod_top R⟩
  | succ d ih =>
    intro f hf hc R ε hε ⟨M, hM⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    -- the differences `Δ_h f` with `‖h‖ < ε / 2`
    have hstep : ∀ h : {h : V // ‖h‖ < ε / 2}, ∃ N : Submodule ℝ V,
        IsPeriods (fun x ↦ f (x + h.1) - f x) N ∧ BddMod N R := by
      intro h
      refine ih (fun x ↦ f (x + h.1) - f x) (hf.sub_shift h.1)
        ((hc.comp (continuous_id.add continuous_const)).sub hc)
        R (ε / 2) hε2 ⟨2 * M, fun x hx ↦ ?_⟩
      obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.1 hx
      have h1 : x ∈ Metric.thickening ε R :=
        Metric.mem_thickening_iff.2 ⟨z, hz, hxz.trans (by linarith)⟩
      have h2 : x + h.1 ∈ Metric.thickening ε R := by
        refine Metric.mem_thickening_iff.2 ⟨z, hz, ?_⟩
        calc dist (x + h.1) z ≤ dist (x + h.1) x + dist x z := dist_triangle _ _ _
          _ = ‖h.1‖ + dist x z := by rw [dist_eq_norm, add_sub_cancel_left]
          _ < ε := by linarith [h.2]
      calc |f (x + h.1) - f x| ≤ |f (x + h.1)| + |f x| := abs_sub _ _
        _ ≤ 2 * M := by linarith [hM _ h1, hM _ h2]
    choose N hN hB using hstep
    obtain ⟨s, hs⟩ := WellFoundedLT.exists_finset_iInf_eq N
    set K := ⨅ i, N i with hK
    have hBK : BddMod K R := by
      rw [← hs]
      exact BddMod.biInf s N fun i _ ↦ hB i
    -- for `k ∈ K`, `x ↦ f (x + k) - f x` is constant
    have hconst : ∀ k ∈ K, ∀ x, f (x + k) - f x = f k - f 0 := by
      intro k hk x
      have hg : ∀ x h, ‖h‖ < ε / 2 → f (x + h + k) - f (x + h) = f (x + k) - f x := by
        intro x h hh
        have hkN : k ∈ N ⟨h, hh⟩ := (iInf_le N ⟨h, hh⟩) hk
        have : f (x + k + h) - f (x + k) = f (x + h) - f x := hN ⟨h, hh⟩ k hkN x
        rw [add_right_comm] at this
        linarith
      have := eq_of_forall_small hε2 (g := fun x ↦ f (x + k) - f x) hg 0 x
      simpa using this
    -- the additive map `c`
    set c : K →+ ℝ :=
      { toFun := fun k ↦ f k - f 0
        map_zero' := by simp
        map_add' := fun k k' ↦ by
          have := hconst k k.2 k'
          simp only [Submodule.coe_add]
          rw [add_comm (k : V)]
          linarith } with hcdef
    have hccont : Continuous c := (hc.comp continuous_subtype_val).sub continuous_const
    set cL := c.toRealLinearMap hccont with hcL
    have hcL_apply : ∀ k : K, cL k = f k - f 0 := fun k ↦ rfl
    set K₀ := (LinearMap.ker (cL : K →ₗ[ℝ] ℝ)).map K.subtype with hK₀
    refine ⟨K₀, ?_, ?_⟩
    · rintro _ ⟨k, hk, rfl⟩ x
      have h0 : cL k = 0 := hk
      rw [hcL_apply] at h0
      have := hconst k k.2 x
      simp only [Submodule.subtype_apply]
      linarith
    · obtain ⟨C, hC⟩ := hBK
      obtain ⟨MC, hMC⟩ := (isCompact_closedBall (0 : V) |C|).exists_bound_of_continuousOn
        hc.continuousOn
      -- a bound for `c` on the `K`-components of `R`
      have hcb : ∀ r ∈ R, ∃ k : K, ‖r - k‖ ≤ C ∧ |cL k| ≤ M + MC := by
        intro r hr
        obtain ⟨k, hk, hrk⟩ := hC r hr
        refine ⟨⟨k, hk⟩, hrk, ?_⟩
        have hfr : |f r| ≤ M := hM r (Metric.self_subset_thickening hε R hr)
        have hfa : ‖f (r - k)‖ ≤ MC := hMC _ (by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact hrk.trans (le_abs_self C))
        rw [Real.norm_eq_abs] at hfa
        have := hconst k hk (r - k)
        rw [sub_add_cancel] at this
        rw [hcL_apply]
        simp only
        rw [← this]
        calc |f r - f (r - k)| ≤ |f r| + |f (r - k)| := abs_sub _ _
          _ ≤ M + MC := by linarith
      by_cases hz : ∃ u : K, cL u ≠ 0
      · obtain ⟨u, hu⟩ := hz
        set u' : K := (cL u)⁻¹ • u with hu'
        have hcu' : cL u' = 1 := by rw [hu', map_smul, smul_eq_mul, inv_mul_cancel₀ hu]
        refine ⟨C + (M + MC) * ‖(u' : V)‖, fun r hr ↦ ?_⟩
        obtain ⟨k, hrk, hck⟩ := hcb r hr
        set w : K := k - cL k • u' with hw
        have hw0 : cL w = 0 := by rw [hw, map_sub, map_smul, hcu', smul_eq_mul, mul_one, sub_self]
        refine ⟨w, ⟨w, hw0, rfl⟩, ?_⟩
        have hrw : r - (w : V) = (r - k) + cL k • (u' : V) := by
          rw [hw, Submodule.coe_sub, Submodule.coe_smul]
          abel
        rw [hrw]
        calc ‖(r - k) + cL k • (u' : V)‖ ≤ ‖r - k‖ + ‖cL k • (u' : V)‖ := norm_add_le _ _
          _ = ‖r - k‖ + |cL k| * ‖(u' : V)‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ C + (M + MC) * ‖(u' : V)‖ :=
            add_le_add hrk (mul_le_mul_of_nonneg_right hck (norm_nonneg _))
      · push Not at hz
        refine ⟨C, fun r hr ↦ ?_⟩
        obtain ⟨k, hrk, -⟩ := hcb r hr
        exact ⟨k, ⟨k, hz k, rfl⟩, hrk⟩

end Main

theorem scottish_book_55_system : type_of% ScottishBook55.scottish_book_55.variants.system := by
  intro n k W R ε hε hW
  have hcont : ∀ i, Continuous (ev (W i)) := fun i ↦ by
    unfold ev
    exact (MvPolynomial.continuous_eval (W i)).comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ j)
  have hNi : ∀ i, ∃ N : Submodule ℝ (EuclideanSpace ℝ (Fin n)),
      IsPeriods (ev (W i)) N ∧ BddMod N R := fun i ↦ by
    obtain ⟨M, hM⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ)).1 (hW i)
    have hMb : ∀ x ∈ Metric.thickening ε R, |ev (W i) x| ≤ M := fun x hx ↦ by
      have := hM ⟨x, hx, rfl⟩
      rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact exists_periods _ (ev (W i)) ((MvPolynomial.frechetDegreeLE_eval (W i)).comp_addMonoidHom
      (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap.toAddMonoidHom) (hcont i) R ε hε ⟨M, hMb⟩
  choose Ni hper hbdd using hNi
  set N := ⨅ i ∈ (Finset.univ : Finset (Fin k)), Ni i with hN
  have hperN : ∀ i, IsPeriods (ev (W i)) N := fun i v hv x ↦
    hper i v (by
      have : N ≤ Ni i := iInf₂_le i (Finset.mem_univ i)
      exact this hv) x
  obtain ⟨C, hC⟩ : BddMod N R := BddMod.biInf _ Ni fun i _ ↦ hbdd i
  set b := stdOrthonormalBasis ℝ Nᗮ with hb
  set m := Module.finrank ℝ Nᗮ
  set φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) :=
    b.repr.toLinearEquiv.toLinearMap ∘ₗ
      (Nᗮ.orthogonalProjectionOnto : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] Nᗮ) with hφ
  set Vp : Fin k → MvPolynomial (Fin m) ℝ := fun l ↦
    MvPolynomial.bind₁
      (fun i : Fin n ↦ ∑ j,
        MvPolynomial.C ((b j : EuclideanSpace ℝ (Fin n)) i) * MvPolynomial.X j) (W l)
  refine ⟨m, φ, Vp, ?_, fun l x ↦ ?_, ?_, ?_⟩
  · rw [hφ, LinearMap.coe_comp]
    refine b.repr.surjective.comp fun y ↦ ⟨(y : EuclideanSpace ℝ (Fin n)), ?_⟩
    simp
  · have hsym : (b.repr.symm (φ x) : EuclideanSpace ℝ (Fin n)) = Nᗮ.starProjection x := by
      rw [hφ, LinearMap.comp_apply]
      simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
        LinearIsometryEquiv.symm_apply_apply, ContinuousLinearMap.coe_coe]
      rw [Submodule.starProjection_apply]
    have hcoord : ∀ y : EuclideanSpace ℝ (Fin m),
        ev (Vp l) y = ev (W l) (b.repr.symm y : EuclideanSpace ℝ (Fin n)) := by
      intro y
      unfold ev
      rw [show (fun i ↦ ((b.repr.symm y : Nᗮ) : EuclideanSpace ℝ (Fin n)) i) =
          fun i ↦ ∑ j, y j * (b j : EuclideanSpace ℝ (Fin n)) i by
        funext i
        rw [← b.sum_repr_symm y]
        simp [Finset.sum_apply]]
      simp only [Vp, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom]
      rw [← MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂Hom_bind₁, MvPolynomial.coe_eval₂Hom]
      congr 1
      funext i
      simp [mul_comm]
    rw [hcoord, hsym]
    have hx : x = Nᗮ.starProjection x + N.starProjection x := by
      rw [add_comm, Submodule.starProjection_add_starProjection_orthogonal]
    conv_lhs => rw [hx]
    exact hperN l _ (N.starProjection_apply_mem x) _
  · rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin m))]
    refine ⟨C, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    obtain ⟨v, hv, hrv⟩ := hC r hr
    rw [Metric.mem_closedBall, dist_zero_right, hφ, LinearMap.comp_apply]
    simp only [LinearEquiv.coe_coe, LinearIsometryEquiv.coe_toLinearEquiv,
      LinearIsometryEquiv.norm_map]
    have h1 : ‖Nᗮ.orthogonalProjectionOnto r‖ = ‖Nᗮ.starProjection r‖ := by
      rw [Submodule.starProjection_apply, Submodule.coe_norm]
    change ‖Nᗮ.orthogonalProjectionOnto r‖ ≤ C
    rw [h1]
    exact (norm_projO_le hv).trans hrv
  · intro hR
    by_contra hmn
    have hfin := N.finrank_add_finrank_orthogonal
    have hn : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
    have hNbot : N = ⊥ := by
      rw [← Submodule.finrank_eq_zero]
      change ¬ Module.finrank ℝ Nᗮ < n at hmn
      omega
    apply hR
    rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
    refine ⟨C, fun r hr ↦ ?_⟩
    obtain ⟨v, hv, hrv⟩ := hC r hr
    rw [hNbot, Submodule.mem_bot] at hv
    simpa [hv] using hrv

theorem scottish_book_55 : type_of% ScottishBook55.scottish_book_55 := by
  intro n W R ε hε hW
  obtain ⟨m, φ, V, -, hV, hφR, -⟩ := scottish_book_55_system n 1 (fun _ ↦ W) R ε hε (fun _ ↦ hW)
  exact ⟨m, φ.toAffineMap, V 0, hV 0, hφR⟩

end Funktor.ScottishBook55
