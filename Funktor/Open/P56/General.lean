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
import Funktor.Open.P56.CounterMain

/-!
# Scottish Book Problem 56: the cyclic form on an arbitrary space with a coloured Hamel basis

Instead of a product `G × G × G` we take any normed space `E` with a Hamel basis `b` whose index
set is coloured by `col : ι → Fin 3`. The three blocks are the spans of the basis vectors of each
colour, `proj b col k` is the (algebraic) projection onto the `k`-th block and

`cycG b col Λ x = 2 (β(x₁, x₀) + β(x₂, x₁) + β(x₀, x₂))`, `xₖ = proj b col k x`.

Under the hypotheses `HypU3` (universality within each colour) and `HypS`:

* `cycG_not_blowUp`: the form has no blow-up sequence;
* `cycG_not_continuous`: if the basis is infinite, the form is not continuous.

The topology of `E` enters only through sequences lying in a finitely generated subspace, so no
compatibility between the blocks and the norm is needed.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset Filter Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type}
  (b : Module.Basis ι ℝ E) (col : ι → Fin 3) (Λ : ι → E →ₗ[ℝ] ℝ)

/-- The algebraic projection onto the span of the basis vectors of colour `k`. -/
noncomputable def proj (k : Fin 3) : E →ₗ[ℝ] E :=
  b.constr ℝ fun h ↦ if col h = k then b h else 0

theorem proj_basis (k : Fin 3) (h : ι) :
    proj b col k (b h) = if col h = k then b h else 0 := by
  unfold proj
  rw [Module.Basis.constr_basis]

theorem proj_sum (x : E) : proj b col 0 x + proj b col 1 x + proj b col 2 x = x := by
  have h : proj b col 0 + proj b col 1 + proj b col 2 = LinearMap.id := by
    apply b.ext
    intro h
    simp only [LinearMap.add_apply, proj_basis, LinearMap.id_apply]
    generalize col h = c
    fin_cases c <;> simp
  have := LinearMap.congr_fun h x
  simpa using this

/-- The bilinear form of the cyclic quadratic form. -/
noncomputable def Cf : E →ₗ[ℝ] E →ₗ[ℝ] ℝ :=
  (betaF b Λ).compl₁₂ (proj b col 1) (proj b col 0) +
    (betaF b Λ).compl₁₂ (proj b col 2) (proj b col 1) +
    (betaF b Λ).compl₁₂ (proj b col 0) (proj b col 2)

theorem Cf_apply (x y : E) :
    Cf b col Λ x y = betaF b Λ (proj b col 1 x) (proj b col 0 y) +
      betaF b Λ (proj b col 2 x) (proj b col 1 y) +
      betaF b Λ (proj b col 0 x) (proj b col 2 y) := by
  simp [Cf, LinearMap.compl₁₂_apply]

/-- The cyclic quadratic form. -/
noncomputable def cycG (x : E) : ℝ := 2 * Cf b col Λ x x

theorem isOfDegree_bilin (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) : IsOfDegree (fun x ↦ 2 * C x x) 2 := by
  intro x h
  refine ⟨![2 * C x x, 2 * (C x h + C h x), 2 * C h h], fun t ↦ ?_⟩
  simp [Fin.sum_univ_succ]
  ring

theorem isOfDegree_cycG : IsOfDegree (cycG b col Λ) 2 :=
  isOfDegree_bilin (Cf b col Λ)

/-- The three cyclic triples of colours. -/
def IsCyc (k k1 k2 : Fin 3) : Prop :=
  (k = 0 ∧ k1 = 1 ∧ k2 = 2) ∨ (k = 1 ∧ k1 = 2 ∧ k2 = 0) ∨ (k = 2 ∧ k1 = 0 ∧ k2 = 1)

theorem cycG_add_basis (x : E) (h : ι) (k k1 k2 : Fin 3) (hk : IsCyc k k1 k2)
    (hc : col h = k1) :
    cycG b col Λ (x + b h) = cycG b col Λ x + 2 * betaF b Λ (b h) (proj b col k x) +
      2 * betaF b Λ (proj b col k2 x) (b h) := by
  rcases hk with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
  · simp [cycG, Cf_apply, proj_basis, hc, map_add]
    ring

/-- The hypothesis `(U)` with a prescribed colour of the index. -/
def HypU3 : Prop :=
  ∀ a : ℕ → E, LinearIndependent ℝ a → ∀ (t : ℕ → ℝ) (T : Set ι), T.Countable →
    ∀ k : Fin 3, ∃ h, h ∉ T ∧ col h = k ∧ ∀ n, Λ h (a n) = t n

theorem exists_code3 (hU : HypU3 col Λ) (hS : HypS b Λ) (p q : ℕ → E)
    (hp : LinearIndependent ℝ p) (t : ℕ → ℝ) (k : Fin 3) :
    ∃ h, col h = k ∧ (∀ n, betaF b Λ (b h) (p n) = t n) ∧
      ∀ n, betaF b Λ (q n) (b h) = 0 := by
  have hT : (⋃ n : ℕ, ⋃ h'' ∈ (b.repr (q n)).support, {h' | Λ h'' (b h') ≠ 0}).Countable :=
    Set.countable_iUnion fun n ↦ (Finset.countable_toSet _).biUnion fun h'' _ ↦ hS h''
  obtain ⟨h, hhT, hcol, hh⟩ := hU p hp t _ hT k
  refine ⟨h, hcol, fun n ↦ by rw [betaF_basis, hh n], fun n ↦ ?_⟩
  unfold betaF
  rw [Module.Basis.constr_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun h'' hh'' ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  have : Λ h'' (b h) = 0 := by
    by_contra hne
    apply hhT
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨n, h'', hh'', hne⟩
  rw [this, mul_zero]

/-- A bilinear form is continuous along null sequences in a finitely generated subspace. -/
theorem tendsto_bilin (C : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (W : Submodule ℝ E) (hW : W.FG) (u : ℕ → E)
    (hu : ∀ n, u n ∈ W) (hu0 : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun n ↦ C (u n) (u n)) atTop (𝓝 0) := by
  have : Module.Finite ℝ W := Module.Finite.iff_fg.mpr hW
  let B' : W →L[ℝ] W →L[ℝ] ℝ := (C.domRestrict₁₂ W W).toContinuousBilinearMap
  have hu' : Tendsto (fun n ↦ (⟨u n, hu n⟩ : W)) atTop (𝓝 0) := by
    rw [tendsto_subtype_rng]
    exact hu0
  have hc : Continuous fun q : W × W ↦ B' q.1 q.2 := B'.continuous₂
  have h := (hc.tendsto (0, 0)).comp (hu'.prodMk_nhds hu')
  simp only [map_zero] at h
  exact h

variable {b col Λ}

theorem cycG_not_blowUp (hU : HypU3 col Λ) (hS : HypS b Λ) :
    ¬ HasBlowUpSequence (cycG b col Λ) := by
  rintro ⟨x, hx0, hx⟩
  have key : ∀ (φ : ℕ → ℕ) (y : E), StrictMono φ →
      (∀ n, cycG b col Λ (x (φ n) + y) = 0) → False := by
    intro φ y hφ hy
    have h := (hx y).comp hφ.tendsto_atTop
    have h0 : Tendsto ((fun n ↦ |cycG b col Λ (x n + y)|) ∘ φ) atTop (𝓝 0) := by
      have : ((fun n ↦ |cycG b col Λ (x n + y)|) ∘ φ) = fun _ ↦ (0 : ℝ) := by
        funext n
        simp [hy n]
      rw [this]
      exact tendsto_const_nhds
    exact not_tendsto_atTop_of_tendsto_nhds h0 h
  by_cases hfg : (Submodule.span ℝ (Set.range x)).FG
  · have m : ∀ n, x n ∈ Submodule.span ℝ (Set.range x) :=
      fun n ↦ Submodule.subset_span (Set.mem_range_self n)
    have t := tendsto_bilin (Cf b col Λ) _ hfg x m hx0
    have hlim : Tendsto (fun n ↦ |cycG b col Λ (x n + 0)|) atTop (𝓝 0) := by
      have h := (t.const_mul 2).abs
      simp only [mul_zero, abs_zero] at h
      refine h.congr fun n ↦ ?_
      rw [add_zero]
      rfl
    exact not_tendsto_atTop_of_tendsto_nhds hlim (hx 0)
  · have hex : ∃ k : Fin 3, ¬ (Submodule.span ℝ (Set.range fun n ↦ proj b col k (x n))).FG := by
      by_contra hall
      push Not at hall
      apply hfg
      have hsup := ((hall 0).sup (hall 1)).sup (hall 2)
      have hfd : FiniteDimensional ℝ
          ↥((Submodule.span ℝ (Set.range fun n ↦ proj b col 0 (x n)) ⊔
            Submodule.span ℝ (Set.range fun n ↦ proj b col 1 (x n))) ⊔
            Submodule.span ℝ (Set.range fun n ↦ proj b col 2 (x n))) :=
        Module.Finite.iff_fg.mpr hsup
      have hle : Submodule.span ℝ (Set.range x) ≤
          (Submodule.span ℝ (Set.range fun n ↦ proj b col 0 (x n)) ⊔
            Submodule.span ℝ (Set.range fun n ↦ proj b col 1 (x n))) ⊔
            Submodule.span ℝ (Set.range fun n ↦ proj b col 2 (x n)) := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        rw [← proj_sum b col (x n)]
        exact add_mem (add_mem
          (Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.subset_span (Set.mem_range_self n))))
          (Submodule.mem_sup_left (Submodule.mem_sup_right
            (Submodule.subset_span (Set.mem_range_self n)))))
          (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_range_self n)))
      have := Submodule.finiteDimensional_of_le hle
      exact Module.Finite.iff_fg.mp this
    obtain ⟨k, hk⟩ := hex
    obtain ⟨φ, hφ, hli⟩ := exists_indep_subseq _ hk
    obtain ⟨k1, k2, hcyc⟩ : ∃ k1 k2 : Fin 3, IsCyc k k1 k2 := by
      fin_cases k
      · exact ⟨1, 2, Or.inl ⟨rfl, rfl, rfl⟩⟩
      · exact ⟨2, 0, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨0, 1, Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
    obtain ⟨h, hcol, hh1, hh2⟩ := exists_code3 b col Λ hU hS
      (fun n ↦ proj b col k (x (φ n))) (fun n ↦ proj b col k2 (x (φ n))) hli
      (fun n ↦ -cycG b col Λ (x (φ n)) / 2) k1
    refine key φ (b h) hφ fun n ↦ ?_
    rw [cycG_add_basis b col Λ _ h k k1 k2 hcyc hcol, hh1 n, hh2 n]
    ring

theorem cycG_not_continuous [Infinite ι] (hU : HypU3 col Λ) :
    ¬ Continuous (cycG b col Λ) := by
  intro hc
  -- the colour `0` occurs infinitely often
  have hinf : {h | col h = 0}.Infinite := by
    intro hfin
    have hli0 : LinearIndependent ℝ fun n ↦ b (Infinite.natEmbedding ι n) :=
      b.linearIndependent.comp _ (Infinite.natEmbedding ι).injective
    obtain ⟨h, hh, hcol, -⟩ := hU _ hli0 (fun _ ↦ 0) _ hfin.countable 0
    exact hh hcol
  obtain ⟨j, hjinj, hjcol⟩ : ∃ j : ℕ → ι, Function.Injective j ∧ ∀ n, col (j n) = 0 :=
    ⟨fun n ↦ (hinf.natEmbedding _ n : ι),
      fun m n h ↦ (hinf.natEmbedding _).injective (Subtype.ext h),
      fun n ↦ (hinf.natEmbedding _ n).2⟩
  obtain ⟨c, hc0, hcdef⟩ : ∃ c : ℕ → ℝ, (∀ n, c n ≠ 0) ∧
      ∀ n, c n = (((n : ℝ) + 1) * (‖b (j n)‖ + 1))⁻¹ :=
    ⟨_, fun n ↦ by positivity, fun _ ↦ rfl⟩
  have hli : LinearIndependent ℝ fun n ↦ c n • b (j n) := by
    have h1 : LinearIndependent ℝ fun n ↦ b (j n) := b.linearIndependent.comp _ hjinj
    exact h1.units_smul fun n ↦ Units.mk0 (c n) (hc0 n)
  have hnull : Tendsto (fun n ↦ c n • b (j n)) atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [norm_smul, hcdef, Real.norm_eq_abs, abs_inv,
      abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1) * (‖b (j n)‖ + 1)),
      one_div, mul_inv, mul_assoc]
    apply mul_le_of_le_one_right (by positivity)
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith
  obtain ⟨h, -, hcol, hh⟩ := hU _ hli (fun _ ↦ 1) ∅ Set.countable_empty 1
  have hpts : Tendsto (fun n ↦ c n • b (j n) + b h) atTop (𝓝 (0 + b h)) :=
    hnull.add tendsto_const_nhds
  have hval := (hc.tendsto (0 + b h)).comp hpts
  have e1 : ∀ n, cycG b col Λ (c n • b (j n) + b h) = 2 := by
    intro n
    have p0 : proj b col 0 (c n • b (j n)) = c n • b (j n) := by
      rw [map_smul, proj_basis, if_pos (hjcol n)]
    have p1 : proj b col 1 (c n • b (j n)) = 0 := by
      rw [map_smul, proj_basis, if_neg (by rw [hjcol n]; decide), smul_zero]
    have p2 : proj b col 2 (c n • b (j n)) = 0 := by
      rw [map_smul, proj_basis, if_neg (by rw [hjcol n]; decide), smul_zero]
    have cz : cycG b col Λ (c n • b (j n)) = 0 := by
      unfold cycG
      rw [Cf_apply, p0, p1, p2]
      simp
    rw [cycG_add_basis b col Λ _ h 0 1 2 (Or.inl ⟨rfl, rfl, rfl⟩) hcol, cz, p0, p2, betaF_basis,
      hh n]
    simp
  have e2 : cycG b col Λ (0 + b h) = 0 := by
    simp [cycG, Cf_apply, proj_basis, hcol]
  rw [e2] at hval
  have hconst : Tendsto (fun _ : ℕ ↦ (2 : ℝ)) atTop (𝓝 0) :=
    hval.congr fun n ↦ by rw [Function.comp_apply, e1 n]
  have := tendsto_nhds_unique hconst tendsto_const_nhds
  norm_num at this

end Funktor.Open.P56
