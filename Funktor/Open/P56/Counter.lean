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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: towards a counterexample in infinite dimension

* `exists_indep_subseq`: a sequence whose span is not finitely generated has a linearly
  independent subsequence.
* `cyc b Λ`: for a basis `b` of `G` and a family `Λ` of linear functionals on `G`, the "cyclic"
  quadratic form on `G × G × G`,
  `cyc b Λ (x₁, x₂, x₃) = 2 (β(x₁, x₂) + β(x₂, x₃) + β(x₃, x₁))`, where `β(u, b h) = Λ h u`.
* `isOfDegree_cyc`: it is a functional of degree two.
* `exists_code`: under the hypotheses `(U)` and `(S)` on `Λ`, for a linearly independent sequence
  `p`, targets `t` and another sequence `q` there is an index `h` with `Λ h (p k) = t k` and
  `β(b h, q k) = 0` for all `k`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

section subseq

variable {G : Type} [AddCommGroup G] [Module ℝ G]

theorem exists_indep_subseq (z : ℕ → G) (h : ¬ (Submodule.span ℝ (Set.range z)).FG) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ LinearIndependent ℝ (z ∘ φ) := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' ℝ z
  have hκ : Infinite κ := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    apply h
    rw [← hspan]
    exact Submodule.fg_span (Set.finite_range _)
  have hJ : (Set.range a).Infinite := Set.infinite_range_of_injective ha
  have := hJ.to_subtype
  have hφ : ∀ k, Nat.orderEmbeddingOfSet (Set.range a) k ∈ Set.range a := by
    intro k
    have hk : Nat.orderEmbeddingOfSet (Set.range a) k ∈
        Set.range (Nat.orderEmbeddingOfSet (Set.range a)) := Set.mem_range_self k
    rwa [Nat.orderEmbeddingOfSet_range] at hk
  choose w hw using hφ
  have hwinj : Function.Injective w := by
    intro k k' hkk
    have : Nat.orderEmbeddingOfSet (Set.range a) k = Nat.orderEmbeddingOfSet (Set.range a) k' := by
      rw [← hw k, ← hw k', hkk]
    exact (Nat.orderEmbeddingOfSet (Set.range a)).injective this
  refine ⟨Nat.orderEmbeddingOfSet (Set.range a), (Nat.orderEmbeddingOfSet (Set.range a)).strictMono,
    ?_⟩
  have e : z ∘ (Nat.orderEmbeddingOfSet (Set.range a)) = (z ∘ a) ∘ w := by
    funext k
    simp only [Function.comp_apply, hw k]
  rw [e]
  exact hli.comp w hwinj

end subseq

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {ι : Type}

/-- The bilinear form with `betaF b Λ (b h) u = Λ h u`. -/
noncomputable def betaF (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) : G →ₗ[ℝ] G →ₗ[ℝ] ℝ :=
  b.constr ℝ Λ

theorem betaF_basis (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) (h : ι) (u : G) :
    betaF b Λ (b h) u = Λ h u := by
  unfold betaF
  rw [Module.Basis.constr_basis]

/-- The cyclic quadratic form on `G × G × G`. -/
noncomputable def cyc (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) (x : G × G × G) : ℝ :=
  2 * (betaF b Λ x.2.1 x.1 + betaF b Λ x.2.2 x.2.1 + betaF b Λ x.1 x.2.2)

theorem isOfDegree_cyc (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) :
    IsOfDegree (cyc b Λ) 2 := by
  intro x h
  refine ⟨![cyc b Λ x,
    2 * (betaF b Λ x.2.1 h.1 + betaF b Λ h.2.1 x.1 + betaF b Λ x.2.2 h.2.1 +
      betaF b Λ h.2.2 x.2.1 + betaF b Λ x.1 h.2.2 + betaF b Λ h.1 x.2.2),
    cyc b Λ h], fun t ↦ ?_⟩
  simp [cyc, Fin.sum_univ_succ]
  ring

/-- The hypothesis `(U)`: universality on linearly independent sequences, avoiding countable
sets of indices. -/
def HypU (Λ : ι → G →ₗ[ℝ] ℝ) : Prop :=
  ∀ a : ℕ → G, LinearIndependent ℝ a → ∀ (t : ℕ → ℝ) (T : Set ι), T.Countable →
    ∃ h, h ∉ T ∧ ∀ n, Λ h (a n) = t n

/-- The hypothesis `(S)`: every functional of the family vanishes on all but countably many basis
vectors. -/
def HypS (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) : Prop :=
  ∀ h, {h' | Λ h (b h') ≠ 0}.Countable

theorem exists_code (b : Module.Basis ι ℝ G) (Λ : ι → G →ₗ[ℝ] ℝ) (hU : HypU Λ) (hS : HypS b Λ)
    (p q : ℕ → G) (hp : LinearIndependent ℝ p) (t : ℕ → ℝ) :
    ∃ h, (∀ k, betaF b Λ (b h) (p k) = t k) ∧ ∀ k, betaF b Λ (q k) (b h) = 0 := by
  have hT : (⋃ k : ℕ, ⋃ h'' ∈ (b.repr (q k)).support, {h' | Λ h'' (b h') ≠ 0}).Countable :=
    Set.countable_iUnion fun k ↦ (Finset.countable_toSet _).biUnion fun h'' _ ↦ hS h''
  obtain ⟨h, hhT, hh⟩ := hU p hp t _ hT
  refine ⟨h, fun k ↦ by rw [betaF_basis, hh k], fun k ↦ ?_⟩
  unfold betaF
  rw [Module.Basis.constr_apply, Finsupp.sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun h'' hh'' ↦ ?_
  rw [LinearMap.smul_apply, smul_eq_mul]
  have : Λ h'' (b h) = 0 := by
    by_contra hne
    apply hhT
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
    exact ⟨k, h'', hh'', hne⟩
  rw [this, mul_zero]

end Funktor.Open.P56
