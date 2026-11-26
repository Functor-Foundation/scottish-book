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

public import FormalConjecturesForMathlib.Topology.MetricSpace.L2Splitting.Refinement
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Sequences

/-!
# Compactness of the space of `ℓ²`-splittings of a compact metric space

Every sequence of `ℓ²`-splittings of a compact metric space at a base point has a subsequence
whose projections converge uniformly, and the limit projections again form an `ℓ²`-splitting
(A. Lytchak, *A question of Ulam and a theorem of de Rham*, arXiv:2610.00200, 2026, proof of
Lemma 6.3). The paper states the closedness of the set of splittings without spelling out why the
limit is onto the product of the limit fibres; here this follows from the compactness of `X`.

## Main statements

* `Metric.L2Splitting.exists_tendstoUniformly_subseq`: sequential compactness of the splittings,
  from `Metric.L2Splitting.exists_tendstoUniformly_subseq_of_lipschitzWith` (Arzelà-Ascoli for
  `1`-Lipschitz self-maps) and `Metric.L2Splitting.exists_fst_eq_snd_eq_of_tendstoUniformly`
  (uniform limits of splittings are splittings). The latter passes the axioms of a splitting to
  the limit with `TendstoUniformly.tendsto_apply_of_strictMono`, `TendstoUniformly.apply_apply_eq`
  and `TendstoUniformly.exists_apply_eq_apply_eq`.
* `Metric.L2Splitting.exists_isGLB_of_antitone`, `Metric.L2Splitting.exists_isLUB_of_monotone`:
  monotone sequences of splittings have infima and suprema, which are uniform limits of
  subsequences.
-/

@[expose] public section

open Filter Topology BoundedContinuousFunction

section TendstoUniformly

variable {α β γ : Type*} [TopologicalSpace β] [UniformSpace γ]

/-- If continuous maps `F n` converge uniformly to `f`, then along any subsequence `ψ` the values
`F (ψ n) (x n)` at a convergent sequence of points `x n → y` converge to `f y`. -/
theorem TendstoUniformly.tendsto_apply_of_strictMono {F : ℕ → β → γ} {f : β → γ}
    (hF : TendstoUniformly F f atTop) (hFc : ∀ n, Continuous (F n)) {ψ : ℕ → ℕ}
    (hψ : StrictMono ψ) {x : ℕ → β} {y : β} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ F (ψ n) (x n)) atTop (𝓝 (f y)) :=
  (tendstoUniformly_iff_seq_tendstoUniformly.mp hF _ hψ.tendsto_atTop).tendsto_comp
    (hF.continuous (.of_forall hFc)).continuousAt hx

/-- Identities `F n (G n x) = K n x` pass to the limit when the continuous maps `F n` converge
uniformly to `f` and `G n`, `K n` converge pointwise to `g`, `k`. -/
theorem TendstoUniformly.apply_apply_eq [T2Space γ] {F : ℕ → β → γ} {G : ℕ → α → β}
    {K : ℕ → α → γ} {f : β → γ} {g : α → β} {k : α → γ} (hF : TendstoUniformly F f atTop)
    (hFc : ∀ n, Continuous (F n)) (hG : ∀ x, Tendsto (fun n ↦ G n x) atTop (𝓝 (g x)))
    (hK : ∀ x, Tendsto (fun n ↦ K n x) atTop (𝓝 (k x))) (h : ∀ n x, F n (G n x) = K n x)
    (x : α) : f (g x) = k x :=
  tendsto_nhds_unique (hF.tendsto_apply_of_strictMono hFc strictMono_id (hG x))
    ((hK x).congr fun n ↦ (h n x).symm)

/-- On a compact space, if for every `n` some point `z` satisfies `F n z = F n x` and
`G n z = G n y`, and the continuous maps `F n`, `G n` converge uniformly to `f`, `g`, then some
point `z` satisfies `f z = f x` and `g z = g y`. -/
theorem TendstoUniformly.exists_apply_eq_apply_eq [CompactSpace β] [FirstCountableTopology β]
    [T2Space γ]
    {F G : ℕ → β → γ} {f g : β → γ} (hF : TendstoUniformly F f atTop)
    (hFc : ∀ n, Continuous (F n)) (hG : TendstoUniformly G g atTop)
    (hGc : ∀ n, Continuous (G n)) {x y : β} (h : ∀ n, ∃ z, F n z = F n x ∧ G n z = G n y) :
    ∃ z, f z = f x ∧ g z = g y := by
  choose z hzF hzG using h
  obtain ⟨w, -, ψ, hψ, hw⟩ := isCompact_univ.tendsto_subseq (x := z) fun _ ↦ Set.mem_univ _
  exact ⟨w, tendsto_nhds_unique (hF.tendsto_apply_of_strictMono hFc hψ hw)
      ((hF.tendsto_apply_of_strictMono hFc hψ tendsto_const_nhds).congr fun n ↦ (hzF _).symm),
    tendsto_nhds_unique (hG.tendsto_apply_of_strictMono hGc hψ hw)
      ((hG.tendsto_apply_of_strictMono hGc hψ tendsto_const_nhds).congr fun n ↦ (hzG _).symm)⟩

end TendstoUniformly

namespace Metric.L2Splitting

variable {X : Type*} [MetricSpace X] [CompactSpace X] {o : X}

/-- The `1`-Lipschitz bounded continuous self-maps of `X`. -/
def lipschitzSelfMaps (X : Type*) [MetricSpace X] : Set (X →ᵇ X) := {f | LipschitzWith 1 f}

omit [CompactSpace X] in
lemma isClosed_lipschitzSelfMaps : IsClosed (lipschitzSelfMaps X) := by
  change IsClosed ((fun f : X →ᵇ X ↦ ⇑f) ⁻¹' {g : X → X | LipschitzWith 1 g})
  exact (isClosed_setOfPred_lipschitzWith 1).preimage continuous_coe

lemma isCompact_lipschitzSelfMaps : IsCompact (lipschitzSelfMaps X) :=
  arzela_ascoli₁ _ isClosed_lipschitzSelfMaps
    (LipschitzWith.uniformEquicontinuous (fun f : lipschitzSelfMaps X ↦ ⇑(f : X →ᵇ X)) 1
      fun f ↦ f.2).equicontinuous

/-- A `1`-Lipschitz self-map of a compact space as a bounded continuous function. -/
noncomputable def lipschitzToBCF (f : X → X) (hf : LipschitzWith 1 f) : X →ᵇ X :=
  mkOfCompact ⟨f, hf.continuous⟩

omit [CompactSpace X] in
lemma tendsto_apply_apply {u : ℕ → X →ᵇ X} {v : X →ᵇ X} (hu : Tendsto u atTop (𝓝 v))
    {x : ℕ → X} {y : X} (hx : Tendsto x atTop (𝓝 y)) :
    Tendsto (fun n ↦ u n (x n)) atTop (𝓝 (v y)) :=
  (ContinuousEval.continuous_eval.tendsto (v, y)).comp (hu.prodMk_nhds hx)

/-- In a compact metric space, every sequence of `1`-Lipschitz self-maps has a subsequence that
converges uniformly. -/
theorem exists_tendstoUniformly_subseq_of_lipschitzWith {u : ℕ → X → X}
    (hu : ∀ n, LipschitzWith 1 (u n)) :
    ∃ (f : X → X) (φ : ℕ → ℕ), StrictMono φ ∧ TendstoUniformly (fun n ↦ u (φ n)) f atTop := by
  obtain ⟨f, -, φ, hφ, hlim⟩ :=
    isCompact_lipschitzSelfMaps.tendsto_subseq (x := fun n ↦ lipschitzToBCF _ (hu n)) hu
  exact ⟨f, φ, hφ, tendsto_iff_tendstoUniformly.mp hlim⟩

/-- **Closedness of the splittings** of a compact metric space: if the projections of a sequence
of splittings converge uniformly to `f` and `g`, then `f` and `g` are the projections of a
splitting. -/
theorem exists_fst_eq_snd_eq_of_tendstoUniformly {r : ℕ → L2Splitting X o} {f g : X → X}
    (hf : TendstoUniformly (fun n ↦ (r n).fst) f atTop)
    (hg : TendstoUniformly (fun n ↦ (r n).snd) g atTop) :
    ∃ s : L2Splitting X o, s.fst = f ∧ s.snd = g := by
  have cf n := (r n).continuous_fst
  have cg n := (r n).continuous_snd
  have c (_ : X) : Tendsto (fun _ : ℕ ↦ o) atTop (𝓝 o) := tendsto_const_nhds
  refine ⟨⟨f, g, fun x y ↦ ?_,
    hf.apply_apply_eq cf hf.tendsto_at hf.tendsto_at fun n ↦ (r n).fst_fst,
    hg.apply_apply_eq cg hg.tendsto_at hg.tendsto_at fun n ↦ (r n).snd_snd,
    hf.apply_apply_eq cf hg.tendsto_at c fun n ↦ (r n).fst_snd,
    hg.apply_apply_eq cg hf.tendsto_at c fun n ↦ (r n).snd_fst,
    fun x y ↦ hf.exists_apply_eq_apply_eq cf hg cg fun n ↦ (r n).exists_fst_snd x y⟩, rfl, rfl⟩
  exact tendsto_nhds_unique (tendsto_const_nhds.congr fun n ↦ (r n).dist_sq x y)
    ((((hf.tendsto_at x).dist (hf.tendsto_at y)).pow 2).add
      (((hg.tendsto_at x).dist (hg.tendsto_at y)).pow 2))

/-- **Sequential compactness of the splittings** of a compact metric space: every sequence of
splittings has a subsequence whose projections converge uniformly to the projections of a
splitting (Lytchak, proof of Lemma 6.3). -/
theorem exists_tendstoUniformly_subseq (r : ℕ → L2Splitting X o) :
    ∃ (s : L2Splitting X o) (φ : ℕ → ℕ), StrictMono φ ∧
      TendstoUniformly (fun n ↦ (r (φ n)).fst) s.fst atTop ∧
      TendstoUniformly (fun n ↦ (r (φ n)).snd) s.snd atTop := by
  obtain ⟨f, φ, hφ, hf⟩ :=
    exists_tendstoUniformly_subseq_of_lipschitzWith fun n ↦ (r n).lipschitzWith_fst
  obtain ⟨g, ψ, hψ, hg⟩ :=
    exists_tendstoUniformly_subseq_of_lipschitzWith fun n ↦ (r (φ n)).lipschitzWith_snd
  have hf' := tendstoUniformly_iff_seq_tendstoUniformly.mp hf _ hψ.tendsto_atTop
  obtain ⟨s, rfl, rfl⟩ := exists_fst_eq_snd_eq_of_tendstoUniformly hf' hg
  exact ⟨s, φ ∘ ψ, hφ.comp hψ, hf', hg⟩

/-- A decreasing sequence of splittings of a compact space has a greatest lower bound, which is
a uniform limit of a subsequence. -/
theorem exists_isGLB_of_antitone {r : ℕ → L2Splitting X o} (hr : Antitone r) :
    ∃ s : L2Splitting X o, IsGLB (Set.range r) s ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n ↦ (r (φ n)).fst) s.fst atTop := by
  obtain ⟨s, φ, hφ, hf, -⟩ := exists_tendstoUniformly_subseq r
  refine ⟨s, ⟨?_, ?_⟩, φ, hφ, hf⟩
  · rintro _ ⟨m, rfl⟩
    rw [le_def]
    intro x
    -- `r (φ n) ≤ r m` for `n ≥ m`
    have h1 : Tendsto (fun n ↦ (r m).fst ((r (φ n)).fst x)) atTop (𝓝 ((r m).fst (s.fst x))) :=
      ((r m).continuous_fst.tendsto _).comp (hf.tendsto_at x)
    refine tendsto_nhds_unique h1 ((hf.tendsto_at x).congr' ?_)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (le_def.mp (hr (hn.trans (hφ.id_le n))) x).symm
  · intro t ht
    rw [le_def]
    intro x
    have h1 := hf.tendsto_at (t.fst x)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr fun n ↦ ?_)
    exact (le_def.mp (ht ⟨φ n, rfl⟩) x).symm

/-- An increasing sequence of splittings of a compact space has a least upper bound, which is
a uniform limit of a subsequence. -/
theorem exists_isLUB_of_monotone {r : ℕ → L2Splitting X o} (hr : Monotone r) :
    ∃ s : L2Splitting X o, IsLUB (Set.range r) s ∧ ∃ φ : ℕ → ℕ, StrictMono φ ∧
      TendstoUniformly (fun n ↦ (r (φ n)).fst) s.fst atTop := by
  obtain ⟨s, φ, hφ, hf, -⟩ := exists_tendstoUniformly_subseq r
  refine ⟨s, ⟨?_, ?_⟩, φ, hφ, hf⟩
  · rintro _ ⟨m, rfl⟩
    rw [le_def]
    intro x
    have h1 := hf.tendsto_at ((r m).fst x)
    refine tendsto_nhds_unique h1 (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (le_def.mp (hr (hn.trans (hφ.id_le n))) x).symm
  · intro t ht
    rw [le_def]
    intro x
    have h1 : Tendsto (fun n ↦ t.fst ((r (φ n)).fst x)) atTop (𝓝 (t.fst (s.fst x))) :=
      (t.continuous_fst.tendsto _).comp (hf.tendsto_at x)
    refine tendsto_nhds_unique h1 ((hf.tendsto_at x).congr fun n ↦ ?_)
    exact (le_def.mp (ht ⟨φ n, rfl⟩) x).symm

end Metric.L2Splitting
