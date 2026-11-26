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

public import Mathlib.Topology.MetricSpace.Perfect
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.SetTheory.Ordinal.Basic
public import Mathlib.Topology.Bases

/-!
# Bernstein sets

A set `B` in a topological space is a *Bernstein set* if both `B` and its complement meet every
uncountable closed set. Every Polish space has one (Bernstein 1908): there are at most `𝔠`
uncountable closed sets, each of cardinality at least `𝔠` (perfect set theorem), so a transfinite
recursion of length `𝔠` picks two new points in each of them.

## Main results

* `IsBernsteinSet`: the definition.
* `exists_isBernsteinSet`: every Polish space contains a Bernstein set.
* `exists_pairs_of_two_le_mk_diff`: transfinite selection of two points in each of `κ`-many large
  sets, so that no point chosen first equals a point chosen second.
* `WellFoundedLT.exists_forall_of_forall_exists`: choice along a well-founded order, each value
  depending on the values below it.
* `exists_pair_ne_of_two_le_mk_diff`: the single step, two new points avoiding `< κ` given pairs.
* `Cardinal.two_le_mk_diff`: removing fewer than `κ` points from a set of size `≥ κ` leaves two.
* `IsBernsteinSet.compl`: the complement of a Bernstein set is a Bernstein set.
* `IsBernsteinSet.countable_compl_of_subset`: an open set containing a Bernstein set has countable
  complement.
-/

@[expose] public section

open Cardinal Set TopologicalSpace

universe u

variable {X : Type u} [TopologicalSpace X]

/-- `B` and its complement both meet every uncountable closed set. -/
def IsBernsteinSet (B : Set X) : Prop :=
  ∀ K : Set X, IsClosed K → ¬ K.Countable → (K ∩ B).Nonempty ∧ (K \ B).Nonempty

theorem IsBernsteinSet.compl {B : Set X} (hB : IsBernsteinSet B) : IsBernsteinSet Bᶜ := by
  intro K hK hKc
  obtain ⟨h1, h2⟩ := hB K hK hKc
  exact ⟨h2, by simpa [sdiff_eq] using h1⟩

/-- A closed set disjoint from a Bernstein set is countable. -/
theorem IsBernsteinSet.countable_of_isClosed {B K : Set X} (hB : IsBernsteinSet B)
    (hK : IsClosed K) (hKB : Disjoint K B) : K.Countable := by
  by_contra hKc
  obtain ⟨x, hxK, hxB⟩ := (hB K hK hKc).1
  exact hKB.ne_of_mem hxK hxB rfl

/-- An open set containing a Bernstein set has countable complement. -/
theorem IsBernsteinSet.countable_compl_of_subset {B U : Set X} (hB : IsBernsteinSet B)
    (hU : IsOpen U) (hBU : B ⊆ U) : Uᶜ.Countable :=
  hB.countable_of_isClosed hU.isClosed_compl (disjoint_compl_left.mono_right hBU)

/-- A second countable space has at most `𝔠` closed sets. -/
theorem mk_setOf_isClosed_le_continuum [SecondCountableTopology X] :
    #{K : Set X | IsClosed K} ≤ 𝔠 := by
  obtain ⟨b, hbc, -, hb⟩ := exists_countable_basis X
  have hinj : Function.Injective
      (fun K : {K : Set X | IsClosed K} ↦ {s : b | (s : Set X) ⊆ (K : Set X)ᶜ}) := by
    intro K L hKL
    have hset : {s | s ∈ b ∧ s ⊆ (K : Set X)ᶜ} = {s | s ∈ b ∧ s ⊆ (L : Set X)ᶜ} := by
      ext s
      constructor
      · rintro ⟨hs, hsK⟩
        exact ⟨hs, (Set.ext_iff.1 hKL ⟨s, hs⟩).1 hsK⟩
      · rintro ⟨hs, hsL⟩
        exact ⟨hs, (Set.ext_iff.1 hKL ⟨s, hs⟩).2 hsL⟩
    have hc : (K : Set X)ᶜ = (L : Set X)ᶜ := by
      rw [hb.open_eq_sUnion' K.2.isOpen_compl, hb.open_eq_sUnion' L.2.isOpen_compl, hset]
    exact Subtype.ext (compl_injective hc)
  calc #{K : Set X | IsClosed K} ≤ #(Set b) := mk_le_of_injective hinj
    _ = 2 ^ #b := mk_set
    _ ≤ 2 ^ ℵ₀ := power_le_power_left two_ne_zero (mk_le_aleph0_iff.2 hbc.to_subtype)
    _ = 𝔠 := two_power_aleph0

/-- An uncountable closed set in a Polish space has at least `𝔠` points. -/
theorem continuum_le_mk_of_isClosed [PolishSpace X] {K : Set X} (hK : IsClosed K)
    (hKc : ¬ K.Countable) : 𝔠 ≤ #K := by
  obtain ⟨f, hfr, -, hfi⟩ := hK.exists_nat_bool_injection_of_not_countable hKc
  calc 𝔠 = #(ULift.{u} (ℕ → Bool)) := by simp
    _ ≤ #K := mk_le_of_injective (f := fun x ↦ (⟨f x.down, hfr ⟨x.down, rfl⟩⟩ : K))
        fun x y h ↦ ULift.ext _ _ (hfi (congrArg Subtype.val h))

/-- If `κ` is infinite, `κ ≤ #s` and `#t < κ`, then `s \ t` has at least two points. -/
theorem Cardinal.two_le_mk_diff {α : Type u} {s t : Set α} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hs : κ ≤ #s) (ht : #t < κ) : 2 ≤ #(s \ t : Set α) := by
  by_contra hlt
  rw [not_le] at hlt
  refine (hs.trans ?_).not_gt (add_lt_of_lt hκ (hlt.trans (ofNat_lt_aleph0.trans_le hκ)) ht)
  calc #s ≤ #(s \ t ∪ t : Set α) := mk_le_mk_of_subset fun x hx ↦ by
        by_cases hxt : x ∈ t
        · exact Or.inr hxt
        · exact Or.inl ⟨hx, hxt⟩
    _ ≤ #(s \ t : Set α) + #t := mk_union_le _ _

/-- **Choice along a well-founded order.** If for every `α` and every assignment `h` of values to
the elements below `α` some `b` satisfies `p α h b`, then there is `F : I → β` such that
`p α (F restricted below α) (F α)` holds for every `α`. -/
theorem WellFoundedLT.exists_forall_of_forall_exists {I β : Type*} [LT I] [WellFoundedLT I]
    (p : (α : I) → ((γ : I) → γ < α → β) → β → Prop) (h : ∀ α f, ∃ b, p α f b) :
    ∃ F : I → β, ∀ α, p α (fun γ _ ↦ F γ) (F α) := by
  choose step hstep using h
  refine ⟨wellFounded_lt.fix step, fun α ↦ ?_⟩
  rw [wellFounded_lt.fix_eq step α]
  exact hstep α _

omit [TopologicalSpace X] in
/-- If `κ` is infinite and `K` keeps two points after removing any set of cardinality `< κ`,
then for fewer than `κ` given pairs `h i` there are two distinct points `p.1, p.2 ∈ K` with
`p.1` different from every `(h i).2` and `p.2` different from every `(h i).1`. -/
theorem exists_pair_ne_of_two_le_mk_diff {ι : Type u} {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (hι : #ι < κ) {K : Set X} (hK : ∀ P : Set X, #P < κ → 2 ≤ #(K \ P : Set X))
    (h : ι → X × X) :
    ∃ p : X × X, p.1 ∈ K ∧ p.2 ∈ K ∧ p.1 ≠ p.2 ∧ ∀ i, p.1 ≠ (h i).2 ∧ p.2 ≠ (h i).1 := by
  classical
  let Prev : Set X := range fun x : ι × Bool ↦ if x.2 then (h x.1).1 else (h x.1).2
  have hPrev : #Prev < κ := by
    calc #Prev ≤ #(ι × Bool) := mk_range_le
      _ = #ι * 2 := by simp
      _ < κ := mul_lt_of_lt hκ hι (ofNat_lt_aleph0.trans_le hκ)
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy⟩ := two_le_iff.1 (hK Prev hPrev)
  exact ⟨(x, y), hx.1, hy.1, fun h' ↦ hxy (Subtype.ext h'), fun i ↦
    ⟨fun e ↦ hx.2 ⟨(i, false), by simpa using e.symm⟩,
      fun e ↦ hy.2 ⟨(i, true), by simpa using e.symm⟩⟩⟩

omit [TopologicalSpace X] in
/-- **Transfinite selection of pairs.** Let `I` be well ordered with all initial segments of
cardinality `< κ` (`κ` infinite), and let every `K α` keep two points after removing any set of
cardinality `< κ`. Then there are `f α, g α ∈ K α` with `f α ≠ g β` for all `α, β`. -/
theorem exists_pairs_of_two_le_mk_diff {I : Type u} [LinearOrder I] [WellFoundedLT I]
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hI : ∀ α : I, #(Iio α) < κ) (K : I → Set X)
    (hK : ∀ α (P : Set X), #P < κ → 2 ≤ #(K α \ P : Set X)) :
    ∃ f g : I → X, (∀ α, f α ∈ K α ∧ g α ∈ K α) ∧ ∀ α β, f α ≠ g β := by
  obtain ⟨F, hs⟩ := WellFoundedLT.exists_forall_of_forall_exists
    (fun α (h : (β : I) → β < α → X × X) p ↦ p.1 ∈ K α ∧ p.2 ∈ K α ∧ p.1 ≠ p.2 ∧
      ∀ β (hβ : β < α), p.1 ≠ (h β hβ).2 ∧ p.2 ≠ (h β hβ).1) fun α h ↦ by
    simpa using exists_pair_ne_of_two_le_mk_diff hκ (hI α) (hK α) fun β : Iio α ↦ h β β.2
  refine ⟨fun α ↦ (F α).1, fun α ↦ (F α).2, fun α ↦ ⟨(hs α).1, (hs α).2.1⟩, fun α β ↦ ?_⟩
  rcases lt_trichotomy α β with h | rfl | h
  · exact fun e ↦ ((hs β).2.2.2 α h).2 e.symm
  · exact (hs α).2.2.1
  · exact ((hs α).2.2.2 β h).1

/-- **Bernstein's theorem**: every Polish space contains a Bernstein set. -/
theorem exists_isBernsteinSet [PolishSpace X] : ∃ B : Set X, IsBernsteinSet B := by
  classical
  let 𝒦 := {K : Set X | IsClosed K ∧ ¬ K.Countable}
  rcases 𝒦.eq_empty_or_nonempty with h𝒦 | ⟨K₀, hK₀⟩
  · refine ⟨∅, fun K hK hKc ↦ absurd (show K ∈ 𝒦 from ⟨hK, hKc⟩) ?_⟩
    rw [h𝒦]
    exact notMem_empty K
  let I := (Cardinal.continuum.{u}).ord.ToType
  have hI : #I = 𝔠 := mk_ord_toType _
  obtain ⟨e, he⟩ : ∃ e : I → 𝒦, Function.Surjective e := by
    obtain ⟨f⟩ : #𝒦 ≤ #I := hI ▸ (mk_le_mk_of_subset fun K hK ↦ (hK.1 : IsClosed K)).trans
      mk_setOf_isClosed_le_continuum
    have : Nonempty 𝒦 := ⟨⟨K₀, hK₀⟩⟩
    exact ⟨Function.invFun f, Function.invFun_surjective f.injective⟩
  obtain ⟨f, g, hfg, hne⟩ := exists_pairs_of_two_le_mk_diff aleph0_le_continuum
    (fun α ↦ by simpa [hI] using mk_Iio_lt α (by rw [hI, Ordinal.type_toType]))
    (fun α ↦ (e α : Set X)) fun α _ hP ↦ Cardinal.two_le_mk_diff aleph0_le_continuum
      (continuum_le_mk_of_isClosed (e α).2.1 (e α).2.2) hP
  refine ⟨range f, fun K hK hKc ↦ ?_⟩
  obtain ⟨α, hα⟩ := he ⟨K, hK, hKc⟩
  have hKα : (e α : Set X) = K := by rw [hα]
  exact ⟨⟨f α, hKα ▸ (hfg α).1, α, rfl⟩, ⟨g α, hKα ▸ (hfg α).2, fun ⟨β, hβ⟩ ↦ hne β α hβ⟩⟩
