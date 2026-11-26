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

public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Separation.CountableSeparatingOn
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi

/-!
# Countably complete ultrafilters: eventual values

Let `U` be an ultrafilter with the countable intersection property (a *countably complete*
ultrafilter). If the points of `β` are separated by countably many sets (for instance `β` is a
second countable `T₀` space, such as `ℝ`), every function `f : α → β` is constant on a set of `U`:
for each separating set `s`, either `f ∈ s` or `f ∉ s` holds `U`-eventually, and the countably many
choices pin down one point. This value is the *eventual value* `U.eventualValue f`.

The eventual value is the limit of `f` along `U` in the strongest sense, and on functions with
values in a module it is linear (`Ultrafilter.eventualValueₗ`). Since only countably many functions
are involved, it commutes with pointwise limits of sequences (`Ultrafilter.tendsto_eventualValue`).
This functional shows that the hypothesis in Problem 10 of the Scottish Book (Banach, Mazur) is
needed: if `U` has no singletons,
`eventualValueₗ` is sequentially continuous for pointwise convergence but is not a finite
combination of evaluations (`Ultrafilter.not_exists_eventualValueₗ_eq_sum`).

## Main definitions

* `Ultrafilter.eventualValue U f`: the value that `f` takes on a set of `U`.
* `Ultrafilter.eventualValueₗ R U`: the same as an `R`-linear map `(α → E) →ₗ[R] E`.

## Main results

* `Ultrafilter.exists_eventuallyEq_const_of_hasCountableSeparatingOn`,
  `Ultrafilter.exists_eventuallyEq_const`: every function is `U`-eventually constant.
* `Ultrafilter.exists_singleton_mem_of_injective`: if `α` injects into such a `β` (for instance
  `#α ≤ 𝔠` and `β = ℝ`), every countably complete ultrafilter on `α` is principal.
* `Ultrafilter.tendsto_eventualValue`: pointwise convergence along a countable index type passes
  to eventual values.
-/

@[expose] public section

open Set Filter Topology Function

namespace Ultrafilter

variable {α β : Type*} (U : Ultrafilter α) [CountableInterFilter (U : Filter α)]

/-- Along a countably complete ultrafilter, a function to a type whose points are separated by
countably many sets of some family is eventually constant. -/
theorem exists_eventuallyEq_const_of_hasCountableSeparatingOn (p : Set β → Prop)
    [HasCountableSeparatingOn β p univ] (f : α → β) :
    ∃ b, f =ᶠ[(U : Filter α)] const α b := by
  obtain ⟨a, -⟩ := U.nonempty_of_mem univ_mem
  have : Nonempty β := ⟨f a⟩
  refine exists_eventuallyEq_const_of_forall_separating p fun s _ ↦ ?_
  by_cases h : ∀ᶠ x in (U : Filter α), f x ∈ s
  · exact .inl h
  · exact .inr (Ultrafilter.eventually_not.2 h)

variable [TopologicalSpace β] [T0Space β] [SecondCountableTopology β]

/-- Along a countably complete ultrafilter, a function to a second countable `T₀` space is
eventually constant. -/
theorem exists_eventuallyEq_const (f : α → β) : ∃ b, f =ᶠ[(U : Filter α)] const α b :=
  U.exists_eventuallyEq_const_of_hasCountableSeparatingOn IsOpen f

/-- Along a countably complete ultrafilter, a function to a second countable `T₀` space is
constant on a set of the ultrafilter. -/
theorem exists_preimage_singleton_mem (f : α → β) : ∃ b, f ⁻¹' {b} ∈ U :=
  U.exists_eventuallyEq_const f

/-- If `α` injects into a second countable `T₀` space (for instance `#α ≤ 𝔠`), every countably
complete ultrafilter on `α` contains a singleton. -/
theorem exists_singleton_mem_of_injective {f : α → β} (hf : Injective f) : ∃ a, {a} ∈ U := by
  obtain ⟨b, hb⟩ := U.exists_preimage_singleton_mem f
  obtain ⟨a, ha⟩ := U.nonempty_of_mem hb
  refine ⟨a, mem_of_superset hb fun x hx ↦ ?_⟩
  simp only [mem_preimage, mem_singleton_iff] at hx ha ⊢
  exact hf (hx.trans ha.symm)

/-- The eventual value of `f` along a countably complete ultrafilter: the value that `f` takes on
a set of `U`. -/
noncomputable def eventualValue (f : α → β) : β := (U.exists_eventuallyEq_const f).choose

theorem eventually_eq_eventualValue (f : α → β) :
    ∀ᶠ x in (U : Filter α), f x = U.eventualValue f :=
  (U.exists_eventuallyEq_const f).choose_spec

theorem eventualValue_eq_of_eventually {f : α → β} {b : β}
    (h : ∀ᶠ x in (U : Filter α), f x = b) : U.eventualValue f = b := by
  obtain ⟨x, hx, hb⟩ := ((U.eventually_eq_eventualValue f).and h).exists
  exact hx.symm.trans hb

theorem eventualValue_eq_iff {f : α → β} {b : β} :
    U.eventualValue f = b ↔ ∀ᶠ x in (U : Filter α), f x = b :=
  ⟨fun h ↦ h ▸ U.eventually_eq_eventualValue f, U.eventualValue_eq_of_eventually⟩

@[simp]
theorem eventualValue_const (b : β) : U.eventualValue (fun _ : α ↦ b) = b :=
  U.eventualValue_eq_of_eventually (Eventually.of_forall fun _ ↦ rfl)

theorem eventualValue_congr {f g : α → β} (h : f =ᶠ[(U : Filter α)] g) :
    U.eventualValue f = U.eventualValue g :=
  U.eventualValue_eq_of_eventually <| by
    filter_upwards [h, U.eventually_eq_eventualValue g] with t ht hg
    rw [ht, hg]

/-- Eventual values commute with pointwise limits along a countable index type. -/
theorem tendsto_eventualValue {ι : Type*} [Countable ι] {L : Filter ι} {x : ι → α → β}
    {y : α → β} (h : ∀ t, Tendsto (fun i ↦ x i t) L (𝓝 (y t))) :
    Tendsto (fun i ↦ U.eventualValue (x i)) L (𝓝 (U.eventualValue y)) := by
  obtain ⟨t, ht, hy⟩ := ((eventually_countable_forall.2 fun i ↦
    U.eventually_eq_eventualValue (x i)).and (U.eventually_eq_eventualValue y)).exists
  simpa only [← ht, ← hy] using h t

/-- The eventual value of a function constant off a finite set, for an ultrafilter without
singletons. -/
theorem eventualValue_eq_of_forall_notMem {f : α → β} {b : β} (s : Finset α)
    (hU : ∀ a, ({a} : Set α) ∉ U) (hf : ∀ a ∉ s, f a = b) : U.eventualValue f = b := by
  have hs : (↑s : Set α) ∉ U := by
    intro hs
    rw [← Set.biUnion_of_singleton (↑s : Set α)] at hs
    obtain ⟨a, -, ha⟩ := (Ultrafilter.finite_biUnion_mem_iff s.finite_toSet).1 hs
    exact hU a ha
  exact U.eventualValue_eq_of_eventually
    (mem_of_superset (Ultrafilter.compl_mem_iff_notMem.2 hs) fun a ha ↦ hf a ha)

section Linear

variable (R : Type*) {E : Type*} [Semiring R] [AddCommMonoid E] [Module R E] [TopologicalSpace E]
  [T0Space E] [SecondCountableTopology E]

/-- The eventual value along a countably complete ultrafilter as a linear map. -/
noncomputable def eventualValueₗ : (α → E) →ₗ[R] E where
  toFun := U.eventualValue
  map_add' x y := U.eventualValue_eq_of_eventually <| by
    filter_upwards [U.eventually_eq_eventualValue x, U.eventually_eq_eventualValue y] with t hx hy
    simp [hx, hy]
  map_smul' a x := U.eventualValue_eq_of_eventually <| by
    filter_upwards [U.eventually_eq_eventualValue x] with t hx
    simp [hx]

@[simp]
theorem eventualValueₗ_apply (x : α → E) : U.eventualValueₗ R x = U.eventualValue x := rfl

end Linear

/-- For an ultrafilter without singletons, the eventual value is not a finite linear combination of
evaluations. -/
theorem not_exists_eventualValueₗ_eq_sum {R : Type*} [Semiring R] [Nontrivial R]
    [TopologicalSpace R] [T0Space R] [SecondCountableTopology R] (hU : ∀ a, ({a} : Set α) ∉ U) :
    ¬ ∃ (s : Finset α) (c : α → R), ∀ x, U.eventualValueₗ R x = ∑ a ∈ s, c a * x a := by
  classical
  rintro ⟨s, c, h⟩
  let x : α → R := fun a ↦ if a ∈ s then 0 else 1
  have h1 : U.eventualValueₗ R x = 1 :=
    U.eventualValue_eq_of_forall_notMem s hU fun a ha ↦ by simp [x, ha]
  have h0 : ∑ a ∈ s, c a * x a = 0 := Finset.sum_eq_zero fun a ha ↦ by simp [x, ha]
  exact one_ne_zero ((h1.symm.trans (h x)).trans h0)

end Ultrafilter
