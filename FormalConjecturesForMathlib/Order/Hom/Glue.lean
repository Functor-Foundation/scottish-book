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

public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Commute.Defs
public import Mathlib.Data.Set.Lattice.Image
public import Mathlib.Order.Interval.Set.Basic

/-!
# Gluing order automorphisms with disjoint supports

For a linear order `α`, a family of pairwise disjoint sets `U k` and order automorphisms `h k`
that are the identity outside `U k`, the function equal to `h k` on each `U k` and to the
identity elsewhere is again an order automorphism. It is the product of the commuting family
`h`, which may be infinite. No convexity of the sets `U k` is needed: an order automorphism `f`
fixing `y` maps every `x < y` below `y`.

Since an order isomorphism between spaces with the order topology is a homeomorphism, this gives
infinite products of homeomorphisms of the real line or of an interval without any estimate on the
supports.

## Main definitions

* `OrderIso.SupportedOn f s`: `f` is the identity outside `s`;
* `OrderIso.glue`: the automorphism glued from a family with pairwise disjoint supports;
* `OrderIso.restrictIcc`: an automorphism fixing `a` and `b`, cut off to the identity outside
  `[a, b]`.

## Main statements

* `OrderIso.SupportedOn.commute`: automorphisms supported on disjoint sets commute;
* `OrderIso.SupportedOn.lt_apply_of_notMem`, `OrderIso.SupportedOn.apply_lt_of_notMem`,
  `OrderIso.SupportedOn.apply_lt_apply_of_disjoint`: comparisons with points outside the support
  and between disjoint supports, giving `OrderIso.strictMono_glueFun`;
* `OrderIso.eq_glue`, `OrderIso.glue_mul`, `OrderIso.conj_glue`: the glued automorphism is
  determined by its values, is multiplicative in the family and is equivariant under conjugation.
-/

@[expose] public section

open Function

namespace OrderIso

variable {α : Type*} [LinearOrder α]

/-- The order automorphism `f` is the identity outside `s`. -/
def SupportedOn (f : α ≃o α) (s : Set α) : Prop :=
  ∀ x, x ∉ s → f x = x

namespace SupportedOn

variable {f g : α ≃o α} {s t : Set α}

theorem apply_mem (hf : f.SupportedOn s) {x : α} (hx : x ∈ s) : f x ∈ s := by
  by_contra h
  have := hf _ h
  rw [f.injective this] at h
  exact h hx

theorem symm_apply_mem (hf : f.SupportedOn s) {x : α} (hx : x ∈ s) : f.symm x ∈ s := by
  by_contra h
  have := hf _ h
  rw [f.apply_symm_apply] at this
  exact h (this ▸ hx)

theorem mono (hf : f.SupportedOn s) (hst : s ⊆ t) : f.SupportedOn t :=
  fun x hx ↦ hf x (fun h ↦ hx (hst h))

theorem one (s : Set α) : (1 : α ≃o α).SupportedOn s := fun _ _ ↦ rfl

theorem inv (hf : f.SupportedOn s) : f⁻¹.SupportedOn s := fun x hx ↦ by
  conv_lhs => rw [← hf x hx]
  exact f.symm_apply_apply x

theorem mul (hf : f.SupportedOn s) (hg : g.SupportedOn s) : (f * g).SupportedOn s :=
  fun x hx ↦ by
    change f (g x) = x
    rw [hg x hx, hf x hx]

theorem conj (hf : f.SupportedOn s) (g : α ≃o α) : (g * f * g⁻¹).SupportedOn (g '' s) :=
  fun x hx ↦ by
    change g (f (g.symm x)) = x
    have : g.symm x ∉ s := fun h ↦ hx ⟨_, h, g.apply_symm_apply x⟩
    rw [hf _ this, g.apply_symm_apply]

/-- Order automorphisms supported on disjoint sets commute. -/
theorem commute (hf : f.SupportedOn s) (hg : g.SupportedOn t) (hst : Disjoint s t) :
    Commute f g := by
  ext x
  change f (g x) = g (f x)
  by_cases hxs : x ∈ s
  · have hxt : x ∉ t := Set.disjoint_left.1 hst hxs
    have : f x ∉ t := Set.disjoint_left.1 hst (hf.apply_mem hxs)
    rw [hg x hxt, hg _ this]
  · rw [hf x hxs]
    by_cases hxt : x ∈ t
    · rw [hf _ (Set.disjoint_right.1 hst (hg.apply_mem hxt))]
    · rw [hg x hxt, hf x hxs]

/-- If `f` is supported on `s` and `x ∉ s`, then `f` maps every `y > x` above `x`. -/
theorem lt_apply_of_notMem (hf : f.SupportedOn s) {x y : α} (hx : x ∉ s) (hxy : x < y) :
    x < f y := by
  rw [← hf x hx]
  exact f.strictMono hxy

/-- If `f` is supported on `s` and `y ∉ s`, then `f` maps every `x < y` below `y`. -/
theorem apply_lt_of_notMem (hf : f.SupportedOn s) {x y : α} (hy : y ∉ s) (hxy : x < y) :
    f x < y := by
  rw [← hf y hy]
  exact f.strictMono hxy

/-- Automorphisms supported on disjoint sets preserve the order between points of their
supports: for `x ∈ s`, `y ∈ t` and `x < y` we have `f x < g y`. -/
theorem apply_lt_apply_of_disjoint (hf : f.SupportedOn s) (hg : g.SupportedOn t)
    (hst : Disjoint s t) {x y : α} (hx : x ∈ s) (hy : y ∈ t) (hxy : x < y) : f x < g y :=
  hf.apply_lt_of_notMem (Set.disjoint_right.1 hst (hg.apply_mem hy))
    (hg.lt_apply_of_notMem (Set.disjoint_left.1 hst hx) hxy)

end SupportedOn

section Glue

variable {ι : Type*} (U : ι → Set α) (h : ι → α ≃o α)

open Classical in
/-- The function underlying `OrderIso.glue`. -/
noncomputable def glueFun (x : α) : α :=
  if hx : ∃ k, x ∈ U k then h hx.choose x else x

variable {U h}

theorem glueFun_of_mem (hU : Pairwise (Disjoint on U)) {k : ι} {x : α} (hx : x ∈ U k) :
    glueFun U h x = h k x := by
  have hex : ∃ k, x ∈ U k := ⟨k, hx⟩
  rw [glueFun, dif_pos hex]
  have : hex.choose = k := by
    by_contra hne
    exact Set.disjoint_left.1 (hU hne) hex.choose_spec hx
  rw [this]

theorem glueFun_of_forall_notMem {x : α} (hx : ∀ k, x ∉ U k) : glueFun U h x = x := by
  rw [glueFun, dif_neg (fun ⟨k, hk⟩ ↦ hx k hk)]

theorem strictMono_glueFun (hU : Pairwise (Disjoint on U)) (hh : ∀ k, (h k).SupportedOn (U k)) :
    StrictMono (glueFun U h) := by
  intro x y hxy
  by_cases hx : ∃ k, x ∈ U k
  · obtain ⟨i, hi⟩ := hx
    rw [glueFun_of_mem hU hi]
    by_cases hy : ∃ k, y ∈ U k
    · obtain ⟨j, hj⟩ := hy
      rw [glueFun_of_mem hU hj]
      by_cases hij : i = j
      · subst hij
        exact (h i).strictMono hxy
      · exact (hh i).apply_lt_apply_of_disjoint (hh j) (hU hij) hi hj hxy
    · push Not at hy
      rw [glueFun_of_forall_notMem hy]
      exact (hh i).apply_lt_of_notMem (hy i) hxy
  · push Not at hx
    rw [glueFun_of_forall_notMem hx]
    by_cases hy : ∃ k, y ∈ U k
    · obtain ⟨j, hj⟩ := hy
      rw [glueFun_of_mem hU hj]
      exact (hh j).lt_apply_of_notMem (hx j) hxy
    · push Not at hy
      rwa [glueFun_of_forall_notMem hy]

theorem glueFun_inv_glueFun (hU : Pairwise (Disjoint on U)) (hh : ∀ k, (h k).SupportedOn (U k))
    (x : α) : glueFun U (fun k ↦ (h k)⁻¹) (glueFun U h x) = x := by
  by_cases hx : ∃ k, x ∈ U k
  · obtain ⟨k, hk⟩ := hx
    rw [glueFun_of_mem hU hk, glueFun_of_mem hU ((hh k).apply_mem hk)]
    exact (h k).symm_apply_apply x
  · push Not at hx
    rw [glueFun_of_forall_notMem hx, glueFun_of_forall_notMem hx]

variable (U h) in
/-- The order automorphism that agrees with `h k` on `U k` for every `k` and is the identity
outside `⋃ k, U k`, for pairwise disjoint sets `U k` and automorphisms `h k` supported on `U k`.
This is the product of the commuting family `h`, which may be infinite. -/
noncomputable def glue (hU : Pairwise (Disjoint on U)) (hh : ∀ k, (h k).SupportedOn (U k)) :
    α ≃o α where
  toFun := glueFun U h
  invFun := glueFun U (fun k ↦ (h k)⁻¹)
  left_inv := glueFun_inv_glueFun hU hh
  right_inv x := by
    have := glueFun_inv_glueFun (h := fun k ↦ (h k)⁻¹) hU (fun k ↦ (hh k).inv) x
    simpa using this
  map_rel_iff' := (strictMono_glueFun hU hh).le_iff_le

variable (hU : Pairwise (Disjoint on U)) (hh : ∀ k, (h k).SupportedOn (U k))

theorem glue_apply_of_mem {k : ι} {x : α} (hx : x ∈ U k) : glue U h hU hh x = h k x :=
  glueFun_of_mem hU hx

theorem glue_apply_of_forall_notMem {x : α} (hx : ∀ k, x ∉ U k) : glue U h hU hh x = x :=
  glueFun_of_forall_notMem hx

theorem supportedOn_glue : (glue U h hU hh).SupportedOn (⋃ k, U k) := fun _ hx ↦
  glue_apply_of_forall_notMem hU hh (fun k hk ↦ hx (Set.mem_iUnion.2 ⟨k, hk⟩))

/-- An automorphism that agrees with `h k` on each `U k` and is the identity elsewhere is the
glued automorphism. -/
theorem eq_glue {f : α ≃o α} (hf : ∀ k, ∀ x ∈ U k, f x = h k x)
    (hf' : ∀ x, (∀ k, x ∉ U k) → f x = x) : f = glue U h hU hh := by
  ext x
  by_cases hx : ∃ k, x ∈ U k
  · obtain ⟨k, hk⟩ := hx
    rw [hf k x hk, glue_apply_of_mem hU hh hk]
  · push Not at hx
    rw [hf' x hx, glue_apply_of_forall_notMem hU hh hx]

theorem glue_mul {h' : ι → α ≃o α} (hh' : ∀ k, (h' k).SupportedOn (U k)) :
    glue U h hU hh * glue U h' hU hh' =
      glue U (fun k ↦ h k * h' k) hU (fun k ↦ (hh k).mul (hh' k)) := by
  refine eq_glue _ _ (fun k x hx ↦ ?_) (fun x hx ↦ ?_)
  · change glue U h hU hh (glue U h' hU hh' x) = h k (h' k x)
    rw [glue_apply_of_mem hU hh' hx, glue_apply_of_mem hU hh ((hh' k).apply_mem hx)]
  · change glue U h hU hh (glue U h' hU hh' x) = x
    rw [glue_apply_of_forall_notMem hU hh' hx, glue_apply_of_forall_notMem hU hh hx]

omit hh in
include hU in
theorem pairwise_disjoint_image (g : α ≃o α) : Pairwise (Disjoint on fun k ↦ g '' U k) :=
  fun _ _ hij ↦ (Set.disjoint_image_iff g.injective).2 (hU hij)

theorem conj_glue (g : α ≃o α) :
    g * glue U h hU hh * g⁻¹ =
      glue (fun k ↦ g '' U k) (fun k ↦ g * h k * g⁻¹) (pairwise_disjoint_image hU g)
        (fun k ↦ (hh k).conj g) := by
  refine eq_glue _ _ (fun k x hx ↦ ?_) (fun x hx ↦ ?_)
  · obtain ⟨y, hy, rfl⟩ := hx
    change g (glue U h hU hh (g.symm (g y))) = g (h k (g.symm (g y)))
    rw [g.symm_apply_apply, glue_apply_of_mem hU hh hy]
  · change g (glue U h hU hh (g.symm x)) = x
    have : ∀ k, g.symm x ∉ U k := fun k hk ↦ hx k ⟨_, hk, g.apply_symm_apply x⟩
    rw [glue_apply_of_forall_notMem hU hh this, g.apply_symm_apply]

end Glue

section Restrict

variable (r : α ≃o α) {a b : α}

/-- The function underlying `OrderIso.restrictIcc`. -/
def restrictIccFun (a b : α) (x : α) : α := if x ∈ Set.Icc a b then r x else x

theorem strictMono_restrictIccFun (ha : r a = a) (hb : r b = b) :
    StrictMono (r.restrictIccFun a b) := by
  intro x y hxy
  simp only [restrictIccFun]
  split_ifs with hx hy hy
  · exact r.strictMono hxy
  · have hby : b < y := by
      by_contra hle
      exact hy ⟨hx.1.trans hxy.le, not_lt.1 hle⟩
    calc r x ≤ r b := r.monotone hx.2
      _ = b := hb
      _ < y := hby
  · have hxa : x < a := by
      by_contra hle
      exact hx ⟨not_lt.1 hle, hxy.le.trans hy.2⟩
    calc x < a := hxa
      _ = r a := ha.symm
      _ ≤ r y := r.monotone hy.1
  · exact hxy

theorem restrictIccFun_symm (ha : r a = a) (hb : r b = b) (x : α) :
    r.symm.restrictIccFun a b (r.restrictIccFun a b x) = x := by
  have ha' : r.symm a = a := r.symm_apply_eq.2 ha.symm
  have hb' : r.symm b = b := r.symm_apply_eq.2 hb.symm
  by_cases hx : x ∈ Set.Icc a b
  · have : r x ∈ Set.Icc a b :=
      ⟨ha ▸ r.monotone hx.1, hb ▸ r.monotone hx.2⟩
    simp [restrictIccFun, hx, this]
  · simp [restrictIccFun, hx]

/-- The automorphism equal to `r` on `[a, b]` and to the identity elsewhere, for `r` fixing `a`
and `b`. -/
def restrictIcc (ha : r a = a) (hb : r b = b) : α ≃o α where
  toFun := r.restrictIccFun a b
  invFun := r.symm.restrictIccFun a b
  left_inv := r.restrictIccFun_symm ha hb
  right_inv x := by
    have ha' : r.symm a = a := r.symm_apply_eq.2 ha.symm
    have hb' : r.symm b = b := r.symm_apply_eq.2 hb.symm
    simpa using r.symm.restrictIccFun_symm ha' hb' x
  map_rel_iff' := (r.strictMono_restrictIccFun ha hb).le_iff_le

variable {r}

theorem restrictIcc_apply_of_mem (ha : r a = a) (hb : r b = b) {x : α} (hx : x ∈ Set.Icc a b) :
    r.restrictIcc ha hb x = r x := if_pos hx

theorem restrictIcc_apply_of_notMem (ha : r a = a) (hb : r b = b) {x : α}
    (hx : x ∉ Set.Icc a b) : r.restrictIcc ha hb x = x := if_neg hx

theorem supportedOn_restrictIcc (ha : r a = a) (hb : r b = b) :
    (r.restrictIcc ha hb).SupportedOn (Set.Icc a b) :=
  fun _ hx ↦ restrictIcc_apply_of_notMem ha hb hx

end Restrict

end OrderIso
