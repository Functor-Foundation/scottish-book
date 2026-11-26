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
import Funktor.Open.P58.First

/-!
# The injection between consecutive configurations

Let `v` be a term, `y` a prime with `y ⋠ v` whose proper part lies under `v`, and `v' ≡ v ⊔ y`.
Put `c = C(v)`, `z = ω·c`, `P = C(z)` and `c' = C(v')`, `z' = ω·c'`, `P' = C(z')`. Suppose that
there is a term `x` under `v` with `v ⋠ x`, `C(x) ⋠ v` and such that the proper part of `y` does
not lie under `x` (`Tm.SHyp`).

`Tm.fhat` maps the primes between `z'` and `P'` to primes under `P` which are not under `z`
(`Tm.SHyp.fhat_mem`), and it reflects equivalence (`Tm.SHyp.fhat_reflect`). Hence
(`Tm.SHyp.lemmaS`) a list of pairwise inequivalent primes between `z'` and `P'` gives a list of
the same length of pairwise inequivalent primes under `P` and not under `z`.

The map: an `ω`-type goes to `C(v ⊔ ω·v ⊔ ω·C(x))`; a cone `C(t)` with `t ≼ c'` goes to
`C(c ⊔ ω·C(x))`; any other cone `C(t)` goes to `C(v ⊔ ω·v ⊔ Φ(t))`, where `Φ(t)` is the sum of
`img a` over the primes `ω·C(a)` of `t` with `C(a) ⋠ v'`, and `img a` is `C(a)` if `y ⋠ a` and
`ω·C(a ∖ y)` otherwise (`a ∖ y`: the primes of `a` not above `y`, and the proper part of `y`).
-/

namespace Funktor.Open.P58

namespace Tm

/-- A prime under a sum of a list lies under a member of the list. -/
theorem exists_of_fe_prime_sumL {q : Tm} (hq : primeAtom q = true) : ∀ l : List Tm,
    fe q (sumL l) = true → ∃ w ∈ l, fe q w = true
  | [], h => by
    rw [show sumL [] = zero from rfl, fe_prime_zero hq] at h
    exact absurd h (by simp)
  | t :: l, h => by
    change fe q (sum t (sumL l)) = true at h
    rw [fe_prime_sum hq, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨t, List.mem_cons_self, h⟩
    · obtain ⟨w, hw, h'⟩ := exists_of_fe_prime_sumL hq l h
      exact ⟨w, List.mem_cons_of_mem _ hw, h'⟩

theorem fe_of_cone_cone {a b : Tm} (h1 : fe (cone a) (cone b) = true)
    (h2 : fe (cone a) b = false) : fe a b = true := by
  rw [fe_cone_cone, h2, Bool.false_or] at h1
  exact h1

/-- Equivalent cones over nonempty terms have equivalent bases. -/
theorem eqv_of_eqv_cone {a b : Tm} (ha : a.nonempty = true) (hb : b.nonempty = true)
    (h : Eqv (cone a) (cone b)) : Eqv a b := by
  have key : ∀ {a b : Tm}, a.nonempty = true → fe (cone a) (cone b) = true →
      fe (cone b) (cone a) = true → fe a b = true := by
    intro a b ha h1 h2
    by_contra hc
    have h3 : fe (cone a) b = true := by
      rw [fe_cone_cone, Bool.or_eq_true] at h1
      exact h1.resolve_right hc
    rw [fe_cone_cone, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · have := fe_trans h3 (fe_trans (fe_self_cone b) h2)
      rw [fe_cone_self ha] at this
      exact absurd this (by simp)
    · have := fe_trans h3 h2
      rw [fe_cone_self ha] at this
      exact absurd this (by simp)
  exact ⟨key ha h.1 h.2, key hb h.2 h.1⟩

/-- The term `a` without the prime `y`: the primes of `a` not above `y`, and the proper part
of `y`. -/
def rem (y a : Tm) : Tm := sum (sumL ((pr a).filter fun q ↦ !fe y q)) (dT y)

/-- The image of the prime `ω·C(a)`. -/
def img (y a : Tm) : Tm := if fe y a then om (cone (rem y a)) else cone a

/-- The image of a prime of `t`, if the prime is `ω·C(a)` with `C(a) ⋠ v'`. -/
def phi (y v' : Tm) : Tm → Option Tm
  | om (cone a) => if fe (cone a) v' then none else some (img y a)
  | _ => none

/-- The sum of the images of the primes of `t`. -/
def Phi (y v' t : Tm) : Tm := sumL ((pr t).filterMap (phi y v'))

/-- The injection. -/
def fhat (v y v' x : Tm) : Tm → Tm
  | cone t => if fe t (cone v') then cone (sum (cone v) (om (cone x)))
      else cone (sum (sum v (om v)) (Phi y v' t))
  | _ => cone (sum (sum v (om v)) (om (cone x)))

theorem phi_eq_some {y v' p w : Tm} (h : phi y v' p = some w) :
    ∃ a, p = om (cone a) ∧ fe (cone a) v' = false ∧ w = img y a := by
  cases p with
  | om q =>
    cases q with
    | cone a =>
      simp only [phi] at h
      split at h
      · exact absurd h (by simp)
      · rename_i hc
        exact ⟨a, rfl, by simpa using hc, (Option.some.inj h).symm⟩
    | _ => simp [phi] at h
  | _ => simp [phi] at h

theorem mem_Phi_list {y v' t w : Tm} : w ∈ (pr t).filterMap (phi y v') ↔
    ∃ a, om (cone a) ∈ pr t ∧ fe (cone a) v' = false ∧ w = img y a := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨p, hp, hw⟩
    obtain ⟨a, rfl, h1, h2⟩ := phi_eq_some hw
    exact ⟨a, hp, h1, h2⟩
  · rintro ⟨a, hp, h1, rfl⟩
    exact ⟨om (cone a), hp, by simp [phi, h1]⟩

theorem primeAtom_img (y a : Tm) : primeAtom (img y a) = true := by
  unfold img
  split <;> rfl

theorem dT_le_rem (y a : Tm) : fe (dT y) (rem y a) = true := fe_sum_right _ _

theorem rem_le {y a : Tm} (hya : fe y a = true) : fe (rem y a) a = true := by
  unfold rem
  rw [fe_sum, Bool.and_eq_true]
  exact ⟨fe_sumL fun q hq ↦ fe_of_mem_pr (List.mem_filter.mp hq).1, fe_trans (fe_dT_le y) hya⟩

/-- The hypotheses of the injection lemma. -/
structure SHyp (v y v' x : Tm) : Prop where
  hn : fe (om pt) v = true
  yp : primeAtom y = true
  hyv : fe y v = false
  hdy : fe (dT y) v = true
  h1 : fe v' (sum v y) = true
  h2 : fe (sum v y) v' = true
  hx1 : fe x v = true
  hx2 : fe v x = false
  hx3 : fe (cone x) v = false
  hx4 : fe (dT y) x = false

/-- A prime between `z'` and `P'`. -/
def InTop (v' g : Tm) : Prop :=
  primeAtom g = true ∧ fe (om (cone v')) g = true ∧ fe g (cone (om (cone v'))) = true

namespace SHyp

variable {v y v' x : Tm}

theorem vne (h : SHyp v y v' x) : v.nonempty = true := nonempty_of_fe h.hn rfl

theorem hvv' (h : SHyp v y v' x) : fe v v' = true := fe_trans (fe_sum_left v y) h.h2

theorem v'ne (h : SHyp v y v' x) : v'.nonempty = true := nonempty_of_fe h.hvv' h.vne

/-- A prime under `v'` which is not above `y` lies under `v`. -/
theorem low (h : SHyp v y v' x) {q : Tm} (hq : primeAtom q = true) (hqv : fe q v' = true)
    (hyq : fe y q = false) : fe q v = true := by
  have := fe_trans hqv h.h1
  rw [fe_prime_sum hq, Bool.or_eq_true] at this
  rcases this with h' | h'
  · exact h'
  · exact fe_trans (fe_dT_of_lt hq h.yp h' hyq) h.hdy

theorem le_v (h : SHyp v y v' x) {a : Tm} (hav : fe a v' = true) (hya : fe y a = false) :
    fe a v = true := by
  refine fe_trans (eqv_sumL_pr a).1 (fe_sumL fun q hq ↦ ?_)
  refine h.low (primeAtom_of_mem_pr a q hq) (fe_trans (fe_of_mem_pr hq) hav) ?_
  by_contra hc
  rw [fe_trans (by simpa using hc : fe y q = true) (fe_of_mem_pr hq)] at hya
  exact absurd hya (by simp)

theorem rem_le_v (h : SHyp v y v' x) {a : Tm} (hav : fe a v' = true) :
    fe (rem y a) v = true := by
  unfold rem
  rw [fe_sum, h.hdy, Bool.and_true]
  refine fe_sumL fun q hq ↦ ?_
  obtain ⟨hq1, hq2⟩ := List.mem_filter.mp hq
  exact h.low (primeAtom_of_mem_pr a q hq1) (fe_trans (fe_of_mem_pr hq1) hav) (by simpa using hq2)

theorem le_rem_sum (h : SHyp v y v' x) {a : Tm} (hav : fe a v' = true) :
    fe a (sum (rem y a) y) = true := by
  refine fe_trans (eqv_sumL_pr a).1 (fe_sumL fun q hq ↦ ?_)
  by_cases hyq : fe y q = true
  · have hqp := primeAtom_of_mem_pr a q hq
    have := fe_trans (fe_trans (fe_of_mem_pr hq) hav) h.h1
    rw [fe_prime_sum hqp, Bool.or_eq_true] at this
    rcases this with h' | h'
    · have := fe_trans hyq h'
      rw [h.hyv] at this
      exact absurd this (by simp)
    · exact fe_trans h' (fe_sum_right _ _)
  · have hmem : q ∈ (pr a).filter fun q ↦ !fe y q :=
      List.mem_filter.mpr ⟨hq, by simpa using hyq⟩
    exact fe_trans (fe_mem_sumL hmem) (fe_trans (fe_sum_left _ (dT y)) (fe_sum_left _ y))

/-- `y` lies under the cone over any term containing its proper part. -/
theorem y_le_cone (h : SHyp v y v' x) {r : Tm} (hr : fe (dT y) r = true) :
    fe y (cone r) = true := by
  have hyv := h.hyv
  have hn := h.hn
  have hvne := h.vne
  rcases primeAtom_cases h.yp with rfl | rfl | ⟨y₀, rfl⟩ | ⟨y₀, rfl⟩
  · rw [fe_pt, hvne] at hyv
    exact absurd hyv (by simp)
  · rw [hn] at hyv
    exact absurd hyv (by simp)
  · have h0 : fe y₀ (dT (cone y₀)) = true := by
      change fe y₀ (sum (sum (om y₀) (sumL ((D y₀).map cone))) zero) = true
      exact fe_trans (fe_self_om y₀) (fe_trans (fe_sum_left _ _) (fe_sum_left _ _))
    rw [fe_cone_cone, fe_trans h0 hr, Bool.or_true]
  · have h0 : fe (cone y₀) (dT (om (cone y₀))) = true := by
      change fe (cone y₀) (sum (sum (cone y₀) (sumL ((D (cone y₀)).map om))) zero) = true
      exact fe_trans (fe_sum_left _ _) (fe_sum_left _ _)
    rw [fe_om, fo_cone_cone]
    exact fe_trans h0 hr

theorem cone_rem (h : SHyp v y v' x) (a : Tm) : fe (cone (rem y a)) v = false := by
  by_contra hc
  have := fe_trans (h.y_le_cone (dT_le_rem y a)) (by simpa using hc : fe (cone (rem y a)) v = true)
  rw [h.hyv] at this
  exact absurd this (by simp)

theorem cone_not_v (h : SHyp v y v' x) {a : Tm} (hcv : fe (cone a) v' = false) :
    fe (cone a) v = false := by
  by_contra hc
  rw [fe_trans (by simpa using hc : fe (cone a) v = true) h.hvv'] at hcv
  exact absurd hcv (by simp)

/-- The image of a prime lies under `z`. -/
theorem img_le (h : SHyp v y v' x) {a : Tm} (hav : fe a v' = true) :
    fe (img y a) (om (cone v)) = true := by
  unfold img
  split
  · rw [fe_om, fo_cone_om]
    exact fe_cone_of_fe (h.rem_le_v hav)
  · rename_i hya
    rw [fe_cone_om]
    exact fe_cone_of_fe (h.le_v hav (by simpa using hya))

/-- The image of a prime does not lie under `v` or under `ω·v`. -/
theorem img_not_v (h : SHyp v y v' x) {a : Tm} (hcv : fe (cone a) v' = false) :
    fe (img y a) v = false ∧ fe (img y a) (om v) = false := by
  unfold img
  split
  · have hr := h.cone_rem a
    refine ⟨?_, by rw [fe_om, fo_cone_om]; exact hr⟩
    by_contra hc
    have := fe_trans (fe_self_om (cone (rem y a)))
      (by simpa using hc : fe (om (cone (rem y a))) v = true)
    rw [hr] at this
    exact absurd this (by simp)
  · exact ⟨h.cone_not_v hcv, by rw [fe_cone_om]; exact h.cone_not_v hcv⟩

/-- The image of a prime `ω·C(a)` with `y ≼ a` is large. -/
theorem img_big (h : SHyp v y v' x) {a : Tm} (hya : fe y a = true) :
    fe (img y a) v = false ∧ fe (img y a) (om v) = false ∧
      fe (img y a) (om (cone x)) = false ∧ fe (img y a) (cone v) = false := by
  unfold img
  rw [if_pos hya]
  have hr := h.cone_rem a
  have h1 : fe (cone (rem y a)) x = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe (cone (rem y a)) x = true) h.hx1
    rw [hr] at this
    exact absurd this (by simp)
  have h2 : fe (rem y a) x = false := by
    by_contra hc
    have := fe_trans (dT_le_rem y a) (by simpa using hc : fe (rem y a) x = true)
    rw [h.hx4] at this
    exact absurd this (by simp)
  refine ⟨?_, by rw [fe_om, fo_cone_om]; exact hr, ?_, by rw [fe_om, fo_cone_cone]; exact hr⟩
  · by_contra hc
    have := fe_trans (fe_self_om (cone (rem y a)))
      (by simpa using hc : fe (om (cone (rem y a))) v = true)
    rw [hr] at this
    exact absurd this (by simp)
  · rw [fe_om, fo_cone_om, fe_cone_cone, h1, h2]
    rfl

/-- `ω·C(x)` does not lie under the image of a prime `ω·C(a)` with `y ⋠ a`. -/
theorem x_not_le_img (h : SHyp v y v' x) {a : Tm} (hav : fe a v' = true)
    (hya : fe y a = false) : fe (om (cone x)) (img y a) = false := by
  unfold img
  rw [if_neg (by simp [hya]), fe_om, fo_cone_cone]
  by_contra hc
  have := fe_trans (by simpa using hc : fe (cone x) a = true) (h.le_v hav hya)
  rw [h.hx3] at this
  exact absurd this (by simp)

/-- The images reflect the order. -/
theorem img_reflect (h : SHyp v y v' x) {a b : Tm} (hav : fe a v' = true)
    (hbv : fe b v' = true) (hi : fe (img y a) (img y b) = true) :
    fe (cone a) (cone b) = true := by
  unfold img at hi
  by_cases hya : fe y a = true <;> by_cases hyb : fe y b = true
  · rw [if_pos hya, if_pos hyb, fe_om, fo_cone_om, fe_cone_cone, Bool.or_eq_true] at hi
    rcases hi with hi | hi
    · have := fe_trans hi (h.rem_le_v hbv)
      rw [h.cone_rem a] at this
      exact absurd this (by simp)
    · refine fe_cone_of_fe (fe_trans (h.le_rem_sum hav) ?_)
      rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_trans hi (rem_le hyb), hyb⟩
  · rw [if_pos hya, if_neg hyb, fe_om, fo_cone_cone] at hi
    have := fe_trans hi (h.le_v hbv (by simpa using hyb))
    rw [h.cone_rem a] at this
    exact absurd this (by simp)
  · rw [if_neg hya, if_pos hyb, fe_cone_om] at hi
    exact fe_trans hi (fe_cone_of_fe (rem_le hyb))
  · rw [if_neg hya, if_neg hyb] at hi
    exact hi

/-- A prime under `z'` lies under `c'` or is `ω·C(a)` with `C(a) ≼ c'`, `C(a) ⋠ v'`. -/
theorem atom_cases (h : SHyp v y v' x) {p : Tm} (hp : primeAtom p = true)
    (hpz : fe p (om (cone v')) = true) : fe p (cone v') = true ∨
      ∃ a, p = om (cone a) ∧ fe (cone a) (cone v') = true ∧ fe (cone a) v' = false := by
  rcases primeAtom_cases hp with rfl | rfl | ⟨b, rfl⟩ | ⟨a, rfl⟩
  · exact Or.inl rfl
  · exact Or.inl h.v'ne
  · rw [fe_cone_om] at hpz
    exact Or.inl hpz
  · rw [fe_om, fo_cone_om] at hpz
    by_cases hc : fe (cone a) v' = true
    · left
      rw [fe_om, fo_cone_cone]
      exact hc
    · exact Or.inr ⟨a, rfl, hpz, by simpa using hc⟩

theorem bad_le {t a : Tm} (htz : fe t (om (cone v')) = true)
    (hmem : om (cone a) ∈ pr t) (hcv : fe (cone a) v' = false) : fe a v' = true := by
  have := fe_trans (fe_of_mem_pr hmem) htz
  rw [fe_om, fo_cone_om] at this
  exact fe_of_cone_cone this hcv

theorem Phi_le (h : SHyp v y v' x) {t : Tm} (htz : fe t (om (cone v')) = true) :
    fe (Phi y v' t) (om (cone v)) = true := by
  refine fe_sumL fun w hw ↦ ?_
  obtain ⟨a, hmem, hcv, rfl⟩ := mem_Phi_list.mp hw
  exact h.img_le (bad_le htz hmem hcv)

theorem exists_bad (h : SHyp v y v' x) {t : Tm} (htz : fe t (om (cone v')) = true)
    (htc : fe t (cone v') = false) : ∃ a, om (cone a) ∈ pr t ∧ fe (cone a) v' = false := by
  by_contra hcon
  have : fe t (cone v') = true := by
    refine fe_trans (eqv_sumL_pr t).1 (fe_sumL fun p hp ↦ ?_)
    rcases h.atom_cases (primeAtom_of_mem_pr t p hp) (fe_trans (fe_of_mem_pr hp) htz) with
      h' | ⟨a, rfl, -, h2⟩
    · exact h'
    · exact absurd ⟨a, hp, h2⟩ hcon
  rw [htc] at this
  exact absurd this (by simp)

/-- A cone over a term under `z` and not under `v` is a prime under `P` and not under `z`. -/
theorem cone_in_U {s : Tm} (hs : fe s (om (cone v)) = true)
    (hsv : fe s v = false) :
    fe (cone s) (cone (om (cone v))) = true ∧ fe (cone s) (om (cone v)) = false := by
  refine ⟨fe_cone_of_fe hs, ?_⟩
  rw [fe_cone_om, fe_cone_cone, hsv, Bool.or_false]
  by_contra hc
  have := fe_of_fe_cone (by simpa using hc : fe (cone s) v = true)
  rw [hsv] at this
  exact absurd this (by simp)

theorem v_le_z (v : Tm) : fe (sum v (om v)) (om (cone v)) = true := by
  rw [fe_sum, fe_trans (fe_self_cone v) (fe_self_om (cone v)), Bool.true_and, fe_om]
  exact fo_om_of_fe (fe_self_cone v)

theorem omx_le_z (h : SHyp v y v' x) : fe (om (cone x)) (om (cone v)) = true := by
  rw [fe_om]
  exact fo_om_of_fe (fe_cone_of_fe h.hx1)

theorem omx_not (h : SHyp v y v' x) :
    fe (om (cone x)) v = false ∧ fe (om (cone x)) (om v) = false := by
  refine ⟨?_, by rw [fe_om, fo_cone_om]; exact h.hx3⟩
  by_contra hc
  have := fe_trans (fe_self_om (cone x)) (by simpa using hc : fe (om (cone x)) v = true)
  rw [h.hx3] at this
  exact absurd this (by simp)

/-- A prime under `v ⊔ ω·v ⊔ Φ(t)` which is not under `v` or `ω·v` lies under the image of a
prime of `t`. -/
theorem le_sC {t w : Tm} (hw : primeAtom w = true) (hwv : fe w v = false)
    (hwo : fe w (om v) = false) (hle : fe w (sum (sum v (om v)) (Phi y v' t)) = true) :
    ∃ b, om (cone b) ∈ pr t ∧ fe (cone b) v' = false ∧ fe w (img y b) = true := by
  rw [fe_prime_sum hw, fe_prime_sum hw, hwv, hwo] at hle
  simp only [Bool.or_false, Bool.false_or] at hle
  obtain ⟨w', hw', h'⟩ := exists_of_fe_prime_sumL hw _ hle
  obtain ⟨b, hmem, hcv, rfl⟩ := mem_Phi_list.mp hw'
  exact ⟨b, hmem, hcv, h'⟩

/-- A term containing `ω·C(x)` and no large image is not equivalent to `v ⊔ ω·v ⊔ Φ(t)`. -/
theorem not_eqv_sC (h : SHyp v y v' x) {s t : Tm} (hs : fe (om (cone x)) s = true)
    (hbad : ∀ a : Tm, fe y a = true → fe (img y a) s = false)
    (htz : fe t (om (cone v')) = true) : ¬Eqv s (sum (sum v (om v)) (Phi y v' t)) := by
  intro he
  obtain ⟨b, hmem, hcv, hle⟩ := le_sC (w := om (cone x)) rfl h.omx_not.1 h.omx_not.2
    (fe_trans hs he.1)
  have hyb : fe y b = true := by
    by_contra hc
    rw [h.x_not_le_img (bad_le htz hmem hcv) (by simpa using hc)] at hle
    exact absurd hle (by simp)
  have := fe_trans (fe_trans (fe_mem_sumL (mem_Phi_list.mpr ⟨b, hmem, hcv, rfl⟩))
    (fe_sum_right (sum v (om v)) (Phi y v' t))) he.2
  rw [hbad b hyb] at this
  exact absurd this (by simp)

/-- `c` does not lie under `v ⊔ ω·v ⊔ ω·C(x)`. -/
theorem c_not_le_s1 (h : SHyp v y v' x) :
    fe (cone v) (sum (sum v (om v)) (om (cone x))) = false := by
  have h0 := fe_cone_self h.vne
  have h3 : fe (cone v) x = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe (cone v) x = true) h.hx1
    rw [h0] at this
    exact absurd this (by simp)
  rw [fe_cone_sum, fe_cone_sum, fe_cone_om, fe_cone_om, fe_cone_cone, h0, h3, h.hx2]
  rfl

/-- Comparing `v ⊔ ω·v ⊔ Φ(t₁)` and `v ⊔ ω·v ⊔ Φ(t₂)` compares `t₁` and `t₂`. -/
theorem le_of_sC_le (h : SHyp v y v' x) {t₁ t₂ : Tm} (ht₁ : fe t₁ (om (cone v')) = true)
    (ht₂ : fe t₂ (om (cone v')) = true) (hc₂ : fe (cone v') t₂ = true)
    (hle : fe (sum (sum v (om v)) (Phi y v' t₁)) (sum (sum v (om v)) (Phi y v' t₂)) = true) :
    fe t₁ t₂ = true := by
  refine fe_trans (eqv_sumL_pr t₁).1 (fe_sumL fun p hp ↦ ?_)
  rcases h.atom_cases (primeAtom_of_mem_pr t₁ p hp) (fe_trans (fe_of_mem_pr hp) ht₁) with
    h' | ⟨a, rfl, hac, hcv⟩
  · exact fe_trans h' hc₂
  · have hav := fe_of_cone_cone hac hcv
    have hw : fe (img y a) (sum (sum v (om v)) (Phi y v' t₁)) = true :=
      fe_trans (fe_mem_sumL (mem_Phi_list.mpr ⟨a, hp, hcv, rfl⟩)) (fe_sum_right _ _)
    obtain ⟨b, hbmem, hbcv, hle'⟩ := le_sC (primeAtom_img y a) (h.img_not_v hcv).1
      (h.img_not_v hcv).2 (fe_trans hw hle)
    have := h.img_reflect hav (bad_le ht₂ hbmem hbcv) hle'
    exact fe_trans (by rw [fe_om, fo_cone_om]; exact this) (fe_of_mem_pr hbmem)

/-- The shape of a prime between `z'` and `P'`. -/
theorem dom_cases (h : SHyp v y v' x) {g : Tm} (hg : InTop v' g) :
    (∃ t, g = om (cone t) ∧ Eqv (cone t) (cone v')) ∨
      ∃ t, g = cone t ∧ fe (cone v') t = true ∧ fe t (om (cone v')) = true := by
  obtain ⟨hp, h1, h2⟩ := hg
  rcases primeAtom_cases hp with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [fe_om, fo_cone_pt] at h1
    exact absurd h1 (by simp)
  · rw [fe_om, fo_cone_om, fe_cone_pt, h.v'ne] at h1
    exact absurd h1 (by simp)
  · rw [fe_om, fo_cone_cone] at h1
    refine Or.inr ⟨t, rfl, h1, ?_⟩
    rw [fe_cone_cone, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · rw [fe_cone_om] at h2
      have := fe_trans h2 h1
      rw [fe_cone_self (nonempty_of_fe h1 rfl)] at this
      exact absurd this (by simp)
    · exact h2
  · rw [fe_om, fo_cone_om] at h1
    rw [fe_om, fo_cone_cone, fe_cone_om] at h2
    exact Or.inl ⟨t, rfl, h2, h1⟩

theorem s1_spec (h : SHyp v y v' x) :
    fe (sum (sum v (om v)) (om (cone x))) (om (cone v)) = true ∧
      fe (sum (sum v (om v)) (om (cone x))) v = false := by
  refine ⟨by rw [fe_sum, v_le_z v, h.omx_le_z]; rfl, ?_⟩
  rw [fe_sum, h.omx_not.1, Bool.and_false]

theorem s2_spec (h : SHyp v y v' x) :
    fe (sum (cone v) (om (cone x))) (om (cone v)) = true ∧
      fe (sum (cone v) (om (cone x))) v = false := by
  refine ⟨by rw [fe_sum, fe_self_om, h.omx_le_z]; rfl, ?_⟩
  rw [fe_sum, fe_cone_self h.vne, Bool.false_and]

theorem sC_spec (h : SHyp v y v' x) {t : Tm} (htz : fe t (om (cone v')) = true)
    (htc : fe t (cone v') = false) :
    fe (sum (sum v (om v)) (Phi y v' t)) (om (cone v)) = true ∧
      fe (sum (sum v (om v)) (Phi y v' t)) v = false := by
  refine ⟨by rw [fe_sum, v_le_z v, h.Phi_le htz]; rfl, ?_⟩
  obtain ⟨a, hmem, hcv⟩ := h.exists_bad htz htc
  by_contra hc
  have := fe_trans (fe_trans (fe_mem_sumL (mem_Phi_list.mpr ⟨a, hmem, hcv, rfl⟩))
    (fe_sum_right (sum v (om v)) (Phi y v' t)))
    (by simpa using hc : fe (sum (sum v (om v)) (Phi y v' t)) v = true)
  rw [(h.img_not_v hcv).1] at this
  exact absurd this (by simp)

/-- The value of the injection on a cone. -/
theorem fhat_cone (v y v' x t : Tm) : fhat v y v' x (cone t) =
    if fe t (cone v') then cone (sum (cone v) (om (cone x)))
      else cone (sum (sum v (om v)) (Phi y v' t)) := rfl

/-- The injection maps primes between `z'` and `P'` to primes under `P` and not under `z`. -/
theorem fhat_mem (h : SHyp v y v' x) {g : Tm} (hg : InTop v' g) :
    primeAtom (fhat v y v' x g) = true ∧
      fe (fhat v y v' x g) (cone (om (cone v))) = true ∧
      fe (fhat v y v' x g) (om (cone v)) = false := by
  rcases h.dom_cases hg with ⟨t, rfl, -⟩ | ⟨t, rfl, -, htz⟩
  · exact ⟨rfl, cone_in_U h.s1_spec.1 h.s1_spec.2⟩
  · rw [fhat_cone]
    by_cases htc : fe t (cone v') = true
    · rw [if_pos htc]
      exact ⟨rfl, cone_in_U h.s2_spec.1 h.s2_spec.2⟩
    · rw [if_neg htc]
      have hs := h.sC_spec htz (by simpa using htc)
      exact ⟨rfl, cone_in_U hs.1 hs.2⟩

theorem s1_ne (h : SHyp v y v' x) : (sum (sum v (om v)) (om (cone x))).nonempty = true := by
  simp [nonempty, h.vne]

theorem sC_ne (h : SHyp v y v' x) (t : Tm) :
    (sum (sum v (om v)) (Phi y v' t)).nonempty = true := by
  simp [nonempty, h.vne]

theorem s2_ne (v x : Tm) : (sum (cone v) (om (cone x))).nonempty = true := rfl

theorem not_eqv_s1_s2 (h : SHyp v y v' x) :
    ¬Eqv (sum (sum v (om v)) (om (cone x))) (sum (cone v) (om (cone x))) := by
  intro he
  have := fe_trans (fe_sum_left (cone v) (om (cone x))) he.2
  rw [h.c_not_le_s1] at this
  exact absurd this (by simp)

theorem not_eqv_s1_sC (h : SHyp v y v' x) {t : Tm} (htz : fe t (om (cone v')) = true) :
    ¬Eqv (sum (sum v (om v)) (om (cone x))) (sum (sum v (om v)) (Phi y v' t)) := by
  refine h.not_eqv_sC (fe_sum_right _ _) (fun a hya ↦ ?_) htz
  obtain ⟨h1, h2, h3, -⟩ := h.img_big hya
  rw [fe_prime_sum (primeAtom_img y a), fe_prime_sum (primeAtom_img y a), h1, h2, h3]
  rfl

theorem not_eqv_s2_sC (h : SHyp v y v' x) {t : Tm} (htz : fe t (om (cone v')) = true) :
    ¬Eqv (sum (cone v) (om (cone x))) (sum (sum v (om v)) (Phi y v' t)) := by
  refine h.not_eqv_sC (fe_sum_right _ _) (fun a hya ↦ ?_) htz
  obtain ⟨-, -, h3, h4⟩ := h.img_big hya
  rw [fe_prime_sum (primeAtom_img y a), h3, h4]
  rfl

/-- **The injection reflects equivalence.** -/
theorem fhat_reflect (h : SHyp v y v' x) {g₁ g₂ : Tm} (h₁ : InTop v' g₁) (h₂ : InTop v' g₂)
    (he : Eqv (fhat v y v' x g₁) (fhat v y v' x g₂)) : Eqv g₁ g₂ := by
  -- an `ω`-type and a cone have inequivalent images
  have mixed : ∀ {t₁ t₂ : Tm}, fe t₂ (om (cone v')) = true →
      ¬Eqv (fhat v y v' x (om (cone t₁))) (fhat v y v' x (cone t₂)) := by
    intro t₁ t₂ htz he
    rw [fhat_cone] at he
    split at he
    · exact h.not_eqv_s1_s2 (eqv_of_eqv_cone h.s1_ne (s2_ne v x) he)
    · exact h.not_eqv_s1_sC htz (eqv_of_eqv_cone h.s1_ne (h.sC_ne t₂) he)
  rcases h.dom_cases h₁ with ⟨t₁, rfl, e₁⟩ | ⟨t₁, rfl, hc₁, hz₁⟩ <;>
    rcases h.dom_cases h₂ with ⟨t₂, rfl, e₂⟩ | ⟨t₂, rfl, hc₂, hz₂⟩
  · have e := e₁.trans e₂.symm
    exact ⟨by rw [fe_om, fo_cone_om]; exact e.1, by rw [fe_om, fo_cone_om]; exact e.2⟩
  · exact absurd he (mixed hz₂)
  · exact absurd he.symm (mixed hz₁)
  · rw [fhat_cone, fhat_cone] at he
    by_cases k₁ : fe t₁ (cone v') = true <;> by_cases k₂ : fe t₂ (cone v') = true
    · exact Eqv.cone ⟨fe_trans k₁ hc₂, fe_trans k₂ hc₁⟩
    · rw [if_pos k₁, if_neg k₂] at he
      exact absurd (eqv_of_eqv_cone (s2_ne v x) (h.sC_ne t₂) he) (h.not_eqv_s2_sC hz₂)
    · rw [if_neg k₁, if_pos k₂] at he
      exact absurd (eqv_of_eqv_cone (s2_ne v x) (h.sC_ne t₁) he.symm) (h.not_eqv_s2_sC hz₁)
    · rw [if_neg k₁, if_neg k₂] at he
      have e := eqv_of_eqv_cone (h.sC_ne t₁) (h.sC_ne t₂) he
      exact Eqv.cone ⟨h.le_of_sC_le hz₁ hz₂ hc₂ e.1, h.le_of_sC_le hz₂ hz₁ hc₁ e.2⟩

/-- **The injection lemma.** A list of pairwise inequivalent primes between `z'` and `P'` gives
a list of the same length of pairwise inequivalent primes under `P` and not under `z`. -/
theorem lemmaS (h : SHyp v y v' x) (l' : List Tm) (hp : l'.Pairwise fun a b ↦ ¬Eqv a b)
    (hl : ∀ g ∈ l', InTop v' g) :
    ∃ l₂ : List Tm, l₂.length = l'.length ∧ (l₂.Pairwise fun a b ↦ ¬Eqv a b) ∧
      ∀ g ∈ l₂, primeAtom g = true ∧ fe g (cone (om (cone v))) = true ∧
        fe g (om (cone v)) = false := by
  refine ⟨l'.map (fhat v y v' x), List.length_map _, ?_, fun g hg ↦ ?_⟩
  · rw [List.pairwise_map]
    exact hp.imp_of_mem fun {a b} ha hb hab he ↦ hab (h.fhat_reflect (hl a ha) (hl b hb) he)
  · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
    exact h.fhat_mem (hl g' hg')

end SHyp

end Tm

end Funktor.Open.P58
