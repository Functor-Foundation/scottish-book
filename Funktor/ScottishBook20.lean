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
import FormalConjectures.ScottishBook.«20»

/-!
# Scottish Book Problem 20 (Ulam): axial maps do not approximate uniformly

We prove `ScottishBook20.scottish_book_20.variants.injective` and derive from it
`ScottishBook20.scottish_book_20`: the twist of the plane, which rotates the circle of radius `ρ`
around the origin by the angle `ρ`, is not within sup-distance `1` of any finite composition of
axial maps (continuous injective maps `(x, y) ↦ (x, f (x, y))` or `(x, y) ↦ (g (x, y), y)`, not
necessarily onto, as in the entry; axial homeomorphisms are a special case).

The invariant is Eggleston's (H. G. Eggleston, *A property of plane homeomorphisms*, Fund. Math. 42
(1955), §1, (1), (2), Lemma 1 and Theorem 1): the oscillation `α (A, p)` of a continuous argument
of a path around a point off it.
* `exists_isArg`: a continuous path avoiding `p` has a continuous argument around `p` (path lifting
  for the covering `exp : ℂ → ℂ \ {0}`).
* `osc_lt_of_avoid`: a continuous function on `[0, 1]` that avoids `a + 2πℤ` oscillates by less
  than `2π` (intermediate value theorem).
* `osc_step_fst` (Eggleston's Lemma 1, in the pointwise form (4) used in its proof): if `T` is
  injective, continuous and preserves the first coordinate, the argument `θ'` of `T ∘ c` around
  `T p` oscillates by less than `2π` more than the argument `θ` of `c` around `p`. The vertical
  line through `p` goes into the vertical line through `T p`, sides are kept, and `T` restricted to
  the line is strictly monotone; hence `θ' - θ` (if increasing) or `θ' + θ` (if decreasing) never
  meets `π + 2πℤ`. `osc_step` covers the other kind of axial map by swapping coordinates, and
  `osc_comp` iterates along a composition.
* `osc_close`: if the vectors `c₁ t - q₁` and `c₂ t - q₂` are always closer to each other than
  `c₂ t - q₂` is to `0`, the difference of the arguments never meets `π + 2πℤ`.
* A segment has argument oscillation at most `2π` around any point off it (`osc_seg`). Take the
  segment `t ↦ (10 + 2πKt, 0)`, `K = s + 2` for a composition `σ` of `s` axial maps, and the point
  `0`: the argument of `σ ∘ seg` around `σ 0` oscillates by at most `2π + 2πs`. Its twist turns
  `K` full times around `0` at distance `≥ 2`, and `σ 0` is within `1` of `twist 0 = 0`, so
  `osc_close` applies with `q₁ = σ 0`, `q₂ = 0`: `2πK < 2π + 2πs + 2π`, a contradiction.

Eggleston proves (4) for polygonal arcs without vertical segments (a minimal subarc and its
crossings with the vertical line), uses spirals translated along the `x`-axis around different
centres and the preimage of the centre (homeomorphisms are onto). The proof of the lemma by the
continuity of `θ' ∓ θ`, the twist with a single centre, the cruder segment bound `2π` (Eggleston
has `π`, hence `K = s + 2` instead of his `s + 1`), the centre `σ 0` instead of a preimage (so that
maps need not be onto), and working with the sup metric of `ℝ × ℝ` are ours.
-/

open Set Topology unitInterval
open scoped Real

namespace Funktor.ScottishBook20

/-- `θ` is a continuous argument of the path `c` around the point `p`. -/
def IsArg (c : I → ℝ × ℝ) (p : ℝ × ℝ) (θ : I → ℝ) : Prop :=
  Continuous θ ∧ ∀ t, ∃ r : ℝ, 0 < r ∧ c t - p = r • (Real.cos (θ t), Real.sin (θ t))

/-- A continuous real function on `[0, 1]` that avoids `a + 2πℤ` oscillates by less than `2π`. -/
lemma osc_lt_of_avoid {g : I → ℝ} (hg : Continuous g) (a : ℝ)
    (hav : ∀ t (k : ℤ), g t ≠ a + 2 * π * k) (t u : I) : |g t - g u| < 2 * π := by
  have hπ := Real.pi_pos
  by_contra hcon
  push Not at hcon
  -- an interval of length `≥ 2π` contains a point of `a + 2πℤ`
  have key : ∀ t u : I, g t + 2 * π ≤ g u → False := by
    intro t u htu
    set k : ℤ := ⌈(g t - a) / (2 * π)⌉ with hk
    have h1 : (g t - a) / (2 * π) ≤ k := Int.le_ceil _
    have h2 : (k : ℝ) < (g t - a) / (2 * π) + 1 := Int.ceil_lt_add_one _
    have e : 2 * π * ((g t - a) / (2 * π)) = g t - a := by field_simp
    have h1' : g t ≤ a + 2 * π * k := by
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * π)]
    have h2' : a + 2 * π * k < g t + 2 * π := by
      nlinarith [mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 2 * π)]
    obtain ⟨s, hs⟩ := intermediate_value_univ t u hg ⟨h1', by linarith⟩
    exact hav s k hs
  rcases le_abs'.1 hcon with h | h
  · exact key t u (by linarith)
  · exact key u t (by linarith)

/-- Every continuous path avoiding `p` has a continuous argument around `p`. -/
lemma exists_isArg {c : I → ℝ × ℝ} (hc : Continuous c) {p : ℝ × ℝ} (hp : ∀ t, c t ≠ p) :
    ∃ θ, IsArg c p θ := by
  have hne : ∀ t, (⟨(c t - p).1, (c t - p).2⟩ : ℂ) ≠ 0 := by
    intro t h
    apply hp t
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Prod.fst_sub, Prod.snd_sub, Complex.zero_re, Complex.zero_im] at h1 h2
    exact Prod.ext (sub_eq_zero.1 h1) (sub_eq_zero.1 h2)
  let γ : C(I, {z : ℂ // z ≠ 0}) := ⟨fun t ↦ ⟨⟨(c t - p).1, (c t - p).2⟩, hne t⟩, by
    refine Continuous.subtype_mk ?_ _
    exact Complex.equivRealProdCLM.symm.continuous.comp (hc.sub continuous_const)⟩
  obtain ⟨Γ, hΓ, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts γ
    (Complex.log (γ 0)) (by ext; simp [Complex.exp_log (γ 0).2])
  refine ⟨fun t ↦ (Γ t).im, Complex.continuous_im.comp Γ.continuous, fun t ↦ ?_⟩
  have h := congrArg Subtype.val (congrFun hΓ t)
  simp only [Function.comp_apply, γ, ContinuousMap.coe_mk] at h
  refine ⟨Real.exp (Γ t).re, Real.exp_pos _, ?_⟩
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  rw [Complex.exp_re] at h1
  rw [Complex.exp_im] at h2
  ext
  · simpa using h1.symm
  · simpa using h2.symm



lemma cos_sin_of_eq {x y : ℝ} {k : ℤ} (h : y = x + π + 2 * π * k) :
    Real.cos y = -Real.cos x ∧ Real.sin y = -Real.sin x := by
  have : y = (x + π) + (k : ℝ) * (2 * π) := by rw [h]; ring
  rw [this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_add_pi,
    Real.sin_add_pi]
  exact ⟨rfl, rfl⟩

lemma cos_sin_of_eq' {x y : ℝ} {k : ℤ} (h : y = -x + π + 2 * π * k) :
    Real.cos y = -Real.cos x ∧ Real.sin y = Real.sin x := by
  have : y = (π - x) + (k : ℝ) * (2 * π) := by rw [h]; ring
  rw [this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi, Real.cos_pi_sub,
    Real.sin_pi_sub]
  exact ⟨rfl, rfl⟩

/-- **Eggleston's lemma** (Fund. Math. 42 (1955), Lemma 1, for one map), for a map preserving the
first coordinate: the argument of the image path around the image point oscillates by less than
`2π` more than the argument of the path. -/
lemma osc_step_fst {T : ℝ × ℝ → ℝ × ℝ} (hT : Continuous T) (hinj : Function.Injective T)
    (h1 : ∀ q, (T q).1 = q.1) {c : I → ℝ × ℝ} {p : ℝ × ℝ} {θ θ' : I → ℝ}
    (hθ : IsArg c p θ) (hθ' : IsArg (T ∘ c) (T p) θ') {B : ℝ}
    (hB : ∀ t u, |θ t - θ u| ≤ B) (t u : I) : |θ' t - θ' u| < B + 2 * π := by
  set f : ℝ → ℝ := fun y ↦ (T (p.1, y)).2 with hf
  have hfc : Continuous f := continuous_snd.comp (hT.comp (by fun_prop))
  have hfi : Function.Injective f := by
    intro y y' hy
    have : T (p.1, y) = T (p.1, y') := Prod.ext (by rw [h1, h1]) hy
    exact congrArg Prod.snd (hinj this)
  have hp : p = (p.1, p.2) := rfl
  -- common part: at a parameter where the two arguments are opposite in the first coordinate,
  -- the path is on the vertical line through `p`
  have hvert : ∀ s r r', 0 < r → 0 < r' →
      c s - p = r • (Real.cos (θ s), Real.sin (θ s)) →
      (T ∘ c) s - T p = r' • (-Real.cos (θ s), Real.sin (θ' s)) →
      Real.cos (θ s) = 0 ∧ (c s).1 = p.1 ∧ (c s).2 - p.2 = r * Real.sin (θ s) ∧
        f (c s).2 - f p.2 = r' * Real.sin (θ' s) := by
    intro s r r' hr hr' e e'
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    have e1' := congrArg Prod.fst e'
    have e2' := congrArg Prod.snd e'
    simp only [Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Function.comp_apply, h1] at e1 e2 e1' e2'
    have hcos : Real.cos (θ s) = 0 := by
      have : (r + r') * Real.cos (θ s) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · exact h
    have hx : (c s).1 = p.1 := by rw [hcos, mul_zero] at e1; linarith
    refine ⟨hcos, hx, e2, ?_⟩
    have hcs : c s = (p.1, (c s).2) := Prod.ext hx rfl
    simp only [hf]
    rw [← hcs, ← hp]
    exact e2'
  rcases hfc.strictMono_of_inj hfi with hmono | hanti
  · -- the difference of the arguments avoids `π + 2πℤ`
    have hav : ∀ s (k : ℤ), θ' s - θ s ≠ π + 2 * π * k := by
      intro s k hk
      obtain ⟨hcs, hss⟩ := cos_sin_of_eq (k := k) (by linarith : θ' s = θ s + π + 2 * π * k)
      obtain ⟨r, hr, e⟩ := hθ.2 s
      obtain ⟨r', hr', e'⟩ := hθ'.2 s
      rw [hcs] at e'
      obtain ⟨hcos, -, e2, e2'⟩ := hvert s r r' hr hr' e e'
      rw [hss] at e2'
      have hsin : Real.sin (θ s) ≠ 0 := by
        intro h0; have := Real.sin_sq_add_cos_sq (θ s); rw [h0, hcos] at this; norm_num at this
      rcases hsin.lt_or_gt with hneg | hpos
      · have h1' : (c s).2 < p.2 := by nlinarith
        have := hmono h1'; nlinarith
      · have h1' : p.2 < (c s).2 := by nlinarith
        have := hmono h1'; nlinarith
    have hg := osc_lt_of_avoid (hθ'.1.sub hθ.1) π hav t u
    simp only [Pi.sub_apply] at hg
    have := hB t u
    calc |θ' t - θ' u| = |((θ' t - θ t) - (θ' u - θ u)) + (θ t - θ u)| := by ring_nf
      _ ≤ |(θ' t - θ t) - (θ' u - θ u)| + |θ t - θ u| := abs_add_le _ _
      _ < B + 2 * π := by linarith
  · have hav : ∀ s (k : ℤ), θ' s + θ s ≠ π + 2 * π * k := by
      intro s k hk
      obtain ⟨hcs, hss⟩ := cos_sin_of_eq' (k := k) (by linarith : θ' s = -θ s + π + 2 * π * k)
      obtain ⟨r, hr, e⟩ := hθ.2 s
      obtain ⟨r', hr', e'⟩ := hθ'.2 s
      rw [hcs] at e'
      obtain ⟨hcos, -, e2, e2'⟩ := hvert s r r' hr hr' e e'
      rw [hss] at e2'
      have hsin : Real.sin (θ s) ≠ 0 := by
        intro h0; have := Real.sin_sq_add_cos_sq (θ s); rw [h0, hcos] at this; norm_num at this
      rcases hsin.lt_or_gt with hneg | hpos
      · have h1' : (c s).2 < p.2 := by nlinarith
        have := hanti h1'; nlinarith
      · have h1' : p.2 < (c s).2 := by nlinarith
        have := hanti h1'; nlinarith
    have hg := osc_lt_of_avoid (hθ'.1.add hθ.1) π hav t u
    simp only [Pi.add_apply] at hg
    have := hB t u
    calc |θ' t - θ' u| = |((θ' t + θ t) - (θ' u + θ u)) - (θ t - θ u)| := by ring_nf
      _ ≤ |(θ' t + θ t) - (θ' u + θ u)| + |θ t - θ u| := abs_sub _ _
      _ < B + 2 * π := by linarith

lemma isArg_swap {c : I → ℝ × ℝ} {p : ℝ × ℝ} {θ : I → ℝ} (h : IsArg c p θ) :
    IsArg (Prod.swap ∘ c) p.swap (fun t ↦ π / 2 - θ t) := by
  refine ⟨continuous_const.sub h.1, fun t ↦ ?_⟩
  obtain ⟨r, hr, e⟩ := h.2 t
  refine ⟨r, hr, ?_⟩
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  have e1 : (c t).1 - p.1 = r * Real.cos (θ t) := by simpa using congrArg Prod.fst e
  have e2 : (c t).2 - p.2 = r * Real.sin (θ t) := by simpa using congrArg Prod.snd e
  ext
  · simpa using e2
  · simpa using e1

/-- Eggleston's lemma for both kinds of axial maps (the second by swapping coordinates). -/
lemma osc_step {T : ℝ × ℝ → ℝ × ℝ} (hTc : Continuous T) (hTi : Function.Injective T)
    (hax : (∀ q, (T q).1 = q.1) ∨ ∀ q, (T q).2 = q.2) {c : I → ℝ × ℝ}
    {p : ℝ × ℝ} {θ θ' : I → ℝ} (hθ : IsArg c p θ) (hθ' : IsArg (T ∘ c) (T p) θ') {B : ℝ}
    (hB : ∀ t u, |θ t - θ u| ≤ B) (t u : I) : |θ' t - θ' u| < B + 2 * π := by
  rcases hax with h1 | h2
  · exact osc_step_fst hTc hTi h1 hθ hθ' hB t u
  · -- conjugate by the swap of coordinates
    set T' : ℝ × ℝ → ℝ × ℝ := Prod.swap ∘ T ∘ Prod.swap with hT'
    have hT'c : Continuous T' := continuous_swap.comp (hTc.comp continuous_swap)
    have hT'i : Function.Injective T' :=
      Prod.swap_injective.comp (hTi.comp Prod.swap_injective)
    have hT'1 : ∀ q, (T' q).1 = q.1 := fun q ↦ by simp [hT', h2]
    have hs := isArg_swap hθ
    have hs' := isArg_swap hθ'
    have hB' : ∀ t u, |(π / 2 - θ t) - (π / 2 - θ u)| ≤ B := fun t u ↦ by
      rw [show (π / 2 - θ t) - (π / 2 - θ u) = -(θ t - θ u) by ring, abs_neg]; exact hB t u
    have hs'' : IsArg (T' ∘ (Prod.swap ∘ c)) (T' p.swap) (fun t ↦ π / 2 - θ' t) := by
      have e1 : T' ∘ (Prod.swap ∘ c) = Prod.swap ∘ T ∘ c := by
        funext s; simp [hT', Prod.swap_swap]
      have e2 : T' p.swap = (T p).swap := by simp [hT']
      rw [e1, e2]; exact hs'
    have := osc_step_fst hT'c hT'i hT'1 hs hs'' hB' t u
    rwa [show (π / 2 - θ' t) - (π / 2 - θ' u) = -(θ' t - θ' u) by ring, abs_neg] at this

/-- A continuous injective map preserving one of the coordinates. -/
def Ax (T : ℝ × ℝ → ℝ × ℝ) : Prop :=
  Continuous T ∧ Function.Injective T ∧ ((∀ p, (T p).1 = p.1) ∨ ∀ p, (T p).2 = p.2)

/-- The composition of a list of maps. -/
def compF (l : List (ℝ × ℝ → ℝ × ℝ)) : ℝ × ℝ → ℝ × ℝ := l.foldr (· ∘ ·) id

lemma compF_props {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ T ∈ l, Ax T) :
    Continuous (compF l) ∧ Function.Injective (compF l) := by
  induction l with
  | nil => exact ⟨continuous_id, Function.injective_id⟩
  | cons T l ih =>
    obtain ⟨h1, h2⟩ := ih fun T' h ↦ hl T' (List.mem_cons_of_mem _ h)
    obtain ⟨hc, hi, -⟩ := hl T List.mem_cons_self
    exact ⟨hc.comp h1, hi.comp h2⟩

/-- Iterating Eggleston's lemma along a composition of `s` axial maps. -/
lemma osc_comp {l : List (ℝ × ℝ → ℝ × ℝ)} (hl : ∀ T ∈ l, Ax T)
    {c : I → ℝ × ℝ} (hc : Continuous c) {p : ℝ × ℝ} (hcp : ∀ t, c t ≠ p) {θ : I → ℝ}
    (hθ : IsArg c p θ) {B : ℝ} (hB : ∀ t u, |θ t - θ u| ≤ B) :
    ∃ θ', IsArg (compF l ∘ c) (compF l p) θ' ∧
      ∀ t u, |θ' t - θ' u| ≤ B + 2 * π * l.length := by
  induction l with
  | nil => exact ⟨θ, hθ, by simpa using hB⟩
  | cons T l ih =>
    have hl' : ∀ T' ∈ l, Ax T' := fun T' h ↦ hl T' (List.mem_cons_of_mem _ h)
    obtain ⟨θ₁, hθ₁, hB₁⟩ := ih hl'
    obtain ⟨hTc, hTi, hax⟩ := hl T List.mem_cons_self
    have hc₁ : Continuous (compF l ∘ c) := (compF_props hl').1.comp hc
    have hne : ∀ t, (T ∘ (compF l ∘ c)) t ≠ T (compF l p) :=
      fun t h ↦ hcp t ((compF_props hl').2 (hTi h))
    obtain ⟨θ₂, hθ₂⟩ := exists_isArg (hTc.comp hc₁) hne
    refine ⟨θ₂, hθ₂, fun t u ↦ ?_⟩
    have := osc_step hTc hTi hax hθ₁ hθ₂ hB₁ t u
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

/-- If the vectors `c₁ t - q₁` and `c₂ t - q₂` are always closer to each other than the second is to
`0`, their arguments differ in oscillation by less than `2π`. -/
lemma osc_close {c₁ c₂ : I → ℝ × ℝ} {q₁ q₂ : ℝ × ℝ} {θ₁ θ₂ : I → ℝ} (h₁ : IsArg c₁ q₁ θ₁)
    (h₂ : IsArg c₂ q₂ θ₂) (hd : ∀ t, ‖(c₁ t - q₁) - (c₂ t - q₂)‖ < ‖c₂ t - q₂‖)
    (t u : I) : |θ₂ t - θ₂ u| < |θ₁ t - θ₁ u| + 2 * π := by
  have hav : ∀ s (k : ℤ), θ₁ s - θ₂ s ≠ π + 2 * π * k := by
    intro s k hk
    obtain ⟨hcs, hss⟩ := cos_sin_of_eq (k := k) (by linarith : θ₁ s = θ₂ s + π + 2 * π * k)
    obtain ⟨r₁, hr₁, e₁⟩ := h₁.2 s
    obtain ⟨r₂, hr₂, e₂⟩ := h₂.2 s
    rw [hcs, hss] at e₁
    have key : (c₁ s - q₁) - (c₂ s - q₂) = -((r₁ + r₂) / r₂) • (c₂ s - q₂) := by
      rw [e₁, e₂]
      ext <;> simp <;> field_simp <;> ring
    have := hd s
    rw [key, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (by positivity)] at this
    have h1 : 1 ≤ (r₁ + r₂) / r₂ := by rw [le_div_iff₀ hr₂]; linarith
    nlinarith [norm_nonneg (c₂ s - q₂)]
  have hg := osc_lt_of_avoid (h₁.1.sub h₂.1) π hav t u
  simp only [Pi.sub_apply] at hg
  calc |θ₂ t - θ₂ u| = |(θ₁ t - θ₁ u) - ((θ₁ t - θ₂ t) - (θ₁ u - θ₂ u))| := by ring_nf
    _ ≤ |θ₁ t - θ₁ u| + |(θ₁ t - θ₂ t) - (θ₁ u - θ₂ u)| := abs_sub _ _
    _ < |θ₁ t - θ₁ u| + 2 * π := by linarith


/- ### A continuous nonvanishing function on `[0, 1]` has constant sign -/

lemma pos_or_neg {f : I → ℝ} (hf : Continuous f) (h0 : ∀ t, f t ≠ 0) :
    (∀ t, 0 < f t) ∨ ∀ t, f t < 0 := by
  rcases (h0 0).lt_or_gt with hneg | hpos
  · refine Or.inr fun t ↦ ?_
    by_contra h
    push Not at h
    obtain ⟨s, hs⟩ := intermediate_value_univ 0 t hf ⟨hneg.le, h⟩
    exact h0 s hs
  · refine Or.inl fun t ↦ ?_
    by_contra h
    push Not at h
    obtain ⟨s, hs⟩ := intermediate_value_univ t 0 hf ⟨h, hpos.le⟩
    exact h0 s hs

lemma sin_add_two_pi_mul (x : ℝ) (k : ℤ) : Real.sin (x + 2 * π * k) = Real.sin x := by
  rw [show x + 2 * π * k = x + k * (2 * π) by ring, Real.sin_add_int_mul_two_pi]

lemma cos_add_two_pi_mul (x : ℝ) (k : ℤ) : Real.cos (x + 2 * π * k) = Real.cos x := by
  rw [show x + 2 * π * k = x + k * (2 * π) by ring, Real.cos_add_int_mul_two_pi]

/-- The horizontal segment `t ↦ (10 + 2πKt, 0)`. -/
noncomputable def seg (K : ℕ) (t : I) : ℝ × ℝ := (10 + 2 * π * K * t, 0)

lemma continuous_seg (K : ℕ) : Continuous (seg K) := by unfold seg; fun_prop

/-- The argument of a segment around a point off it oscillates by at most `2π`. -/
lemma osc_seg {K : ℕ} {p : ℝ × ℝ} (hp : ∀ t, seg K t ≠ p) {θ : I → ℝ} (hθ : IsArg (seg K) p θ)
    (t u : I) : |θ t - θ u| ≤ 2 * π := by
  have e : ∀ s, ∃ r : ℝ, 0 < r ∧ 10 + 2 * π * K * s - p.1 = r * Real.cos (θ s) ∧
      -p.2 = r * Real.sin (θ s) := by
    intro s
    obtain ⟨r, hr, h⟩ := hθ.2 s
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp only [seg, Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at h1 h2
    exact ⟨r, hr, h1, by linarith⟩
  refine le_of_lt ?_
  rcases lt_trichotomy p.2 0 with hneg | hzero | hpos
  · -- the sine is positive, so the argument avoids `-π/2 + 2πℤ`
    refine osc_lt_of_avoid hθ.1 (-(π / 2)) (fun s k hk ↦ ?_) t u
    obtain ⟨r, hr, -, e2⟩ := e s
    rw [hk, sin_add_two_pi_mul, Real.sin_neg, Real.sin_pi_div_two] at e2
    linarith
  · rcases pos_or_neg (f := fun s : I ↦ 10 + 2 * π * K * s - p.1) (by fun_prop) (fun s hs ↦
      hp s (Prod.ext (by simp only [seg]; linarith) (by simp [seg, hzero]))) with h | h
    · refine osc_lt_of_avoid hθ.1 π (fun s k hk ↦ ?_) t u
      obtain ⟨r, hr, e1, -⟩ := e s
      rw [hk, cos_add_two_pi_mul, Real.cos_pi] at e1
      have := h s; linarith
    · refine osc_lt_of_avoid hθ.1 0 (fun s k hk ↦ ?_) t u
      obtain ⟨r, hr, e1, -⟩ := e s
      rw [hk, zero_add, show 2 * π * (k : ℝ) = 0 + 2 * π * k by ring, cos_add_two_pi_mul,
        Real.cos_zero] at e1
      have := h s; linarith
  · refine osc_lt_of_avoid hθ.1 (π / 2) (fun s k hk ↦ ?_) t u
    obtain ⟨r, hr, -, e2⟩ := e s
    rw [hk, sin_add_two_pi_mul, Real.sin_pi_div_two] at e2
    linarith

/- ### The twist of the plane -/

/-- Rotation by the angle `φ`. -/
noncomputable def rot (φ : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 * Real.cos φ - q.2 * Real.sin φ, q.1 * Real.sin φ + q.2 * Real.cos φ)

/-- The Euclidean norm. -/
noncomputable def rad (q : ℝ × ℝ) : ℝ := Real.sqrt (q.1 ^ 2 + q.2 ^ 2)

lemma rad_rot (φ : ℝ) (q : ℝ × ℝ) : rad (rot φ q) = rad q := by
  unfold rad rot
  congr 1
  have h := Real.sin_sq_add_cos_sq φ
  linear_combination (q.1 ^ 2 + q.2 ^ 2) * h

lemma rot_neg_rot (φ : ℝ) (q : ℝ × ℝ) : rot (-φ) (rot φ q) = q := by
  have h := Real.sin_sq_add_cos_sq φ
  ext <;> simp only [rot, Real.cos_neg, Real.sin_neg]
  · linear_combination q.1 * h
  · linear_combination q.2 * h

lemma rot_rot_neg (φ : ℝ) (q : ℝ × ℝ) : rot φ (rot (-φ) q) = q := by
  simpa using rot_neg_rot (-φ) q

lemma continuous_rad : Continuous rad := by unfold rad; fun_prop

lemma continuous_rot {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Continuous fun q ↦ rot (f q) q := by unfold rot; fun_prop

/-- The twist `q ↦ rot ‖q‖ q`: each circle around the origin is rotated by its radius. -/
noncomputable def twist : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := rot (rad q) q
  invFun q := rot (-rad q) q
  left_inv q := by simp only [rad_rot, rot_neg_rot]
  right_inv q := by simp only [rad_rot, rot_rot_neg]
  continuous_toFun := continuous_rot continuous_rad
  continuous_invFun := continuous_rot continuous_rad.neg

lemma twist_seg (K : ℕ) (t : I) :
    twist (seg K t) = (10 + 2 * π * K * t) • (Real.cos (10 + 2 * π * K * t),
      Real.sin (10 + 2 * π * K * t)) := by
  have ha : 0 ≤ 10 + 2 * π * K * (t : ℝ) := by
    have := t.2.1; have := Real.pi_pos; positivity
  have hr : rad (seg K t) = 10 + 2 * π * K * t := by
    simp only [rad, seg]; rw [show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq ha]
  change rot (rad (seg K t)) (seg K t) = _
  rw [hr]
  ext <;> simp [rot, seg]

lemma two_le_abs_of_sq {x : ℝ} (h : 4 ≤ x ^ 2) : 2 ≤ |x| := by
  by_contra hlt
  push Not at hlt
  nlinarith [sq_abs x, abs_nonneg x]

lemma two_le_norm_twist_seg (K : ℕ) (t : I) : 2 ≤ ‖twist (seg K t) - 0‖ := by
  rw [sub_zero, twist_seg, Prod.norm_def]
  set a := 10 + 2 * π * K * (t : ℝ)
  have ha : 10 ≤ a := by
    have := mul_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg K)) t.2.1
    simp only [a]; linarith
  have h := Real.sin_sq_add_cos_sq a
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Real.norm_eq_abs]
  have h100 : 100 ≤ a ^ 2 := by nlinarith
  rcases le_total (1 / 2) (Real.cos a ^ 2) with hc | hs
  · refine le_max_of_le_left (two_le_abs_of_sq ?_)
    rw [mul_pow]
    nlinarith [mul_le_mul h100 hc (by norm_num) (by positivity)]
  · refine le_max_of_le_right (two_le_abs_of_sq ?_)
    have hs' : 1 / 2 ≤ Real.sin a ^ 2 := by linarith
    rw [mul_pow]
    nlinarith [mul_le_mul h100 hs' (by norm_num) (by positivity)]

lemma twist_zero : twist 0 = 0 := by
  change rot (rad 0) 0 = 0
  ext <;> simp [rot]

/-- **Scottish Book Problem 20** (Ulam), literal reading, answered negatively by Eggleston's
argument: the twist of the plane is not within sup-distance `1` of any finite composition of
continuous injective maps preserving one coordinate. -/
theorem scottish_book_20_injective :
    type_of% _root_.ScottishBook20.scottish_book_20.variants.injective := by
  intro H
  obtain ⟨l, hl, hd⟩ := H twist 1 one_pos
  set K := l.length + 2 with hK
  have hL0 : ∀ t, seg K t ≠ 0 := by
    intro t h
    have h1 := congrArg Prod.fst h
    have := mul_nonneg (mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg K)) t.2.1
    simp only [seg, Prod.fst_zero] at h1
    linarith
  obtain ⟨θ₀, hθ₀⟩ := exists_isArg (continuous_seg K) hL0
  obtain ⟨θ₁, hθ₁, hB₁⟩ := osc_comp hl (continuous_seg K) hL0 hθ₀ (osc_seg hL0 hθ₀)
  have hθ₂ : IsArg (twist ∘ seg K) 0 (fun t ↦ 10 + 2 * π * K * t) := by
    refine ⟨by fun_prop, fun t ↦ ⟨10 + 2 * π * K * t, ?_, ?_⟩⟩
    · have := t.2.1; have := Real.pi_pos; positivity
    · rw [sub_zero, Function.comp_apply, twist_seg]
  have hσ0 : ‖compF l 0‖ < 1 := by
    have := hd 0
    rwa [twist_zero, dist_comm, dist_zero_right] at this
  have hclose : ∀ t, ‖((compF l ∘ seg K) t - compF l 0) - ((twist ∘ seg K) t - 0)‖ <
      ‖(twist ∘ seg K) t - 0‖ := by
    intro t
    have h1 : ‖compF l (seg K t) - twist (seg K t)‖ < 1 := by
      rw [← dist_eq_norm, dist_comm]; exact hd (seg K t)
    have h2 := two_le_norm_twist_seg K t
    calc ‖((compF l ∘ seg K) t - compF l 0) - ((twist ∘ seg K) t - 0)‖
        = ‖(compF l (seg K t) - twist (seg K t)) - compF l 0‖ := by
          simp only [Function.comp_apply, sub_zero]; congr 1; abel
      _ ≤ ‖compF l (seg K t) - twist (seg K t)‖ + ‖compF l 0‖ := norm_sub_le _ _
      _ < ‖(twist ∘ seg K) t - 0‖ := by simp only [Function.comp_apply]; linarith
  have h := osc_close hθ₁ hθ₂ hclose 1 0
  have h1 := hB₁ 1 0
  simp only [Set.Icc.coe_one, Set.Icc.coe_zero, mul_one, mul_zero, add_zero] at h
  rw [show 10 + 2 * π * K - 10 = 2 * π * K by ring, abs_of_nonneg (by positivity), hK] at h
  push_cast at h
  linarith

/-- **Scottish Book Problem 20** (Ulam), answered negatively by Eggleston: the twist of the plane is
not within sup-distance `1` of any finite composition of axial homeomorphisms. -/
theorem scottish_book_20 : type_of% _root_.ScottishBook20.scottish_book_20 := by
  intro H
  refine scottish_book_20_injective fun h ε hε ↦ ?_
  obtain ⟨l, hl, hd⟩ := H h ε hε
  refine ⟨l.map (⇑), fun T hT ↦ ?_, fun p ↦ by simpa [ScottishBook20.comp] using hd p⟩
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hT
  exact ⟨τ.continuous, τ.injective, hl τ hτ⟩

example : type_of% scottish_book_20 = type_of% _root_.ScottishBook20.scottish_book_20 := rfl

example : type_of% scottish_book_20_injective =
    type_of% _root_.ScottishBook20.scottish_book_20.variants.injective := rfl

end Funktor.ScottishBook20
