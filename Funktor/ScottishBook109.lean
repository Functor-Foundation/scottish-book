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
import FormalConjectures.ScottishBook.«109»
import FormalConjecturesForMathlib.RingTheory.MvPolynomial.EvalRelation
import FormalConjecturesForMathlib.Analysis.SpecialFunctions.Log.AlgebraicIndependence

/-!
# Scottish Book Problem 109: proof

Kaczmarz–Turowicz: for any `f₁, …, fₙ` the set `R(f₁, …, fₙ)` of rational expressions in them is
not closed under taking antiderivatives on an open interval `(a, b)`.

If it were, `R` would contain `x` (an antiderivative of `1`), then `1/(x - d)` and so `log(x - d)`
for every `d < a`. Any `n + 1` elements `P_k(f)/Q_k(f)` of `R` satisfy a nonzero polynomial relation
(`EvalRelation.exists_relation`: the localization of `ℝ[X₁, …, Xₙ]` at the `Q_k` has transcendence
degree `n`, and evaluation at `f(x)` lifts to it). But `log(x - d₀), …, log(x - dₙ)` with `d₀ > ⋯ >
dₙ` are algebraically independent on every interval to the right of `d₀`
(`LogIndependence.not_eventually_logEval_eq_zero`): a relation on an interval spreads to all of
`(d₀, ∞)` by the identity theorem; expanding in powers of `log(x - d₀)`, whose
coefficients vanish at `d₀` to finite order by induction and the isolated zeros theorem, the term
with the least order and the highest power of the logarithm dominates as `x → d₀⁺`.
-/

namespace Funktor.ScottishBook109

open MvPolynomial Set Filter Topology _root_.ScottishBook109

section Closure

variable {n : ℕ} {f : Fin n → ℝ → ℝ} {I : Set ℝ}

lemma const_mem (c : ℝ) : (fun _ ↦ c) ∈ RatClosure f I :=
  ⟨C c, 1, fun x _ ↦ by simp⟩

lemma add_const_mem {g : ℝ → ℝ} (hg : g ∈ RatClosure f I) (c : ℝ) {φ : ℝ → ℝ}
    (hφ : ∀ x ∈ I, φ x = g x + c) : φ ∈ RatClosure f I := by
  obtain ⟨P, Q, hPQ⟩ := hg
  refine ⟨P + C c * Q, Q, fun x hx ↦ ⟨(hPQ x hx).1, ?_⟩⟩
  rw [hφ x hx, (hPQ x hx).2]
  simp only [map_add, map_mul, eval_C]
  field_simp [(hPQ x hx).1]

/-- If every element of `R` has an antiderivative in `R` on the open interval `I`, then every
function whose derivative on `I` lies in `R` is itself in `R`. -/
lemma mem_of_hasDerivAt (hI : IsOpen I) (hI' : IsPreconnected I)
    (H : ∀ g ∈ RatClosure f I, ∃ G ∈ RatClosure f I, ∀ x ∈ I, HasDerivAt G (g x) x)
    {g φ : ℝ → ℝ} (hg : g ∈ RatClosure f I) (hφ : ∀ x ∈ I, HasDerivAt φ (g x) x) :
    φ ∈ RatClosure f I := by
  obtain ⟨G, hG, hGd⟩ := H g hg
  obtain ⟨c, hc⟩ := hI.exists_eq_add_of_deriv_eq hI'
    (fun x hx ↦ (hφ x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hGd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by simp only [(hφ x hx).deriv, (hGd x hx).deriv])
  exact add_const_mem hG c hc

end Closure


theorem scottish_book_109 : type_of% ScottishBook109.scottish_book_109 := by
  intro n f a b hab
  by_contra hcon
  have H : ∀ g ∈ RatClosure f (Ioo a b), ∃ G ∈ RatClosure f (Ioo a b),
      ∀ x ∈ Ioo a b, HasDerivAt G (g x) x := fun g hg ↦ by
    by_contra hne
    exact hcon ⟨g, hg, hne⟩
  have hid : (fun x : ℝ ↦ x) ∈ RatClosure f (Ioo a b) :=
    mem_of_hasDerivAt isOpen_Ioo isPreconnected_Ioo H (const_mem 1)
      (fun x _ ↦ hasDerivAt_id' x)
  have hinv : ∀ d < a, (fun x : ℝ ↦ (x - d)⁻¹) ∈ RatClosure f (Ioo a b) := by
    intro d hd
    obtain ⟨P, Q, hPQ⟩ := hid
    refine ⟨Q, P - C d * Q, fun x hx ↦ ?_⟩
    have hQx := (hPQ x hx).1
    have hxv : x = eval (fun i ↦ f i x) P / eval (fun i ↦ f i x) Q := (hPQ x hx).2
    have hxQ := (eq_div_iff hQx).1 hxv
    have hxd : x - d ≠ 0 := (sub_pos.2 (hd.trans hx.1)).ne'
    have e : eval (fun i ↦ f i x) (P - C d * Q) = (x - d) * eval (fun i ↦ f i x) Q := by
      simp only [map_sub, map_mul, eval_C]
      rw [← hxQ]
      ring
    refine ⟨by rw [e]; exact mul_ne_zero hxd hQx, ?_⟩
    rw [e]
    field_simp
  have hlog : ∀ d < a, (fun x : ℝ ↦ Real.log (x - d)) ∈ RatClosure f (Ioo a b) := fun d hd ↦
    mem_of_hasDerivAt isOpen_Ioo isPreconnected_Ioo H (hinv d hd) fun x hx ↦ by
      have := ((hasDerivAt_id' x).sub_const d).log (sub_pos.2 (hd.trans hx.1)).ne'
      simpa [one_div] using this
  set d : Fin (n + 1) → ℝ := fun k ↦ a - 1 - k with hd
  have hdanti : StrictAnti d := fun i j hij ↦ by
    simp only [hd]
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith
  have hdlt : ∀ k, d k < a := fun k ↦ by
    simp only [hd]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ (k : ℕ))]
  choose P Q hPQ using fun k ↦ hlog (d k) (hdlt k)
  have hmid : (a + b) / 2 ∈ Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨Φ, hΦ0, hΦ⟩ := EvalRelation.exists_relation P Q (fun x i ↦ f i x) (Ioo a b) ⟨_, hmid⟩
    (fun x hx k ↦ (hPQ k x hx).1)
  refine LogIndependence.not_eventually_logEval_eq_zero (n + 1) d hdanti Φ hΦ0 ((a + b) / 2)
    (fun k ↦ (hdlt k).trans hmid.1) ?_
  filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with x hx
  have e : (fun k ↦ Real.log (x - d k)) = fun k ↦
      eval (fun i ↦ f i x) (P k) / eval (fun i ↦ f i x) (Q k) := funext fun k ↦ (hPQ k x hx).2
  rw [LogIndependence.logEval, e]
  exact hΦ x hx

end Funktor.ScottishBook109
