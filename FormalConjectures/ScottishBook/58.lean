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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 58 (Ruziewicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 58 and its
  commentary (R. D. Mauldin: "Apparently, the problems posed here are still open").
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 58.
- S. Ruziewicz, *Une remarque sur les types de dimensions*, Fund. Math. 15 (1930), 95-96 (the case
  `N = 2` mentioned in the problem).
- W. D. Gillam, *Embeddability properties of countable metric spaces*, Topology Appl. 148 (2005),
  63-82, and *Computability of a topological poset*, Topology Appl. 153 (2006), 1132-1140 (the
  embeddability order of countable metric spaces: types of points, a normal form and a criterion
  for embeddability; the source of the method used in the proofs below; the papers do not treat
  Problem 58 or chains of covers).
-/

@[expose] public section

namespace ScottishBook58

/-- `A` embeds in `B` (Fréchet's dimension type of `A` is at most that of `B`). -/
def Embeds (A B : Set ℝ) : Prop := ∃ f : A → B, Topology.IsEmbedding f

/-- `A` is of lower dimension type than `B`. -/
def Lower (A B : Set ℝ) : Prop := Embeds A B ∧ ¬ Embeds B A

/-- `A` precedes `B`: `A` is of lower type than `B` and no set lies strictly between them. -/
def Precedes (A B : Set ℝ) : Prop := Lower A B ∧ ¬ ∃ E, Lower A E ∧ Lower E B

/--
(a) Are there sets of reals `A, B, C` and `A₁, …, A_N` (`N > 1`) with `A p B p C` and
`A p A₁ p A₂ p ⋯ p A_N p C`, where `p` means "precedes" for dimension types? (For `N = 2` such sets
exist, Fund. Math. 15, p. 95, as stated in the problem.)

Open according to the 1981 commentary. We state it for every `N ≥ 3`; the dimension types are those
of Fréchet (`A ≤ B` if `A` is homeomorphic to a subset of `B`).

Proved for every `N ≥ 3` in `Funktor/Open/P58/Every.lean` (`N = 3` from an explicit certificate,
`N ≥ 4` from a chain of countable scattered spaces, `Funktor/Open/P58/Tower.lean`); not reviewed by
a human. The description of the spaces follows Gillam's papers cited above, which do not settle
the problem.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.parts.a (N : ℕ) (hN : 3 ≤ N) :
    ∃ (A B C : Set ℝ) (As : Fin (N + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin (N + 1), Precedes (As i.castSucc) (As i.succ) := by
  sorry

/--
The case `N = 3` of part (a): there are sets of reals `A p B p C` and `A p A₁ p A₂ p A₃ p C`.
The sets are countable and scattered (their points have Cantor-Bendixson rank at most 3); in the
notation `C(X)` for a point to which a sequence of copies of `X` converges and `ω·X` for countably
many copies of `X`, with
`σ = C(pt)`, `w = C(ω·pt)`, `g₂ = C(ω·σ)`, `g₃ = C(w)`:
`A = ω·g₂ ⊔ ω·g₃`, `B = ω·g₂ ⊔ C(g₃)`, `C = A ⊔ C(g₃)`, and
`A₁ = A ⊔ C(ω·σ ⊔ w)`, `A₂ = A ⊔ C(ω·w)`, `A₃ = A ⊔ C(ω·w ⊔ C(σ))`.

Proved in `Funktor/Open/P58/Main.lean`; not reviewed by a human.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.three :
    ∃ (A B C : Set ℝ) (As : Fin 5 → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin 4, Precedes (As i.castSucc) (As i.succ) := by
  sorry

/--
Part (a) for `3 ≤ N ≤ 7`: there are sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C`.
The sets are countable and scattered, of the form (notation as in the previous variant, with
`Q = C(z₁)`, `P = C(z₂)`) `A = ω·Q ⊔ ω·P`, `B = ω·Q ⊔ C(P)`, `C = A ⊔ C(P)`, where
`(z₁, z₂)` is `(ω·σ, w)`, `(C(σ), ω·w)`, `(ω·w, C(σ))`, `(C(w), ω·C(σ))`, `(ω·C(σ), C(w))`
for `N = 3, 4, 5, 6, 7`; the sets `Aⱼ` are `A` with one more point, whose blocks grow with `j`.

Proved in `Funktor/Open/P58/Examples.lean` from a computable certificate
(`Funktor/Open/P58/General.lean`); not reviewed by a human.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.three_to_seven (N : ℕ) (hN : 3 ≤ N) (hN' : N ≤ 7) :
    ∃ (A B C : Set ℝ) (As : Fin (N + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin (N + 1), Precedes (As i.castSucc) (As i.succ) := by
  sorry

/--
Part (a) for `3 ≤ N ≤ 21`: there are sets of reals `A p B p C` and `A p A₁ p ⋯ p A_N p C`.
The sets are countable and scattered, of the same form as in the previous variant; for
`N ≥ 8` the first set `A₁` of the long chain is `A` with a point over a suitable space `W`.

Proved in `Funktor/Open/P58/ExamplesLarge.lean` from computable certificates
(`Funktor/Open/P58/General.lean`); not reviewed by a human.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.three_to_twenty_one (N : ℕ) (hN : 3 ≤ N) (hN' : N ≤ 21) :
    ∃ (A B C : Set ℝ) (As : Fin (N + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin (N + 1), Precedes (As i.castSucc) (As i.succ) := by
  sorry

/--
(b) Are there sets `A, B, C` and an infinite sequence `A₁, A₂, …` with `A p B p C`,
`A p A₁ p A₂ p ⋯` and `Aₙ < C` for all `n`? Open according to the 1981 commentary.

A partial negative result (not reviewed by a human): there are no such sets with `C` embeddable
in a space built from a point by cones (a point to which a sequence of copies of a space
converges), countable sums and finite sums; this class contains the sets used for part (a). In
fact there is then no sequence `A = A₀ < A₁ < A₂ < ⋯` with all `Aₙ < C`
(`Funktor.Open.P58.no_chain_of_term` in `Funktor/Open/P58/Levels.lean`). Further restrictions are
stated below: `C` cannot have finite Cantor-Bendixson rank (`variants.b_finite_rank`), and if `B`
is countable then `C` is scattered (`variants.scattered_of_countable`), so `C` cannot be a
countable set containing a copy of the rationals (`variants.b_countable_not_scattered`), and `C`
cannot be a set whose Cantor-Bendixson rank is a limit ordinal (`variants.b_limit_rank`). Finally
`C` cannot be a countable scattered set of any rank (`variants.b_scattered`), hence `C` cannot be
countable (`variants.b_countable`). The case of uncountable `C` remains open. Triples `A p B p C`
with `C` countable of infinite rank exist (`variants.triple_infinite_rank`).
-/
@[category research open, question, AMS 54]
theorem scottish_book_58.parts.b :
    ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ ∀ n, Lower (As n) C := by
  sorry

/-- The Cantor-Bendixson derivative of a set of reals: the points of the set that are limits of
other points of the set. -/
def derived (S : Set ℝ) : Set ℝ := {x | x ∈ S ∧ x ∈ closure (S \ {x})}

/--
Part (b) restricted to sets `C` of finite Cantor-Bendixson rank (some iterated derivative of `C`
is empty; such sets are countable and scattered, and the sets used for part (a) are of this kind):
there are no sets `A p B p C` and `A p A₁ p A₂ p ⋯` with `Aₙ < C` for all `n` and `C` of finite
rank.

Proved in `Funktor/Open/P58/Rank.lean` (in the stronger form: there is no sequence
`A = A₀ < A₁ < A₂ < ⋯` with all `Aₙ < C`); not reviewed by a human. The proof combines a capacity
lemma for covering steps with a normal form for the subspaces of `C`; the description of countable
spaces of finite rank by types of points and their normal form are due to Gillam (references
above), whose papers do not treat the problem. Part (b) for sets of infinite rank, in particular
for uncountable sets, remains open.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.b_finite_rank :
    ¬ ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ (∀ n, Lower (As n) C) ∧ ∃ n, derived^[n] C = ∅ := by
  sorry

/--
A restriction on the triples `A p B p C` of Problem 58 (both parts): if `B` is countable, then `C`
is scattered, that is, every nonempty subset of `C` has an isolated point. Equivalently, if `C`
contains a nonempty set without isolated points, then `B` is uncountable.

Proved in `Funktor/Open/P58/NotScattered.lean`; not reviewed by a human. The proof rests on the
classical fact that a nonempty set of reals without isolated points contains a homeomorphic copy
of every countable set of reals (the universality of the rationals among countable metric spaces,
going back to Sierpiński and Fréchet), so the result is elementary; the point of least rank above a
countable scattered set `B` is replaced by a point to which a sequence of copies of `B` converges.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.scattered_of_countable {A B C : Set ℝ} (hAB : Precedes A B)
    (hBC : Precedes B C) (hB : B.Countable) (S : Set ℝ) (hS : S ⊆ C) (hne : S.Nonempty) :
    ∃ x ∈ S, x ∉ closure (S \ {x}) := by
  sorry

/--
Part (b) restricted to countable sets `C` which are not scattered (`C` contains a nonempty set
without isolated points; such a `C` contains a homeomorphic copy of the rationals): there are no
sets `A p B p C` and `A p A₁ p A₂ p ⋯` with `Aₙ < C` for all `n` and such a `C`. In fact no set
precedes a countable set which is not scattered.

Proved in `Funktor/Open/P58/NotScattered.lean` (a consequence of the previous variant); not
reviewed by a human. Together with `scottish_book_58.variants.b_finite_rank` this leaves, among
countable sets `C`, the scattered sets of infinite Cantor-Bendixson rank.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.b_countable_not_scattered :
    ¬ ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ (∀ n, Lower (As n) C) ∧ C.Countable ∧
      ∃ S ⊆ C, S.Nonempty ∧ ∀ x ∈ S, x ∈ closure (S \ {x}) := by
  sorry

/--
A restriction on the pairs `B p C` of Problem 58 (both parts): no set precedes a set `C` whose
Cantor-Bendixson rank is a limit ordinal. Here the rank of `C` is the least ordinal `o` such that
the `o`-th derivative of `C` is empty (`CantorBendixson.iteratedDerivedSet C a` is the transfinite
iteration of the operation `derived` above: at successor steps the points of the set which are
limits of other points of the set, at limit steps the intersection). A set of reals with an empty
derivative is countable and scattered; its rank is a limit ordinal exactly when it is nonempty and
has no point of highest rank. Such sets exist (`Funktor.Open.P58.exists_limit_rank`: a set of
rank `ω`).

Proved in `Funktor/Open/P58/LimitRank.lean`; not reviewed by a human. The proof is elementary
(transfinite induction): a set whose `a`-th derivative is empty embeds in every neighbourhood of
every point of the `(2 · a)`-th derivative of any metric space
(`Funktor.Open.P58.absorb`). Hence a set `B` below `C` either has the same rank as `C`, and then
`C` embeds in `B`, or has smaller rank, and then a point to which a sequence of copies of `B`
converges lies strictly between `B` and `C`. The order of countable metric spaces under
embeddability, including the fact that all spaces of a given limit rank are mutually embeddable,
is described in Gillam's papers cited above.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.not_precedes_limit_rank {B C : Set ℝ}
    {o : Ordinal.{0}} (ho : Order.IsSuccLimit o)
    (hCo : CantorBendixson.iteratedDerivedSet C o = ∅)
    (hCa : ∀ a < o, (CantorBendixson.iteratedDerivedSet C a).Nonempty) : ¬ Precedes B C := by
  sorry

/--
Part (b) restricted to sets `C` whose Cantor-Bendixson rank is a limit ordinal (see the previous
variant): there are no sets `A p B p C` and `A p A₁ p A₂ p ⋯` with `Aₙ < C` for all `n` and such
a `C`.

Proved in `Funktor/Open/P58/LimitRank.lean` (a consequence of the previous variant); not reviewed
by a human. Together with `scottish_book_58.variants.b_finite_rank` and
`scottish_book_58.variants.b_countable_not_scattered` this leaves, among countable sets `C`, the
scattered sets whose rank is an infinite successor ordinal.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.b_limit_rank :
    ¬ ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ (∀ n, Lower (As n) C) ∧
      ∃ o : Ordinal.{0}, Order.IsSuccLimit o ∧ CantorBendixson.iteratedDerivedSet C o = ∅ ∧
        ∀ a < o, (CantorBendixson.iteratedDerivedSet C a).Nonempty := by
  sorry

/--
Part (b) restricted to sets `C` with an empty Cantor-Bendixson derivative of some (transfinite)
order, that is, to countable scattered sets `C`: there are no sets `A p B p C` and
`A p A₁ p A₂ p ⋯` with `Aₙ < C` for all `n` and such a `C`. This contains
`scottish_book_58.variants.b_finite_rank` and `scottish_book_58.variants.b_limit_rank`; the new
case is that of rank `o + n` with `o` an infinite limit ordinal and `n ≥ 1`.

Proved in `Funktor/Open/P58/CountableB.lean` (in the stronger form: there is no sequence
`A = A₀ < A₁ < A₂ < ⋯` with all `Aₙ < C`, `Funktor.Open.P58.no_chain_scattered`); not reviewed by a
human. The proof repeats the argument for finite rank with the point replaced by the spaces that
have an empty derivative of order below `o` (`Funktor/Open/P58/ModSmall.lean`,
`GoodFlat.lean`, `SmallRank.lean`, `FlatSum.lean`). The order of countable metric spaces under
embeddability is described in Gillam's papers cited above (the structure of the spaces of rank
`o + n` reduces there to that of the spaces of rank `n`); those papers do not treat Problem 58, and
the proof here does not use their structure theorem.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.b_scattered :
    ¬ ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ (∀ n, Lower (As n) C) ∧
      ∃ o : Ordinal.{0}, CantorBendixson.iteratedDerivedSet C o = ∅ := by
  sorry

/--
Part (b) restricted to countable sets `C`: there are no sets `A p B p C` and `A p A₁ p A₂ p ⋯`
with `Aₙ < C` for all `n` and `C` countable. (Then `A`, `B` and all `Aₙ` are countable as well.)

Proved in `Funktor/Open/P58/CountableB.lean` from the previous variant (scattered `C`) and from
`scottish_book_58.variants.b_countable_not_scattered`; not reviewed by a human. Part (b) for
uncountable `C` remains open.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.b_countable :
    ¬ ∃ (A B C : Set ℝ) (As : ℕ → Set ℝ), Precedes A B ∧ Precedes B C ∧ As 0 = A ∧
      (∀ n, Precedes (As n) (As (n + 1))) ∧ (∀ n, Lower (As n) C) ∧ C.Countable := by
  sorry

/--
The hypotheses of the variants above on countable sets can be satisfied in infinite rank: there
are sets of reals `A p B p C` such that the `ω`-th Cantor-Bendixson derivative of `C` is nonempty
and the `(ω + 1)`-th is empty (so `C` is countable and scattered, of rank `ω + 1`). For finite rank
the sets of part (a) are such triples.

Proved in `Funktor/Open/P58/InfiniteRank.lean`; not reviewed by a human. There `A` is a set of
rank `ω` (a disjoint sum of the iterated cones over a point), `B` is a point to which a sequence
of pieces of `A` of increasing rank converges, and `C` is the disjoint sum of `B` and `A`. The
same construction works over every set `A` whose rank is a limit ordinal
(`Funktor.Open.P58.exists_triple_of_rankExactly`). By `scottish_book_58.variants.b_scattered`
there is no sequence `A p A₁ p A₂ p ⋯` below such a `C`; in this example there are not even sets
`A < A₁ < A₂ < C`.
-/
@[category research solved, AMS 54]
theorem scottish_book_58.variants.triple_infinite_rank :
    ∃ A B C : Set ℝ, Precedes A B ∧ Precedes B C ∧
      (CantorBendixson.iteratedDerivedSet C Ordinal.omega0.{0}).Nonempty ∧
      CantorBendixson.iteratedDerivedSet C (Ordinal.omega0.{0} + 1) = ∅ := by
  sorry

end ScottishBook58
