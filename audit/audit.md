# Audit of the Scottish Book formalization

Generated 2026-11-26 13:46 by `scripts/scottish_book_audit.py` (do not edit by hand). Branch `moonshot`, commit `c2f0d56f`.

Method: Lean imports every module in `FormalConjectures/ScottishBook/`, `Funktor/` and our files in `FormalConjecturesForMathlib/`, and computes `Lean.collectAxioms` (as `#print axioms`) for every theorem. A statement counts as proved when `Funktor/` contains a theorem whose type is identical to the statement's type (syntactic equality of the elaborated expressions, stronger than `rfl`), without `sorryAx` and with only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`), and the statement's type does not contain `sorry`.

## Summary

| Measure | Value |
|---|---|
| Entries with a Lean statement | 188 / 198 (1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 10.1, 11, 12, 13, 14, 15, 15.1, 16, 17, 17.1, 18, 19, 20, 20.1, 21, 22, 23, 24, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 52, 53, 54, 55, 56, 57, 58, 59, 60, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 79, 80, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134, 135, 136, 137, 138, 139, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153, 154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 176, 178, 179, 180, 181, 183, 184, 185, 186, 187, 188, 188.1, 189, 191, 192, 193) |
| Statements (main + variants) | 486 |
|   of which variants independent of ZFC (neither provable nor refutable, not counted as awaiting a proof) | 5 (scottish_book_13.variants.automorphisms, scottish_book_132.variants.unconditional, scottish_book_168.variants.unconditional, scottish_book_40.variants.unconditional, scottish_book_99.variants.unconditional) |
| Auxiliary theorems in statement files (projections, generated, `test`, `API`), not counted | 126 |
| Main statements: research solved / research open | 177 / 19 |
| Statements with `sorry` in the type (e.g. `answer(sorry)`) | 0 |
| Statements proved (type = statement, no `sorry`) | 394 (main: 142) |
| Main statements proved only in a literal or restricted reading (trivial, false as printed, textbook) | 13 (scottish_book_10, scottish_book_103, scottish_book_13, scottish_book_141, scottish_book_17, scottish_book_171, scottish_book_178, scottish_book_31, scottish_book_32, scottish_book_39, scottish_book_7, scottish_book_77.parts.a, scottish_book_86) |
| Theorems in `Funktor/` | 4546 |
| Library theorems (our files in `FormalConjecturesForMathlib/`), clean / all | 3843 / 3843 |
| `Funktor/` + library: theorems without `sorry`, standard axioms only | 8389 |
|   `Funktor/` without `sorry`, standard axioms only | 4546 |
|   `Funktor/` with `sorryAx` | 0 |
|   `Funktor/` with non-standard axioms | 0 |
| Mazur's goose (`Funktor/Goose/`): clean / all | 149 / 149 |
| Forbidden constructs in the sources | 0 |

## Statements (`FormalConjectures/ScottishBook/`)

| No. | Theorem | Category | `sorry` in type | Proof (type = statement) |
|---|---|---|---|---|
| 1 | `scottish_book_1` (l. 35) | research solved | no | no |
| 2 | `scottish_book_2` (l. 44) | research open | no | no |
| 2 | `scottish_book_2.variants.countable` (l. 59) | research solved | no | no |
| 3 | `scottish_book_3` (l. 34) | research solved | no | `Funktor.ScottishBook3.scottish_book_3` |
| 4 | `scottish_book_4` (l. 48) | research solved | no | `Funktor.ScottishBook4.scottish_book_4` |
| 4 | `scottish_book_4.variants.biased` (l. 73) | research solved | no | `Funktor.ScottishBook4.scottish_book_4_biased` |
| 5 | `scottish_book_5.variants.all_sequences` (l. 59) | research solved | no | `Funktor.SB5.all_sequences` |
| 5 | `scottish_book_5` (l. 68) | research solved | no | `Funktor.SB5.bounded` |
| 5 | `scottish_book_5.variants.permanent` (l. 90) | research solved | no | `Funktor.SB5.permanent` |
| 5 | `scottish_book_5.variants.addendum_two_false` (l. 108) | research solved | no | `Funktor.SB5.addendum_two_false` |
| 6 | `scottish_book_6` (l. 48) | research solved | no | `Funktor.ScottishBook6.scottish_book_6` |
| 7 | `scottish_book_7` (l. 45) | research solved | no | `Funktor.ScottishBook7.scottish_book_7` |
| 7 | `scottish_book_7.variants.separable_classification` (l. 68) | research solved | no | no |
| 7 | `scottish_book_7.variants.not_closed` (l. 82) | research solved | no | `Funktor.ScottishBook7.scottish_book_7_variants_not_closed` |
| 8 | `scottish_book_8` (l. 42) | research solved | no | `Funktor.ScottishBook8.scottish_book_8` |
| 8 | `scottish_book_8.variants.b` (l. 65) | research solved | no | `Funktor.ScottishBook8.scottish_book_8.variants.b` |
| 8 | `scottish_book_8.variants.complex` (l. 79) | research solved | no | `Funktor.ScottishBook8.scottish_book_8.variants.complex` |
| 8 | `scottish_book_8.variants.complex_factors` (l. 93) | research solved | no | `Funktor.ScottishBook8.scottish_book_8.variants.complex_factors` |
| 9 | `scottish_book_9` (l. 36) | research solved | no | `Funktor.ScottishBook9.scottish_book_9` |
| 9 | `scottish_book_9.variants.mycielski` (l. 54) | research solved | no | `Funktor.ScottishBook9.scottish_book_9_variants_mycielski` |
| 10 | `scottish_book_10` (l. 39) | research solved | no | `Funktor.ScottishBook10.scottish_book_10` |
| 10 | `scottish_book_10.variants.iff_ulam_nonmeasurable` (l. 61) | research solved | no | `Funktor.ScottishBook10General.scottish_book_10.variants.iff_ulam_nonmeasurable` |
| 10 | `scottish_book_10.variants.card_le_continuum` (l. 75) | research solved | no | `Funktor.ScottishBook10General.scottish_book_10.variants.card_le_continuum` |
| 10.1 | `scottish_book_10_1` (l. 49) | research solved | no | `Funktor.ScottishBook10_1.scottish_book_10_1` |
| 10.1 | `scottish_book_10_1.variants.proper` (l. 79) | research solved | no | `Funktor.ScottishBook10_1.scottish_book_10_1_proper` |
| 11 | `FinAddMeasure.mk.inj` (l. 0) | (none) | no | no |
| 11 | `FinAddMeasure.mk.sizeOf_spec` (l. 0) | (none) | no | no |
| 11 | `FinAddMeasure.mk.injEq` (l. 0) | (none) | no | no |
| 11 | `FinAddMeasure.nonneg'` (l. 50) | (none) | no | no |
| 11 | `FinAddMeasure.univ'` (l. 51) | (none) | no | no |
| 11 | `FinAddMeasure.union'` (l. 52) | (none) | no | no |
| 11 | `scottish_book_11.parts.b` (l. 69) | research solved | no | `Funktor.Open.P11.part_b` |
| 11 | `scottish_book_11.variants.b_measurable` (l. 85) | research solved | no | `Funktor.Open.P11.b_measurable` |
| 11 | `scottish_book_11.parts.c` (l. 93) | research solved | no | no |
| 12 | `scottish_book_12.parts.a` (l. 63) | research solved | no | no |
| 12 | `scottish_book_12.parts.b` (l. 76) | research solved | no | no |
| 13 | `scottish_book_13` (l. 53) | research solved | no | `Funktor.ScottishBook13.scottish_book_13` |
| 13 | `scottish_book_13.variants.preimage` (l. 71) | research solved | no | `Funktor.ScottishBook13.scottish_book_13.variants.preimage` |
| 13 | `scottish_book_13.variants.automorphisms` (l. 82) | research solved | no | no |
| 13 | `scottish_book_13.variants.automorphisms_CH` (l. 95) | research solved | no | `Funktor.ScottishBook13.scottish_book_13_automorphisms_CH` |
| 14 | `IsAdmissible.lineDifferentiable` (l. 100) | (none) | no | no |
| 14 | `IsAdmissible.absolutelyContinuousOnLines` (l. 102) | (none) | no | no |
| 14 | `IsAdmissible.memLp` (l. 104) | (none) | no | no |
| 14 | `scottish_book_14` (l. 115) | research solved | no | `Funktor.ScottishBook14.scottish_book_14` |
| 14 | `scottish_book_14.variants.order_one` (l. 124) | research solved | no | `Funktor.ScottishBook14.scottish_book_14.variants.order_one` |
| 14 | `scottish_book_14.variants.one_le` (l. 131) | research solved | no | `Funktor.ScottishBook14.scottish_book_14.variants.one_le` |
| 14 | `contDiff_partialDeriv` (l. 141) | API | no | no |
| 14 | `scottish_book_14.test_hypothesis_smooth` (l. 149) | test | no | no |
| 14 | `scottish_book_14.test_hypothesis_step` (l. 166) | test | no | no |
| 14 | `scottish_book_14.test_conclusion_polynomial` (l. 172) | test | no | no |
| 15 | `scottish_book_15` (l. 64) | research solved | no | no |
| 15.1 | `scottish_book_15_1` (l. 39) | research solved | no | `Funktor.ScottishBook15_1.scottish_book_15_1` |
| 15.1 | `scottish_book_15_1.variants.not_normable` (l. 61) | research solved | no | `Funktor.ScottishBook15_1.scottish_book_15_1.variants.not_normable` |
| 15.1 | `scottish_book_15_1.variants.trivial_dual` (l. 75) | research solved | no | `Funktor.ScottishBook15_1TrivialDual.scottish_book_15_1_trivial_dual` |
| 16 | `scottish_book_16` (l. 44) | research solved | no | `Funktor.ScottishBook16.scottish_book_16` |
| 16 | `scottish_book_16.variants.countable` (l. 66) | research solved | no | `Funktor.ScottishBook16.scottish_book_16_variants_countable` |
| 16 | `scottish_book_16.variants.real_valued` (l. 88) | research solved | no | `Funktor.ScottishBook16.scottish_book_16_variants_real_valued` |
| 17 | `scottish_book_17` (l. 39) | research solved | no | `Funktor.ScottishBook17.scottish_book_17` |
| 17 | `scottish_book_17.variants.iff` (l. 68) | research solved | no | `Funktor.ScottishBook17.scottish_book_17.variants.iff` |
| 17.1 | `scottish_book_17_1` (l. 40) | research solved | no | `Funktor.ScottishBook17_1.scottish_book_17_1` |
| 17.1 | `scottish_book_17_1.variants.local` (l. 57) | research solved | no | `Funktor.ScottishBook17_1.scottish_book_17_1.variants.local` |
| 17.1 | `scottish_book_17_1.variants.isolated` (l. 68) | research solved | no | `Funktor.ScottishBook17_1.scottish_book_17_1.variants.isolated` |
| 18 | `IsWire.contDiff` (l. 81) | (none) | no | no |
| 18 | `IsWire.periodic` (l. 82) | (none) | no | no |
| 18 | `IsWire.deriv_ne_zero` (l. 83) | (none) | no | no |
| 18 | `IsWire.injOn` (l. 84) | (none) | no | no |
| 18 | `scottish_book_18` (l. 97) | research open | no | no |
| 18 | `scottish_book_18.variants.exists` (l. 106) | research solved | no | no |
| 18 | `scottish_book_18.variants.generic` (l. 116) | research solved | no | no |
| 18 | `not_isKnotted_unitCircle` (l. 131) | test | no | no |
| 18 | `IsKnotted.image` (l. 136) | test | no | no |
| 18 | `isKnotted_of_image` (l. 144) | test | no | no |
| 18 | `isWire_circleParam` (l. 154) | test | no | no |
| 19 | `scottish_book_19` (l. 51) | research solved | no | no |
| 20 | `scottish_book_20` (l. 44) | research solved | no | `Funktor.ScottishBook20.scottish_book_20` |
| 20 | `scottish_book_20.variants.injective` (l. 62) | research solved | no | `Funktor.ScottishBook20.scottish_book_20_injective` |
| 20 | `scottish_book_20.variants.pointwise` (l. 73) | research solved | no | no |
| 20.1 | `scottish_book_20_1` (l. 50) | research solved | no | `Funktor.Open.P20_1.main` |
| 20.1 | `scottish_book_20_1.variants.bounded` (l. 70) | research solved | no | `Funktor.Open.P20_1.bounded` |
| 20.1 | `scottish_book_20_1.variants.lower_bound` (l. 77) | research solved | no | `Funktor.Open.P20_1.lower_bound` |
| 20.1 | `scottish_book_20_1.variants.one` (l. 85) | research solved | no | `Funktor.Open.P20_1.k_one` |
| 20.1 | `scottish_book_20_1.variants.two` (l. 91) | research solved | no | `Funktor.Open.P20_1.k_two` |
| 20.1 | `scottish_book_20_1.variants.real` (l. 99) | research solved | no | `Funktor.Open.P20_1.real` |
| 20.1 | `scottish_book_20_1.variants.real_lower_bound` (l. 109) | research solved | no | `Funktor.Open.P20_1.real_lower_bound` |
| 20.1 | `scottish_book_20_1.variants.real_one` (l. 117) | research solved | no | `Funktor.Open.P20_1.real_one` |
| 20.1 | `scottish_book_20_1.variants.real_two` (l. 123) | research solved | no | `Funktor.Open.P20_1.real_two` |
| 21 | `scottish_book_21` (l. 43) | research solved | no | no |
| 22 | `BorelWrt.brecOn` (l. 0) | (none) | no | no |
| 22 | `scottish_book_22` (l. 45) | research solved | no | `Funktor.Open.P22.main` |
| 22 | `scottish_book_22.variants.symmetric` (l. 59) | research open | no | no |
| 22 | `scottish_book_22.variants.symmetric_implies_rectangles` (l. 69) | research solved | no | `Funktor.Open.P22.symmetric_implies_rectangles` |
| 22 | `scottish_book_22.variants.rectangles_implies_symmetric` (l. 87) | research solved | no | `Funktor.Open.P22.rectangles_implies_symmetric` |
| 22 | `scottish_book_22.variants.symmetric_iff_rectangles` (l. 103) | research solved | no | `Funktor.Open.P22.symmetric_iff_rectangles` |
| 23 | `scottish_book_23.parts.a` (l. 64) | research solved | no | `Funktor.Open.P23.main` |
| 24 | `scottish_book_24` (l. 36) | research solved | no | `Funktor.ScottishBook24.scottish_book_24` |
| 26 | `scottish_book_26` (l. 49) | research solved | no | `Funktor.ScottishBook26.scottish_book_26` |
| 26 | `scottish_book_26.variants.locally_convex` (l. 69) | research solved | no | `Funktor.ScottishBook26.scottish_book_26.variants.locally_convex` |
| 26 | `scottish_book_26.variants.normed` (l. 83) | textbook | no | `Funktor.ScottishBook26.scottish_book_26.variants.normed` |
| 26 | `scottish_book_26.variants.locally_bounded` (l. 93) | textbook | no | `Funktor.ScottishBook26.scottish_book_26.variants.locally_bounded` |
| 26 | `scottish_book_26.variants.montel` (l. 105) | research solved | no | `Funktor.ScottishBook26.scottish_book_26.variants.montel` |
| 27 | `scottish_book_27` (l. 41) | research solved | no | no |
| 28 | `scottish_book_28` (l. 46) | research solved | no | `Funktor.ScottishBook28.scottish_book_28` |
| 28 | `scottish_book_28.variants.classification` (l. 64) | research solved | no | `Funktor.ScottishBook28.scottish_book_28.variants.classification` |
| 28 | `scottish_book_28.variants.empty_example` (l. 73) | test | no | `Funktor.ScottishBook28.scottish_book_28.variants.empty_example` |
| 28 | `scottish_book_28.variants.progression_realized` (l. 79) | research solved | no | `Funktor.ScottishBook28.scottish_book_28.variants.progression_realized` |
| 28 | `scottish_book_28.variants.bounded` (l. 87) | research solved | no | `Funktor.ScottishBook28.scottish_book_28.variants.bounded` |
| 29 | `scottish_book_29` (l. 56) | research solved | no | no |
| 29 | `scottish_book_29.variants.circle` (l. 75) | research solved | no | `Funktor.ScottishBook29Circle.scottish_book_29_circle` |
| 30 | `scottish_book_30.variants.symmetric_six` (l. 58) | research solved | no | `Funktor.ScottishBook30.scottish_book_30.variants.symmetric_six` |
| 30 | `scottish_book_30.variants.gl_two` (l. 73) | research solved | no | `Funktor.ScottishBook30.scottish_book_30.variants.gl_two` |
| 30 | `scottish_book_30.variants.abelian` (l. 90) | research solved | no | `Funktor.ScottishBook30.scottish_book_30.variants.abelian` |
| 31 | `scottish_book_31` (l. 34) | research solved | no | `Funktor.ScottishBook31.scottish_book_31` |
| 31 | `scottish_book_31.variants.perfect` (l. 51) | research solved | no | `Funktor.ScottishBook31.scottish_book_31.variants.perfect` |
| 31 | `scottish_book_31.variants.connected` (l. 66) | research solved | no | `Funktor.Open.P31.connected` |
| 31 | `scottish_book_31.variants.simple` (l. 83) | research solved | no | `Funktor.Open.P31.simple` |
| 32 | `scottish_book_32` (l. 44) | research solved | no | `Funktor.ScottishBook32.scottish_book_32` |
| 32 | `scottish_book_32.variants.dense` (l. 60) | research solved | no | no |
| 32 | `scottish_book_32.variants.circle` (l. 73) | textbook | no | `Funktor.ScottishBook32.scottish_book_32.variants.circle` |
| 32 | `scottish_book_32.variants.finite` (l. 83) | textbook | no | `Funktor.ScottishBook32.scottish_book_32.variants.finite` |
| 32 | `scottish_book_32.variants.unit_quaternions` (l. 91) | research solved | no | no |
| 33 | `scottish_book_33` (l. 45) | research solved | no | `Funktor.ScottishBook33.scottish_book_33` |
| 33 | `scottish_book_33.variants.injective` (l. 65) | research solved | no | `Funktor.ScottishBook33.scottish_book_33.variants.injective` |
| 34 | `scottish_book_34` (l. 38) | research solved | no | no |
| 35 | `scottish_book_35` (l. 45) | research solved | no | `Funktor.ScottishBook35.scottish_book_35` |
| 36 | `scottish_book_36` (l. 45) | research solved | no | `Funktor.ScottishBook36.scottish_book_36` |
| 36 | `scottish_book_36.variants.complex` (l. 62) | research solved | no | `Funktor.ScottishBook36.scottish_book_36_complex` |
| 36 | `scottish_book_36.variants.finite_dimensional` (l. 69) | textbook | no | `Funktor.ScottishBook36.scottish_book_36_finite_dimensional` |
| 37 | `scottish_book_37.parts.a` (l. 54) | research solved | no | `Funktor.Open.P37.part_a` |
| 37 | `scottish_book_37.parts.b` (l. 74) | research solved | no | `Funktor.Open.P37.main` |
| 38 | `scottish_book_38` (l. 53) | research solved | no | `Funktor.ScottishBook38.scottish_book_38` |
| 39 | `scottish_book_39` (l. 40) | research solved | no | `Funktor.ScottishBook39.scottish_book_39` |
| 39 | `scottish_book_39.variants.continuous` (l. 60) | research solved | no | `Funktor.ScottishBook39.scottish_book_39.variants.continuous` |
| 39 | `scottish_book_39.variants.nontrivial` (l. 66) | research solved | no | `Funktor.ScottishBook39.scottish_book_39.variants.nontrivial` |
| 39 | `scottish_book_39.variants.of_ringHom` (l. 73) | research solved | no | `Funktor.ScottishBook39.scottish_book_39.variants.of_ringHom` |
| 39 | `scottish_book_39.variants.nonarchimedean` (l. 83) | textbook | no | `Funktor.ScottishBook39.scottish_book_39.variants.nonarchimedean` |
| 40 | `scottish_book_40` (l. 65) | research solved | no | `Funktor.ScottishBook40.scottish_book_40` |
| 40 | `scottish_book_40.variants.unconditional` (l. 92) | research solved | no | no |
| 40 | `scottish_book_40.variants.diffuse` (l. 106) | research solved | no | `Funktor.ScottishBook40.scottish_book_40.variants.diffuse` |
| 40 | `scottish_book_40.variants.of_nullMeasurableSet` (l. 119) | research solved | no | `Funktor.ScottishBook40.scottish_book_40.variants.of_nullMeasurableSet` |
| 40 | `volume_isometry_invariant` (l. 129) | test | no | no |
| 40 | `isProjective_Ioo` (l. 136) | test | no | no |
| 40 | `isProjective_of_measurableSet` (l. 141) | test | no | no |
| 40 | `continuum_eq_aleph_one` (l. 149) | test | no | no |
| 41 | `scottish_book_41` (l. 43) | research solved | no | `Funktor.ScottishBook41.scottish_book_41` |
| 41 | `scottish_book_41.variants.finite_dimensional` (l. 64) | research solved | no | `Funktor.ScottishBook41.scottish_book_41.variants.finite_dimensional` |
| 41 | `scottish_book_41.variants.k_dimensional` (l. 71) | research solved | no | `Funktor.ScottishBook41.scottish_book_41.variants.k_dimensional` |
| 42 | `scottish_book_42` (l. 45) | research solved | no | `Funktor.ScottishBook42.scottish_book_42` |
| 42 | `scottish_book_42.variants.mazur` (l. 68) | research solved | no | `Funktor.ScottishBook42.scottish_book_42_mazur` |
| 43 | `scottish_book_43` (l. 73) | research solved | no | `Funktor.ScottishBook43.scottish_book_43` |
| 43 | `scottish_book_43.variants.complete_metric` (l. 88) | research solved | no | `Funktor.ScottishBook43.scottish_book_43.variants.complete_metric` |
| 44 | `scottish_book_44` (l. 52) | research solved | no | `Funktor.ScottishBook44.scottish_book_44` |
| 44 | `scottish_book_44.variants.exactly_two` (l. 68) | research solved | no | `Funktor.ScottishBook44.scottish_book_44.variants.exactly_two` |
| 44 | `scottish_book_44.variants.exactly_two_iff` (l. 75) | research solved | no | `Funktor.ScottishBook44.scottish_book_44.variants.exactly_two_iff` |
| 45 | `scottish_book_45` (l. 39) | research solved | no | `Funktor.Open.P45.prod_continuous`, `Funktor.Open.P45.main` |
| 45 | `scottish_book_45.variants.n_eq_one` (l. 62) | research solved | no | `Funktor.Open.P45.hom_continuous`, `Funktor.Open.P45.n_eq_one` |
| 45 | `scottish_book_45.variants.baire_property` (l. 68) | research solved | no | `Funktor.Open.P45.baire_property` |
| 45 | `scottish_book_45.variants.n_eq_two` (l. 77) | research solved | no | `Funktor.Open.P45.two_continuous`, `Funktor.Open.P45.n_eq_two` |
| 45 | `scottish_book_45.variants.nilpotent` (l. 86) | research solved | no | `Funktor.Open.P45.nilpotent`, `Funktor.Open.P45.nilpotent_of_nilpotent_by_countable` |
| 45 | `scottish_book_45.variants.n_eq_two_borel` (l. 102) | research solved | no | `Funktor.Open.P45.n_eq_two_borel'`, `Funktor.Open.P45.n_eq_two_borel` |
| 45 | `scottish_book_45.variants.nilpotent_borel` (l. 116) | research solved | no | `Funktor.Open.P45.nilpotent_borel'`, `Funktor.Open.P45.nilpotent_borel` |
| 45 | `scottish_book_45.variants.n_eq_two_baire_restricted` (l. 129) | research solved | no | `Funktor.Open.P45.n_eq_two_baire_restricted` |
| 45 | `scottish_book_45.variants.nilpotent_baire_restricted` (l. 151) | research solved | no | `Funktor.Open.P45.nilpotent_baire_restricted` |
| 45 | `scottish_book_45.variants.n_eq_two_baire_continuum` (l. 165) | research solved | no | `Funktor.Open.P45.n_eq_two_baire_continuum` |
| 45 | `scottish_book_45.variants.nilpotent_baire_continuum` (l. 184) | research solved | no | `Funktor.Open.P45.nilpotent_baire_continuum` |
| 45 | `scottish_book_45.variants.three_baire_restricted` (l. 196) | research solved | no | `Funktor.Open.P45.three_baire_restricted` |
| 45 | `scottish_book_45.variants.three_borel` (l. 220) | research solved | no | `Funktor.Open.P45.three_borel` |
| 45 | `scottish_book_45.variants.three_baire_continuum` (l. 232) | research solved | no | `Funktor.Open.P45.three_baire_continuum` |
| 45 | `scottish_book_45.variants.nilpotent_by_countable` (l. 245) | research solved | no | `Funktor.Open.P45.nilpotent_by_countable` |
| 45 | `scottish_book_45.variants.nilpotent_by_countable_borel` (l. 264) | research solved | no | `Funktor.Open.P45.nilpotent_by_countable_borel` |
| 45 | `scottish_book_45.variants.nilpotent_by_countable_baire_restricted` (l. 277) | research solved | no | `Funktor.Open.P45.nilpotent_by_countable_baire_restricted` |
| 45 | `scottish_book_45.variants.nilpotent_by_countable_baire_continuum` (l. 292) | research solved | no | `Funktor.Open.P45.nilpotent_by_countable_baire_continuum` |
| 46 | `scottish_book_46` (l. 42) | research solved | no | `Funktor.ScottishBook46.scottish_book_46` |
| 47 | `scottish_book_47` (l. 42) | research solved | no | `Funktor.ScottishBook47.scottish_book_47` |
| 47 | `scottish_book_47.variants.four` (l. 57) | research solved | no | `Funktor.ScottishBook47Four.scottish_book_47.variants.four` |
| 48 | `scottish_book_48` (l. 40) | research solved | no | `Funktor.ScottishBook48.scottish_book_48` |
| 49 | `scottish_book_49.parts.i` (l. 48) | research solved | no | `Funktor.ScottishBook49i.scottish_book_49.parts.i` |
| 49 | `scottish_book_49.parts.ii` (l. 64) | research solved | no | `Funktor.ScottishBook49ii.scottish_book_49.parts.ii` |
| 49 | `scottish_book_49.parts.iii` (l. 82) | research solved | no | `Funktor.ScottishBook49iii.scottish_book_49.parts.iii` |
| 50 | `IsBaireFunction.brecOn` (l. 0) | (none) | no | no |
| 50 | `instBorelSpaceS` (l. 97) | (none) | no | no |
| 50 | `scottish_book_50` (l. 112) | research solved | no | no |
| 50 | `scottish_book_50.variants.not_baire_class` (l. 122) | research solved | no | no |
| 50 | `IsBaireFunction.measurable` (l. 131) | test | no | no |
| 50 | `hasIntegral_congr` (l. 140) | test | no | no |
| 50 | `const_mem_DI` (l. 160) | test | no | no |
| 50 | `increment_apply` (l. 193) | test | no | no |
| 50 | `volume_box_toReal` (l. 197) | test | no | no |
| 50 | `hasIntegral_of_hasDerivWithinAt` (l. 204) | test | no | no |
| 50 | `mk_mem_DI_of_hasDerivWithinAt` (l. 261) | test | no | no |
| 52 | `scottish_book_52` (l. 48) | research solved | no | `Funktor.ScottishBook52.scottish_book_52` |
| 52 | `scottish_book_52.variants.interior` (l. 63) | research solved | no | `Funktor.ScottishBook52.scottish_book_52.variants.interior` |
| 53 | `scottish_book_53` (l. 84) | research solved | no | `Funktor.ScottishBook53.scottish_book_53` |
| 53 | `scottish_book_53.test_const_shortArcs` (l. 94) | test | no | no |
| 53 | `scottish_book_53.test_volume_unitSquare` (l. 130) | test | no | no |
| 53 | `scottish_book_53.test_const_area` (l. 142) | test | no | no |
| 54 | `scottish_book_54` (l. 48) | research open | no | no |
| 54 | `scottish_book_54.variants.topological_vector_space` (l. 76) | research open | no | no |
| 54 | `scottish_book_54.of_topological_vector_space` (l. 91) | API | no | no |
| 54 | `scottish_book_54.variants.locally_convex` (l. 99) | research solved | no | `Funktor.ScottishBook54.scottish_book_54_locally_convex` |
| 55 | `scottish_book_55` (l. 45) | research solved | no | `Funktor.ScottishBook55.scottish_book_55` |
| 55 | `scottish_book_55.variants.system` (l. 67) | research solved | no | `Funktor.ScottishBook55.scottish_book_55_system` |
| 56 | `scottish_book_56` (l. 61) | research solved | no | `Funktor.Open.P56.counter_main` |
| 56 | `scottish_book_56.variants.infinite_dimensional` (l. 84) | research solved | no | `Funktor.Open.P56.counterexample`, `Funktor.Open.P56.infinite_dimensional` |
| 56 | `scottish_book_56.variants.infinite_dimensional_continuum` (l. 98) | research solved | no | `Funktor.Open.P56.general_counterexample` |
| 56 | `scottish_book_56.variants.separable_iff` (l. 114) | research solved | no | `Funktor.Open.P56.separable_iff` |
| 56 | `scottish_book_56.variants.infinite_dimensional_banach` (l. 124) | research solved | no | `Funktor.Open.P56.banach_counterexample` |
| 56 | `scottish_book_56.variants.iff_finite_dimensional` (l. 135) | research solved | no | `Funktor.Open.P56.iff_finite_dimensional` |
| 56 | `scottish_book_56.variants.weak` (l. 145) | research solved | no | `Funktor.Open.P56.weak_all` |
| 56 | `scottish_book_56.variants.degree_one` (l. 160) | research solved | no | `Funktor.Open.P56.main` |
| 56 | `scottish_book_56.variants.real_degree_two` (l. 168) | research solved | no | `Funktor.Open.P56.real_degree_two` |
| 56 | `scottish_book_56.variants.weak_degree_two` (l. 177) | research solved | no | `Funktor.Open.P56.weak_degree_two` |
| 56 | `scottish_book_56.variants.finite_dimensional_degree_two` (l. 185) | research solved | no | `Funktor.Open.P56.finite_dimensional_degree_two` |
| 56 | `scottish_book_56.variants.finite_dimensional` (l. 194) | research solved | no | `Funktor.Open.P56.finite_dimensional_all` |
| 56 | `scottish_book_56.variants.exists_discontinuous` (l. 202) | test | no | `Funktor.Open.P56.exists_discontinuous` |
| 57 | `IsGauge.pos` (l. 37) | (none) | no | no |
| 57 | `IsGauge.mono_right` (l. 38) | (none) | no | no |
| 57 | `IsGauge.mono_left` (l. 39) | (none) | no | no |
| 57 | `IsGauge.tendsto` (l. 40) | (none) | no | no |
| 57 | `scottish_book_57` (l. 42) | research solved | no | `Funktor.Open.P57.main` |
| 57 | `scottish_book_57.variants.hypotheses` (l. 68) | test | no | `Funktor.Open.P57.hypotheses` |
| 58 | `scottish_book_58.parts.a` (l. 49) | research solved | no | `Funktor.Open.P58.part_a` |
| 58 | `scottish_book_58.variants.three` (l. 68) | research solved | no | `Funktor.Open.P58.main` |
| 58 | `scottish_book_58.variants.three_to_seven` (l. 85) | research solved | no | `Funktor.Open.P58.three_to_seven` |
| 58 | `scottish_book_58.variants.three_to_twenty_one` (l. 101) | research solved | no | `Funktor.Open.P58.three_to_twenty_one` |
| 58 | `scottish_book_58.parts.b` (l. 115) | research open | no | no |
| 58 | `scottish_book_58.variants.b_finite_rank` (l. 142) | research solved | no | `Funktor.Open.P58.b_finite_rank` |
| 58 | `scottish_book_58.variants.scattered_of_countable` (l. 161) | research solved | no | `Funktor.Open.P58.scattered_of_countable` |
| 58 | `scottish_book_58.variants.b_countable_not_scattered` (l. 178) | research solved | no | `Funktor.Open.P58.b_countable_not_scattered` |
| 58 | `scottish_book_58.variants.not_precedes_limit_rank` (l. 195) | research solved | no | `Funktor.Open.P58.not_precedes_of_limit_rank`, `Funktor.Open.P58.not_precedes_limit_rank` |
| 58 | `scottish_book_58.variants.b_limit_rank` (l. 221) | research solved | no | `Funktor.Open.P58.b_limit_rank` |
| 58 | `scottish_book_58.variants.b_scattered` (l. 239) | research solved | no | `Funktor.Open.P58.b_scattered` |
| 58 | `scottish_book_58.variants.b_countable` (l. 262) | research solved | no | `Funktor.Open.P58.b_countable` |
| 58 | `scottish_book_58.variants.triple_infinite_rank` (l. 276) | research solved | no | `Funktor.Open.P58.exists_triple_infinite_rank`, `Funktor.Open.P58.triple_infinite_rank` |
| 59 | `scottish_book_59` (l. 52) | research solved | no | `Funktor.SquaredSquare.scottish_book_59` |
| 59 | `scottish_book_59.variants.minimal` (l. 61) | research solved | no | no |
| 59 | `scottish_book_59.variants.rectangle` (l. 76) | research solved | no | `Funktor.SquaredSquare.scottish_book_59_rectangle` |
| 60 | `scottish_book_60` (l. 43) | research open | no | no |
| 62 | `scottish_book_62` (l. 33) | research solved | no | `Funktor.ScottishBook62.scottish_book_62` |
| 62 | `scottish_book_62.variants.fg` (l. 48) | textbook | no | `Funktor.ScottishBook62.scottish_book_62_fg` |
| 62 | `scottish_book_62.variants.coHopfian` (l. 58) | textbook | no | `Funktor.ScottishBook62.scottish_book_62_coHopfian` |
| 63 | `scottish_book_63` (l. 42) | research solved | no | `Funktor.ScottishBook63.scottish_book_63` |
| 63 | `scottish_book_63.variants.abelian` (l. 55) | research solved | no | `Funktor.ScottishBook63.scottish_book_63_abelian` |
| 64 | `scottish_book_64` (l. 44) | research solved | no | `Funktor.ScottishBook64.scottish_book_64` |
| 64 | `scottish_book_64.variants.eidelheit` (l. 60) | research solved | no | `Funktor.ScottishBook64.scottish_book_64_eidelheit` |
| 64 | `scottish_book_64.variants.strict` (l. 71) | textbook | no | `Funktor.ScottishBook64.scottish_book_64_strict` |
| 65 | `scottish_book_65` (l. 35) | research solved | no | `Funktor.ScottishBook65.scottish_book_65` |
| 65 | `scottish_book_65.variants.symmetric_hull` (l. 52) | research solved | no | `Funktor.ScottishBook65.scottish_book_65_symmetric_hull` |
| 65 | `scottish_book_65.variants.closed` (l. 60) | research solved | no | `Funktor.ScottishBook65.scottish_book_65_closed` |
| 65 | `scottish_book_65.variants.finiteDimensional` (l. 68) | textbook | no | `Funktor.ScottishBook65.scottish_book_65_finiteDimensional` |
| 66 | `scottish_book_66` (l. 45) | research solved | no | `Funktor.ScottishBook66.scottish_book_66` |
| 67 | `scottish_book_67.parts.one` (l. 65) | research solved | no | `Funktor.ScottishBook67General.scottish_book_67_parts_one` |
| 67 | `scottish_book_67.parts.two` (l. 81) | research solved | no | `Funktor.ScottishBook67General.scottish_book_67_parts_two` |
| 67 | `scottish_book_67.variants.nat_one` (l. 87) | research solved | no | `Funktor.ScottishBook67.nat_one` |
| 67 | `scottish_book_67.variants.nat_two` (l. 94) | research solved | no | `Funktor.ScottishBook67.nat_two` |
| 68 | `scottish_book_68` (l. 35) | research solved | no | no |
| 69 | `scottish_book_69` (l. 46) | research solved | no | `Funktor.ScottishBook69.scottish_book_69` |
| 70 | `scottish_book_70` (l. 105) | research solved | no | `Funktor.Open.P70.main` |
| 70 | `scottish_book_70.variants.unit_constants` (l. 121) | research solved | no | `Funktor.Open.P70.unit_constants` |
| 70 | `dxAtZero_X_mul_X` (l. 129) | test | no | no |
| 70 | `ulamConditions_x_mul_t` (l. 135) | test | no | no |
| 71 | `scottish_book_71` (l. 62) | research open | no | no |
| 71 | `scottish_book_71.variants.same_density` (l. 80) | research solved | no | `Funktor.Open.P71.same_density` |
| 71 | `scottish_book_71.variants.levy_group` (l. 89) | research solved | no | `Funktor.Open.P71.levy_group` |
| 71 | `scottish_book_71.variants.not_group` (l. 99) | research solved | no | `Funktor.Open.P71.not_group` |
| 71 | `scottish_book_71.variants.coquet` (l. 110) | research solved | no | `Funktor.Open.P71.coquet` |
| 71 | `scottish_book_71.variants.coquet_converse` (l. 120) | research open | no | `Funktor.Open.P71.coquet_converse` |
| 72 | `scottish_book_72` (l. 41) | research solved | no | `Funktor.Open.P72.main` |
| 72 | `scottish_book_72.variants.real` (l. 61) | test | no | `Funktor.Open.P72.real` |
| 73 | `scottish_book_73` (l. 45) | research solved | no | `Funktor.ScottishBook73.scottish_book_73` |
| 73 | `scottish_book_73.variants.normed` (l. 69) | research solved | no | `Funktor.ScottishBook73.scottish_book_73_normed` |
| 74 | `scottish_book_74` (l. 35) | research solved | no | `Funktor.ScottishBook74.scottish_book_74` |
| 74 | `scottish_book_74.variants.sharp` (l. 49) | research solved | no | `Funktor.ScottishBook74.scottish_book_74_sharp` |
| 75 | `scottish_book_75` (l. 43) | research solved | no | `Funktor.ScottishBook75.scottish_book_75` |
| 75 | `scottish_book_75.variants.forall_delta` (l. 59) | research solved | no | `Funktor.ScottishBook75.scottish_book_75.variants.forall_delta` |
| 75 | `scottish_book_75.variants.banach` (l. 72) | research solved | no | `Funktor.ScottishBook75.scottish_book_75.variants.banach` |
| 75 | `scottish_book_75.variants.banach_every_alpha` (l. 84) | research solved | no | `Funktor.ScottishBook75.scottish_book_75.variants.banach_every_alpha` |
| 75 | `scottish_book_75.variants.homogeneous` (l. 96) | textbook | no | `Funktor.ScottishBook75.scottish_book_75.variants.homogeneous` |
| 76 | `scottish_book_76` (l. 61) | research solved | no | `Funktor.ScottishBook76.scottish_book_76` |
| 76 | `scottish_book_76.variants.symmetric` (l. 78) | research solved | no | no |
| 77 | `scottish_book_77.parts.a` (l. 43) | research solved | no | `Funktor.ScottishBook77.scottish_book_77.parts.a` |
| 77 | `scottish_book_77.variants.compact_metrizable` (l. 56) | research solved | no | no |
| 77 | `scottish_book_77.parts.b` (l. 69) | research solved | no | `Funktor.ScottishBook77.scottish_book_77.parts.b` |
| 77 | `scottish_book_77.variants.complete` (l. 82) | research open | no | no |
| 77 | `scottish_book_77.variants.compact` (l. 90) | research open | no | `Funktor.ScottishBook77.scottish_book_77.variants.compact` |
| 77 | `scottish_book_77.variants.finite` (l. 100) | research solved | no | `Funktor.ScottishBook77.scottish_book_77.variants.finite` |
| 77 | `scottish_book_77.parts.c` (l. 111) | research solved | no | no |
| 79 | `scottish_book_79` (l. 41) | research solved | no | `Funktor.ScottishBook79.scottish_book_79` |
| 79 | `scottish_book_79.variants.one_dimensional` (l. 62) | textbook | no | `Funktor.ScottishBook79.scottish_book_79.variants.one_dimensional` |
| 80 | `scottish_book_80.parts.a` (l. 47) | research solved | no | `Funktor.Open.P80.main` |
| 80 | `scottish_book_80.variants.compact` (l. 67) | research solved | no | `Funktor.Open.P80.compact` |
| 80 | `scottish_book_80.variants.b_literal` (l. 80) | research solved | no | `Funktor.Open.P80.b_literal` |
| 82 | `scottish_book_82.variants.countable` (l. 74) | research solved | no | `Funktor.ScottishBook82.countable` |
| 82 | `scottish_book_82.variants.not_complete` (l. 89) | research solved | no | `Funktor.ScottishBook82.not_complete` |
| 82 | `μ_univ` (l. 106) | test | no | no |
| 82 | `mutuallyIndependent_const` (l. 111) | test | no | no |
| 82 | `mutuallyIndependent_unique` (l. 121) | test | no | no |
| 83 | `scottish_book_83` (l. 36) | research solved | no | `Funktor.ScottishBook83.scottish_book_83` |
| 83 | `scottish_book_83.variants.dense_intervals` (l. 57) | textbook | no | `Funktor.ScottishBook83.scottish_book_83.variants.dense_intervals` |
| 84 | `scottish_book_84` (l. 85) | research open | no | no |
| 84 | `scottish_book_84.variants.affinely_equivalent` (l. 100) | research solved | no | no |
| 84 | `scottish_book_84.affinely_equivalent_of_projective` (l. 118) | API | no | no |
| 84 | `exists_linearIsometry_image_sphere_inter` (l. 130) | API | no | no |
| 84 | `scottish_book_84.test_hypothesis_ball` (l. 158) | test | no | no |
| 84 | `scottish_book_84.test_hypothesis_ball_affine` (l. 182) | test | no | no |
| 84 | `scottish_book_84.test_conclusion_ball` (l. 199) | test | no | no |
| 84 | `scottish_book_84.test_nontrivial` (l. 206) | test | no | no |
| 85 | `scottish_book_85.parts.a` (l. 50) | research solved | no | no |
| 85 | `scottish_book_85.parts.b` (l. 63) | research solved | no | no |
| 86 | `scottish_book_86` (l. 42) | research solved | no | `Funktor.ScottishBook86.scottish_book_86` |
| 86 | `scottish_book_86.variants.kazarian` (l. 66) | research solved | no | `Funktor.ScottishBook86.Kazarian.exists_kazarian`, `Funktor.ScottishBook86.scottish_book_86.variants.kazarian` |
| 87 | `scottish_book_87` (l. 42) | research solved | no | `Funktor.ScottishBook87.scottish_book_87` |
| 87 | `scottish_book_87.variants.lipschitz` (l. 71) | research solved | no | `Funktor.ScottishBook87.scottish_book_87_lipschitz` |
| 88 | `scottish_book_88` (l. 49) | research solved | no | `Funktor.ScottishBook88.scottish_book_88` |
| 88 | `scottish_book_88.variants.banach_remark` (l. 64) | research solved | no | `Funktor.ScottishBook88.banach_remark` |
| 89 | `scottish_book_89` (l. 47) | research solved | no | `Funktor.ScottishBook89.scottish_book_89` |
| 89 | `scottish_book_89.variants.other_spaces` (l. 68) | research solved | no | `Funktor.ScottishBook89.OtherSpaces.scottish_book_89_other_spaces` |
| 90 | `minSmoothness_three_le_infty` (l. 57) | API | no | no |
| 90 | `scottish_book_90` (l. 73) | research solved | no | no |
| 90 | `scottish_book_90.variants.free` (l. 87) | research solved | no | no |
| 90 | `scottish_book_90.variants.one_generator` (l. 102) | textbook | no | `Funktor.ScottishBook90.scottish_book_90_variants_one_generator` |
| 90 | `scottish_book_90.test_trivial` (l. 114) | test | no | no |
| 91 | `scottish_book_91` (l. 33) | research solved | no | `Funktor.Open.P91.main` |
| 91 | `scottish_book_91.variants.every_dimension` (l. 50) | research solved | no | `Funktor.Open.P91.every_dimension` |
| 92 | `scottish_book_92` (l. 44) | research solved | no | `Funktor.ScottishBook92.scottish_book_92` |
| 93 | `scottish_book_93` (l. 38) | research solved | no | `Funktor.ScottishBook93.scottish_book_93` |
| 93 | `scottish_book_93.variants.euclidean` (l. 58) | research solved | no | `Funktor.ScottishBook93.scottish_book_93.variants.euclidean` |
| 93 | `scottish_book_93.variants.attained` (l. 74) | research solved | no | `Funktor.ScottishBook93.scottish_book_93.variants.attained` |
| 94 | `scottish_book_94` (l. 68) | research solved | no | `Funktor.ScottishBook94.scottish_book_94` |
| 94 | `scottish_book_94.variants.printed_threshold` (l. 80) | research solved | no | `Funktor.ScottishBook94.scottish_book_94_variants_printed_threshold` |
| 94 | `scottish_book_94.variants.rate` (l. 91) | research solved | no | `Funktor.ScottishBook94.scottish_book_94_variants_rate` |
| 94 | `scottish_book_94.variants.at_threshold` (l. 105) | research solved | no | `Funktor.ScottishBook94.scottish_book_94_variants_at_threshold` |
| 94 | `integral_weight_cube` (l. 116) | test | no | no |
| 94 | `normalizedIntegral_of_one_le` (l. 137) | test | no | no |
| 94 | `normalizedIntegral_one` (l. 152) | test | no | no |
| 94 | `normalizedIntegral_one_one` (l. 179) | test | no | no |
| 94 | `normalizedIntegral_one_zero` (l. 189) | test | no | no |
| 95 | `scottish_book_95` (l. 33) | research solved | no | `Funktor.ScottishBook95.scottish_book_95` |
| 95 | `scottish_book_95.variants.pi` (l. 43) | textbook | no | `Funktor.ScottishBook95.scottish_book_95.variants.pi` |
| 96 | `scottish_book_96` (l. 46) | research solved | no | `Funktor.ScottishBook96.scottish_book_96` |
| 96 | `scottish_book_96.variants.hausdorff` (l. 63) | research solved | no | `Funktor.ScottishBook96.scottish_book_96_variants_hausdorff` |
| 96 | `scottish_book_96.variants.locally_compact` (l. 76) | research solved | no | `Funktor.ScottishBook96.scottish_book_96_variants_locally_compact` |
| 96 | `scottish_book_96.variants.kallman` (l. 88) | research solved | no | `Funktor.ScottishBook96.scottish_book_96_variants_kallman` |
| 97 | `scottish_book_97` (l. 43) | research open | no | no |
| 97 | `scottish_book_97.variants.dim_ge_five` (l. 58) | research solved | no | no |
| 98 | `scottish_book_98` (l. 54) | research open | no | no |
| 98 | `scottish_book_98.variants.sphere` (l. 74) | textbook | no | no |
| 98 | `scottish_book_98.test_generator` (l. 91) | test | no | no |
| 99 | `IsRectProjective.brecOn` (l. 0) | (none) | no | no |
| 99 | `scottish_book_99` (l. 53) | research solved | no | `Funktor.ScottishBook99.scottish_book_99` |
| 99 | `scottish_book_99.variants.unconditional` (l. 75) | research solved | no | no |
| 99 | `scottish_book_99.variants.projective_of_CH` (l. 106) | research solved | no | `Funktor.ScottishBook99.scottish_book_99_projective_of_CH` |
| 99 | `scottish_book_99.variants.projective` (l. 120) | research open | no | no |
| 100 | `scottish_book_100` (l. 40) | research solved | no | `Funktor.ScottishBook100.scottish_book_100` |
| 101 | `scottish_book_101` (l. 38) | research solved | no | `Funktor.ScottishBook101.scottish_book_101` |
| 101 | `scottish_book_101.variants.card` (l. 54) | textbook | no | `Funktor.ScottishBook101.scottish_book_101.variants.card` |
| 103 | `scottish_book_103` (l. 39) | research solved | no | `Funktor.ScottishBook103.scottish_book_103` |
| 103 | `scottish_book_103.variants.second_countable` (l. 58) | research solved | no | `Funktor.ScottishBook103SecondCountable.scottish_book_103_variants_second_countable` |
| 103 | `scottish_book_103.variants.compact` (l. 79) | research solved | no | `Funktor.ScottishBook103.scottish_book_103_variants_compact` |
| 104 | `IsRegularIntegrand.contDiff` (l. 116) | (none) | no | no |
| 104 | `IsRegularIntegrand.growth` (l. 117) | (none) | no | no |
| 104 | `IsRegularIntegrand.regular` (l. 119) | (none) | no | no |
| 104 | `scottish_book_104` (l. 132) | research solved | no | `Funktor.Open.P104.main` |
| 104 | `scottish_book_104.variants.c2` (l. 147) | research solved | no | `Funktor.Open.P104.main_c2` |
| 104 | `admissible_self` (l. 158) | test | no | no |
| 104 | `isRegularIntegrand_quartic` (l. 169) | test | no | no |
| 105 | `IsEllipticParametric.continuous` (l. 115) | (none) | no | no |
| 105 | `IsEllipticParametric.contDiffOn` (l. 116) | (none) | no | no |
| 105 | `IsEllipticParametric.homogeneous` (l. 117) | (none) | no | no |
| 105 | `IsEllipticParametric.coercive` (l. 118) | (none) | no | no |
| 105 | `IsEllipticParametric.elliptic` (l. 119) | (none) | no | no |
| 105 | `IsRegularBoundary.contDiff` (l. 124) | (none) | no | no |
| 105 | `IsRegularBoundary.injOn` (l. 125) | (none) | no | no |
| 105 | `IsRegularBoundary.immersion` (l. 126) | (none) | no | no |
| 105 | `scottish_book_105` (l. 133) | research open | no | no |
| 105 | `scottish_book_105.variants.autonomous` (l. 148) | research open | no | no |
| 105 | `admissible_self` (l. 162) | test | no | no |
| 105 | `isEllipticParametric_area` (l. 169) | test | no | no |
| 105 | `isRegularBoundary_flat` (l. 191) | test | no | no |
| 106 | `scottish_book_106` (l. 37) | research solved | no | `Funktor.ScottishBook106.scottish_book_106` |
| 106 | `scottish_book_106.variants.finite_dimensional` (l. 59) | research solved | no | `Funktor.ScottishBook106FiniteDim.scottish_book_106.variants.finite_dimensional` |
| 107 | `scottish_book_107` (l. 37) | research open | no | no |
| 107 | `scottish_book_107.variants.homeomorph` (l. 49) | research open | no | no |
| 108 | `scottish_book_108` (l. 35) | research solved | no | `Funktor.ScottishBook108.scottish_book_108` |
| 108 | `scottish_book_108.variants.linear` (l. 51) | research solved | no | `Funktor.ScottishBook108.scottish_book_108_linear` |
| 108 | `scottish_book_108.variants.complex` (l. 58) | research solved | no | `Funktor.ScottishBook108.scottish_book_108_complex` |
| 109 | `scottish_book_109` (l. 48) | research solved | no | `Funktor.ScottishBook109.scottish_book_109` |
| 110 | `scottish_book_110` (l. 63) | research solved | no | no |
| 110 | `scottish_book_110.variants.euclidean` (l. 77) | research solved | no | no |
| 110 | `scottish_book_110.test_K_pos` (l. 87) | test | no | no |
| 110 | `scottish_book_110.test_id` (l. 96) | test | no | no |
| 111 | `scottish_book_111` (l. 40) | research solved | no | `Funktor.ScottishBook111.scottish_book_111` |
| 111 | `scottish_book_111.variants.uncountable` (l. 54) | research solved | no | `Funktor.ScottishBook111Perm.scottish_book_111_uncountable` |
| 111 | `scottish_book_111.variants.perm` (l. 63) | research solved | no | `Funktor.ScottishBook111Perm.countablyInFG_perm`, `Funktor.ScottishBook111Perm.scottish_book_111_perm` |
| 111 | `scottish_book_111.variants.homeomorph` (l. 69) | research solved | no | `Funktor.ScottishBook111.countablyInFG_homeomorph`, `Funktor.ScottishBook111.scottish_book_111_homeomorph` |
| 112 | `scottish_book_112` (l. 38) | research solved | no | `Funktor.ScottishBook112.scottish_book_112` |
| 112 | `scottish_book_112.variants.finite` (l. 52) | research solved | no | `Funktor.ScottishBook112.scottish_book_112.variants.finite` |
| 113 | `scottish_book_113` (l. 41) | research solved | no | `Funktor.ScottishBook113.scottish_book_113` |
| 113 | `scottish_book_113.variants.literal` (l. 61) | research solved | no | `Funktor.ScottishBook113.scottish_book_113_literal` |
| 113 | `scottish_book_113.variants.no_continuity` (l. 74) | research solved | no | `Funktor.ScottishBook113.scottish_book_113_no_continuity` |
| 114 | `scottish_book_114` (l. 76) | research solved | no | no |
| 114 | `scottish_book_114.variants.calder` (l. 92) | research solved | no | no |
| 114 | `scottish_book_114.variants.circle` (l. 102) | textbook | no | `Funktor.ScottishBook114Circle.scottish_book_114.variants.circle` |
| 114 | `UniformlyHomotopic.refl` (l. 119) | test | no | no |
| 115 | `scottish_book_115` (l. 61) | research solved | no | no |
| 115 | `scottish_book_115.parts.ii` (l. 75) | research solved | no | `Funktor.Open.P115.not_parts_ii` |
| 115 | `scottish_book_115.variants.plane` (l. 91) | research solved | no | `Funktor.Open.P115.plane` |
| 115 | `scottish_book_115.variants.full_orbit` (l. 99) | research open | no | no |
| 115 | `scottish_book_115.variants.full_orbit_plane` (l. 115) | research solved | no | no |
| 115 | `scottish_book_115.variants.minimal` (l. 126) | research open | no | no |
| 115 | `scottish_book_115.variants.line` (l. 134) | research solved | no | `Funktor.ScottishBook115.scottish_book_115_line` |
| 115 | `DenseOrbit.denseFullOrbit` (l. 140) | test | no | `Funktor.ScottishBook115.denseOrbit_denseFullOrbit` |
| 116 | `scottish_book_116` (l. 63) | research solved | no | `Funktor.ScottishBook116.scottish_book_116` |
| 116 | `scottish_book_116.variants.dense` (l. 91) | research solved | no | `Funktor.ScottishBook116.scottish_book_116.variants.dense` |
| 116 | `scottish_book_116.variants.ae_pair` (l. 104) | research solved | no | `Funktor.ScottishBook116.scottish_book_116.variants.ae_pair` |
| 117 | `scottish_book_117` (l. 44) | research solved | no | `Funktor.ScottishBook117.scottish_book_117` |
| 117 | `scottish_book_117.variants.noninjective` (l. 62) | research solved | no | `Funktor.ScottishBook117.scottish_book_117_noninjective` |
| 118 | `maxDet_one` (l. 74) | test | no | no |
| 118 | `maxDet_two` (l. 78) | test | no | no |
| 118 | `scottish_book_118.variants.hadamard_bound` (l. 82) | textbook | no | `Funktor.ScottishBook118.scottish_book_118.variants.hadamard_bound` |
| 118 | `scottish_book_118.variants.clements_lindstrom` (l. 93) | research solved | no | `Funktor.ScottishBook118.scottish_book_118.variants.clements_lindstrom` |
| 118 | `scottish_book_118.variants.log_asymptotic` (l. 106) | research solved | no | `Funktor.ScottishBook118.scottish_book_118.variants.log_asymptotic` |
| 119 | `scottish_book_119` (l. 37) | research solved | no | no |
| 120 | `scottish_book_120` (l. 73) | research solved | no | no |
| 120 | `scottish_book_120.variants.modulus` (l. 86) | research solved | no | no |
| 120 | `blaschke_zero` (l. 98) | test | no | no |
| 121 | `scottish_book_121` (l. 43) | research solved | no | `Funktor.ScottishBook121.scottish_book_121` |
| 121 | `scottish_book_121.variants.log` (l. 62) | research solved | no | `Funktor.ScottishBook121.scottish_book_121.variants.log` |
| 122 | `scottish_book_122` (l. 35) | research solved | no | `Funktor.ScottishBook122.scottish_book_122` |
| 123 | `scottish_book_123` (l. 40) | research solved | no | `Funktor.ScottishBook123General.scottish_book_123` |
| 123 | `scottish_book_123.variants.three` (l. 59) | research solved | no | `Funktor.ScottishBook123.scottish_book_123.variants.three` |
| 124 | `scottish_book_124` (l. 37) | research solved | no | `Funktor.ScottishBook124.scottish_book_124` |
| 125 | `scottish_book_125` (l. 93) | research solved | no | `Funktor.Open.P125.main` |
| 125 | `conditionA_linear` (l. 113) | test | no | no |
| 125 | `linear_exists_F` (l. 131) | test | no | no |
| 126 | `scottish_book_126` (l. 40) | research solved | no | `Funktor.ScottishBook126.scottish_book_126` |
| 126 | `scottish_book_126.variants.measurable` (l. 56) | research solved | no | `Funktor.ScottishBook126.scottish_book_126_variants_measurable` |
| 126 | `scottish_book_126.variants.probability` (l. 69) | research solved | no | `Funktor.ScottishBook126.scottish_book_126_variants_probability` |
| 126 | `scottish_book_126.variants.finite_variance` (l. 82) | textbook | no | `Funktor.ScottishBook126.scottish_book_126_variants_finite_variance` |
| 127 | `scottish_book_127` (l. 35) | research solved | no | `Funktor.P127.scottish_book_127` |
| 127 | `scottish_book_127.variants.separable` (l. 49) | research solved | no | `Funktor.ScottishBook127.scottish_book_127_separable` |
| 128 | `scottish_book_128` (l. 74) | research open | no | no |
| 128 | `scottish_book_128.variants.quadratic` (l. 92) | research solved | no | no |
| 128 | `isEllipsoid_ball` (l. 104) | test | no | no |
| 128 | `not_regular_punctured_ball` (l. 109) | test | no | no |
| 129 | `IsSphereRegion.homeomorphic` (l. 54) | (none) | no | no |
| 129 | `IsSphereRegion.isOpen` (l. 55) | (none) | no | no |
| 129 | `IsSphereRegion.isBounded` (l. 56) | (none) | no | no |
| 129 | `IsSphereRegion.isConnected` (l. 57) | (none) | no | no |
| 129 | `IsSphereRegion.frontier_eq` (l. 58) | (none) | no | no |
| 129 | `scottish_book_129` (l. 74) | research open | no | no |
| 129 | `scottish_book_129.variants.similar` (l. 92) | research solved | no | no |
| 129 | `isSphereRegion_unit` (l. 106) | test | no | no |
| 129 | `isEllipsoid_unit` (l. 115) | test | no | no |
| 130 | `scottish_book_130` (l. 50) | research solved | no | `Funktor.ScottishBook130.scottish_book_130` |
| 131 | `scottish_book_131` (l. 36) | research solved | no | no |
| 132 | `scottish_book_132` (l. 42) | research solved | no | `Funktor.ScottishBook132.scottish_book_132` |
| 132 | `scottish_book_132.variants.unconditional` (l. 63) | research solved | no | no |
| 133 | `scottish_book_133` (l. 36) | research solved | no | `Funktor.P127.scottish_book_133` |
| 133 | `scottish_book_133.variants.separable` (l. 51) | research solved | no | `Funktor.ScottishBook133.scottish_book_133_separable` |
| 134 | `scottish_book_134` (l. 42) | research solved | no | `Funktor.ScottishBook134.scottish_book_134` |
| 135 | `scottish_book_135` (l. 44) | research solved | no | `Funktor.ScottishBook135.scottish_book_135` |
| 136 | `scottish_book_136` (l. 43) | research solved | no | no |
| 136 | `scottish_book_136.variants.kolmogorov` (l. 58) | research solved | no | no |
| 136 | `hasLebesgueCoveringDimensionLE_unit` (l. 68) | test | no | no |
| 136 | `not_hasLebesgueCoveringDimensionLE_unitInterval` (l. 84) | test | no | no |
| 137 | `scottish_book_137.parts.square` (l. 38) | research solved | no | `Funktor.P137.scottish_book_137_square` |
| 138 | `scottish_book_138` (l. 44) | research solved | no | `Funktor.ScottishBook138.scottish_book_138` |
| 138 | `scottish_book_138.variants.metric` (l. 61) | research solved | no | `Funktor.ScottishBook138.scottish_book_138_variants_metric` |
| 138 | `scottish_book_138.parts.b` (l. 80) | research open | no | no |
| 139 | `scottish_book_139` (l. 35) | research solved | no | `Funktor.ScottishBook139Main.scottish_book_139` |
| 139 | `scottish_book_139.variants.line` (l. 51) | research solved | no | `Funktor.ScottishBook139Line.scottish_book_139_line` |
| 139 | `scottish_book_139.variants.sequence` (l. 61) | research solved | no | `Funktor.ScottishBook139Sequence.scottish_book_139.variants.sequence` |
| 139 | `scottish_book_139.variants.compact_group` (l. 75) | research solved | no | `Funktor.ScottishBook139CompactGroup.scottish_book_139.variants.compact_group` |
| 141 | `scottish_book_141` (l. 53) | research solved | no | `Funktor.ScottishBook141.scottish_book_141` |
| 141 | `scottish_book_141.variants.not_neg` (l. 66) | research solved | no | `Funktor.ScottishBook141.scottish_book_141.variants.not_neg` |
| 141 | `scottish_book_141.variants.iff` (l. 75) | research solved | no | `Funktor.ScottishBook141.scottish_book_141.variants.iff` |
| 141 | `scottish_book_141.variants.semiconj` (l. 82) | research solved | no | `Funktor.ScottishBook141.scottish_book_141.variants.semiconj` |
| 142 | `scottish_book_142` (l. 49) | research solved | no | `Funktor.ScottishBook142.scottish_book_142` |
| 142 | `scottish_book_142.variants.into` (l. 68) | research solved | no | `Funktor.ScottishBook142.scottish_book_142_into` |
| 142 | `scottish_book_142.variants.poset` (l. 90) | research solved | no | `Funktor.ScottishBook142Poset.scottish_book_142_poset` |
| 143 | `InK.brecOn` (l. 0) | (none) | no | no |
| 143 | `scottish_book_143` (l. 46) | research solved | no | `Funktor.ScottishBook143.scottish_book_143` |
| 144 | `scottish_book_144` (l. 37) | research solved | no | `Funktor.ScottishBook144.scottish_book_144` |
| 144 | `scottish_book_144.variants.closed_ball` (l. 58) | research solved | no | `Funktor.ScottishBook144.scottish_book_144_closed_ball` |
| 144 | `scottish_book_144.variants.measurable` (l. 67) | research solved | no | `Funktor.ScottishBook144.scottish_book_144_variants_measurable` |
| 145 | `scottish_book_145` (l. 90) | research solved | no | `Funktor.ScottishBook145.scottish_book_145` |
| 145 | `isUniversallyNull_of_countable` (l. 105) | test | no | no |
| 145 | `not_isUniversallyNull_Icc` (l. 110) | test | no | no |
| 145 | `isUniversallyNull_range_charFun_empty` (l. 117) | test | no | no |
| 146 | `instIsProbabilityMeasureForallNatBoolCantorMeasure` (l. 64) | (none) | no | no |
| 146 | `scottish_book_146.variants.density` (l. 76) | research solved | no | `Funktor.ScottishBook146.density`, `Funktor.scottish_book_146_density` |
| 146 | `scottish_book_146.variants.no_rate` (l. 92) | research solved | no | `Funktor.ScottishBook146.no_rate`, `Funktor.scottish_book_146_no_rate` |
| 146 | `goodWords_univ_zero` (l. 108) | test | no | no |
| 146 | `goodWords_empty` (l. 118) | test | no | no |
| 147 | `scottish_book_147` (l. 39) | research solved | no | `Funktor.ScottishBook147.scottish_book_147` |
| 147 | `scottish_book_147.variants.first_corner` (l. 52) | research solved | no | `Funktor.ScottishBook147.scottish_book_147_variants_first_corner` |
| 147 | `scottish_book_147.variants.irrational` (l. 66) | textbook | no | `Funktor.ScottishBook147.scottish_book_147_variants_irrational` |
| 148 | `scottish_book_148` (l. 45) | research solved | no | no |
| 148 | `scottish_book_148.variants.necessary` (l. 62) | research solved | no | `Funktor.ScottishBook148.scottish_book_148_necessary` |
| 148 | `scottish_book_148.variants.plane` (l. 70) | research solved | no | `Funktor.ScottishBook148.scottish_book_148_plane` |
| 149 | `scottish_book_149` (l. 48) | research solved | no | no |
| 149 | `scottish_book_149.variants.false_as_stated` (l. 70) | research solved | no | `Funktor.P149.not_scottish_book_149`, `Funktor.ScottishBook149.scottish_book_149_false_as_stated` |
| 150 | `scottish_book_150` (l. 44) | research solved | no | no |
| 151 | `scottish_book_151` (l. 45) | research solved | no | `Funktor.ScottishBook151.scottish_book_151` |
| 151 | `scottish_book_151.variants.polynomial` (l. 67) | research solved | no | `Funktor.ScottishBook151.scottish_book_151.variants.polynomial` |
| 152 | `scottish_book_152` (l. 44) | research solved | no | `Funktor.ScottishBook152.scottish_book_152` |
| 152 | `scottish_book_152.variants.equidistributed` (l. 63) | research solved | no | `Funktor.ScottishBook152.scottish_book_152.variants.equidistributed` |
| 153 | `scottish_book_153` (l. 37) | research solved | no | `Funktor.Goose.davie_not_mazur`, `Funktor.ScottishBook153.scottish_book_153` |
| 154 | `scottish_book_154.parts.a` (l. 49) | research solved | no | `Funktor.ScottishBook154.scottish_book_154_a` |
| 154 | `scottish_book_154.parts.b` (l. 63) | research solved | no | `Funktor.ScottishBook154.scottish_book_154_b` |
| 155 | `scottish_book_155` (l. 47) | research solved | no | no |
| 155 | `scottish_book_155.variants.separable` (l. 62) | research solved | no | `Funktor.ScottishBook155Separable.scottish_book_155.variants.separable` |
| 155 | `scottish_book_155.variants.continuous_inverse` (l. 74) | research solved | no | `Funktor.ScottishBook155.scottish_book_155_continuous_inverse` |
| 156 | `scottish_book_156` (l. 116) | research open | no | no |
| 156 | `scottish_book_156.variants.everywhere_partials` (l. 126) | research open | no | no |
| 156 | `scottish_book_156.test_hypothesis_plane` (l. 137) | test | no | no |
| 156 | `scottish_book_156.test_conclusion_plane` (l. 163) | test | no | no |
| 157 | `scottish_book_157` (l. 62) | research solved | no | `Funktor.ScottishBook157.scottish_book_157` |
| 158 | `scottish_book_158` (l. 35) | research solved | no | no |
| 159 | `scottish_book_159` (l. 39) | research solved | no | `Funktor.ScottishBook159.scottish_book_159` |
| 159 | `scottish_book_159.variants.threshold` (l. 55) | research solved | no | `Funktor.ScottishBook159.scottish_book_159.variants.threshold` |
| 159 | `scottish_book_159.variants.mazur` (l. 69) | research solved | no | `Funktor.ScottishBook159.scottish_book_159.variants.mazur` |
| 159 | `scottish_book_159.variants.mazur_necessary` (l. 85) | research solved | no | `Funktor.ScottishBook159.scottish_book_159.variants.mazur_necessary` |
| 160 | `scottish_book_160.parts.i` (l. 41) | research solved | no | `Funktor.ScottishBook160Main.scottish_book_160.parts.i` |
| 160 | `scottish_book_160.variants.locallyCompact` (l. 57) | research solved | no | `Funktor.ScottishBook160.scottish_book_160.variants.locallyCompact` |
| 160 | `scottish_book_160.variants.compact` (l. 64) | research solved | no | `Funktor.ScottishBook160.scottish_book_160.variants.compact` |
| 160 | `scottish_book_160.parts.ii` (l. 71) | research solved | no | `Funktor.ScottishBook160Solenoid.scottish_book_160_parts_ii` |
| 161 | `scottish_book_161` (l. 54) | research solved | no | `Funktor.ScottishBook161.scottish_book_161` |
| 161 | `scottish_book_161.variants.largeGaps` (l. 71) | research solved | no | `Funktor.ScottishBook161.scottish_book_161_largeGaps` |
| 161 | `scottish_book_161.variants.kac` (l. 79) | research solved | no | `Funktor.ScottishBook161.scottish_book_161_kac` |
| 161 | `scottish_book_161.variants.example` (l. 88) | research solved | no | `Funktor.ScottishBook161.scottish_book_161_example` |
| 162 | `scottish_book_162` (l. 38) | research solved | no | `Funktor.ScottishBook162.scottish_book_162` |
| 162 | `scottish_book_162.variants.limsup` (l. 61) | research solved | no | `Funktor.ScottishBook162.scottish_book_162_limsup` |
| 162 | `scottish_book_162.variants.banach` (l. 73) | research solved | no | `Funktor.ScottishBook162.scottish_book_162_banach` |
| 162 | `scottish_book_162.variants.banach_lebesgue` (l. 92) | research solved | no | `Funktor.ScottishBook162.scottish_book_162_banach_lebesgue` |
| 162 | `scottish_book_162.variants.general` (l. 106) | research open | no | no |
| 163 | `scottish_book_163` (l. 54) | research solved | no | no |
| 163 | `scottish_book_163.variants.necessary` (l. 69) | research solved | no | `Funktor.ScottishBook163.scottish_book_163.variants.necessary` |
| 164 | `ReachIn.brecOn` (l. 0) | (none) | no | no |
| 164 | `scottish_book_164` (l. 47) | research solved | no | `Funktor.Open.P164.main` |
| 165 | `scottish_book_165` (l. 48) | research open | no | no |
| 165 | `scottish_book_165.variants.dimension_one` (l. 67) | research solved | no | `Funktor.Open.P165.dimension_one` |
| 166 | `scottish_book_166` (l. 45) | research open | no | no |
| 166 | `scottish_book_166.variants.circle_line` (l. 68) | research solved | no | `Funktor.Open.P166.circle_line` |
| 166 | `scottish_book_166.variants.line_circle` (l. 80) | research solved | no | `Funktor.Open.P166.line_circle` |
| 167 | `scottish_book_167` (l. 36) | research solved | no | `Funktor.Open.P167.main` |
| 168 | `scottish_book_168` (l. 52) | research solved | no | `Funktor.ScottishBook168.scottish_book_168` |
| 168 | `scottish_book_168.variants.unconditional` (l. 69) | research solved | no | no |
| 168 | `scottish_book_168.variants.of_rectangles` (l. 81) | research solved | no | `Funktor.ScottishBook168.scottish_book_168.variants.of_rectangles` |
| 169 | `scottish_book_169` (l. 39) | research solved | no | `Funktor.ScottishBook169.scottish_book_169` |
| 169 | `scottish_book_169.variants.hausdorff` (l. 65) | research solved | no | `Funktor.ScottishBook169.scottish_book_169.variants.hausdorff` |
| 170 | `scottish_book_170` (l. 35) | research solved | no | `Funktor.ScottishBook170Main.scottish_book_170` |
| 170 | `scottish_book_170.variants.line` (l. 52) | research solved | no | `Funktor.ScottishBook170Line.scottish_book_170_line` |
| 171 | `scottish_book_171` (l. 33) | research solved | no | `Funktor.ScottishBook171.scottish_book_171` |
| 171 | `scottish_book_171.variants.surjective` (l. 60) | research solved | no | `Funktor.ScottishBook171.scottish_book_171_surjective` |
| 171 | `scottish_book_171.variants.iff_subsingleton` (l. 76) | research solved | no | `Funktor.ScottishBook171.scottish_book_171_iff_subsingleton` |
| 171 | `scottish_book_171.variants.comp_or_flip` (l. 89) | research solved | no | `Funktor.ScottishBook171.scottish_book_171_comp_or_flip` |
| 172 | `scottish_book_172` (l. 56) | research solved | no | no |
| 172 | `scottish_book_172.variants.arbitrary_sets` (l. 80) | research solved | no | `Funktor.Open.P172.main` |
| 172 | `scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional` (l. 95) | research solved | no | `Funktor.Open.P172.iff_finiteDimensional` |
| 173 | `scottish_book_173` (l. 38) | research solved | no | `Funktor.ScottishBook173.scottish_book_173` |
| 173 | `scottish_book_173.variants.finiteDimensional` (l. 59) | research solved | no | `Funktor.ScottishBook173.scottish_book_173.variants.finiteDimensional` |
| 173 | `scottish_book_173.variants.hilbert` (l. 66) | research solved | no | `Funktor.ScottishBook173.scottish_book_173.variants.hilbert` |
| 173 | `scottish_book_173.variants.boundedBelow` (l. 74) | research solved | no | `Funktor.ScottishBook173.scottish_book_173.variants.boundedBelow` |
| 174 | `scottish_book_174` (l. 37) | research solved | no | `Funktor.Open.P174.main` |
| 174 | `scottish_book_174.variants.complex` (l. 58) | research solved | no | `Funktor.Open.P174.complex` |
| 174 | `scottish_book_174.variants.continuous_norm` (l. 88) | research solved | no | `Funktor.Open.P174.with_continuous_norm` |
| 175 | `scottish_book_175` (l. 40) | research solved | no | no |
| 175 | `scottish_book_175.variants.b` (l. 50) | research solved | no | no |
| 176 | `scottish_book_176` (l. 34) | research solved | no | `Funktor.ScottishBook176.scottish_book_176` |
| 176 | `scottish_book_176.variants.complex` (l. 49) | research solved | no | `Funktor.ScottishBook176.scottish_book_176.variants.complex` |
| 176 | `scottish_book_176.variants.near_one` (l. 56) | textbook | no | `Funktor.ScottishBook176.scottish_book_176.variants.near_one` |
| 178 | `scottish_book_178` (l. 50) | research solved | no | `Funktor.ScottishBook178.scottish_book_178` |
| 178 | `scottish_book_178.variants.refined` (l. 77) | research solved | no | `Funktor.ScottishBook178GID.scottish_book_178_refined` |
| 179 | `scottish_book_179` (l. 46) | research solved | no | `Funktor.ScottishBook179Complex.scottish_book_179` |
| 179 | `scottish_book_179.variants.real` (l. 65) | research solved | no | `Funktor.ScottishBook179.scottish_book_179.variants.real` |
| 179 | `scottish_book_179.variants.sharp` (l. 71) | textbook | no | `Funktor.ScottishBook179.scottish_book_179.variants.sharp` |
| 180 | `scottish_book_180` (l. 40) | research solved | no | `Funktor.ScottishBook180.scottish_book_180` |
| 180 | `scottish_book_180.variants.positive_variance` (l. 62) | research solved | no | `Funktor.ScottishBook180.scottish_book_180.variants.positive_variance` |
| 180 | `scottish_book_180.variants.no_moments` (l. 71) | research solved | no | `Funktor.ScottishBook180.scottish_book_180.variants.no_moments` |
| 181 | `scottish_book_181` (l. 35) | research solved | no | `Funktor.ScottishBook181.scottish_book_181` |
| 181 | `scottish_book_181.variants.gaussian` (l. 58) | research solved | no | `Funktor.ScottishBook181.scottish_book_181.variants.gaussian` |
| 181 | `scottish_book_181.variants.not_unique` (l. 66) | research solved | no | `Funktor.ScottishBook181.scottish_book_181.variants.not_unique` |
| 181 | `scottish_book_181.variants.mazur` (l. 75) | research solved | no | `Funktor.ScottishBook181.scottish_book_181.variants.mazur` |
| 183 | `scottish_book_183` (l. 35) | research solved | no | no |
| 184 | `scottish_book_184` (l. 42) | research solved | no | no |
| 185 | `scottish_book_185` (l. 100) | research solved | no | `Funktor.Open.P185.one_increment_false`, `Funktor.Open.P185.main` |
| 185 | `scottish_book_185.variants.two_increments` (l. 115) | research solved | no | `Funktor.ScottishBook185.scottish_book_185_two_increments` |
| 185 | `scottish_book_185.test_volume_unitSquare` (l. 131) | test | no | no |
| 185 | `scottish_book_185.test_const` (l. 143) | test | no | no |
| 186 | `scottish_book_186` (l. 48) | research solved | no | no |
| 187 | `scottish_book_187.parts.iii` (l. 35) | research solved | no | no |
| 188 | `partialDeriv_zero` (l. 106) | test | no | no |
| 188 | `IsHyperbolicEquation.smooth` (l. 126) | (none) | no | no |
| 188 | `IsHyperbolicEquation.timelike` (l. 127) | (none) | no | no |
| 188 | `IsHyperbolicEquation.strictly_hyperbolic` (l. 128) | (none) | no | no |
| 188 | `scottish_book_188` (l. 146) | research open | no | no |
| 188 | `waveOp_apply` (l. 170) | test | no | no |
| 188 | `symbol_waveOp` (l. 175) | test | no | no |
| 188 | `charForm_waveOp` (l. 184) | test | no | no |
| 188 | `isHyperbolicEquation_wave` (l. 193) | test | no | no |
| 188 | `wave_zero_data` (l. 215) | test | no | no |
| 188.1 | `scottish_book_188_1` (l. 33) | research solved | no | `Funktor.Open.P188_1.main` |
| 189 | `scottish_book_189` (l. 42) | research open | no | no |
| 191 | `scottish_book_191` (l. 63) | research solved | no | `Funktor.ScottishBook191.scottish_book_191` |
| 191 | `scottish_book_191.variants.separable` (l. 78) | research solved | no | `Funktor.ScottishBook191Separable.scottish_book_191_separable`, `Funktor.ScottishBook191Separable.scottish_book_191_variants_separable` |
| 192 | `scottish_book_192.variants.knaster_prod` (l. 48) | research solved | no | `Funktor.ScottishBook192.scottish_book_192.variants.knaster_prod` |
| 192 | `scottish_book_192.variants.suslin_prod_knaster` (l. 62) | research solved | no | `Funktor.ScottishBook192.scottish_book_192.variants.suslin_prod_knaster` |
| 193 | `scottish_book_193.variants.distribution` (l. 72) | textbook | no | `Funktor.ScottishBook193.scottish_book_193.variants.distribution` |
| 193 | `scottish_book_193.variants.fifty` (l. 85) | textbook | no | `Funktor.ScottishBook193.scottish_book_193.variants.fifty` |
| 193 | `remaining_test_one` (l. 109) | test | no | no |
| 193 | `remaining_test_two` (l. 116) | test | no | no |

## Proofs (`Funktor/`)

| Module | Theorem | sorryAx | Axioms | Type = statement |
|---|---|---|---|---|
| Goose.Assembly | `Goose.mem_rowsBelow` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.sum_rowsBelow` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.sum_w0` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.tsum_W_eq_EE` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.vcol_none_vanish` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.vcol_some_vanish` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.hZ_davie` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.hT_davie` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.cs_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.norm_vcol_some_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.norm_vcol_none_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.cs_sq` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.eventually_cs_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.vcol_bounded` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.rows_decay` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.cols_decay` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.summable_W` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Assembly | `Goose.davie_not_mazur` | no | propext, Classical.choice, Quot.sound | `ScottishBook153.scottish_book_153` |
| Goose.Bounds | `Goose.mu_mono` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.norm_cc` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.cc_succ` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.phi_succ_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.norm_phi_succ_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.phi_prev_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.norm_phi_prev_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.phi_other_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.pair_sub_right` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.sum_zmod3` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.bit_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.bit_one` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.sum_bit` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.sum_tau_eq` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.sum_pair_fst` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.phi_same_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.norm_phi_same_level` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Bounds | `Goose.norm_phi_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.card_G` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.norm_stdAddChar` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.stdAddChar_neg` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.norm_pair` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.pair_comm` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.pair_add_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.pair_zero_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.pair_neg_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.pair_sub_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.sum_e3` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.sum_e2` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.sum_prod_e2` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.sum_pair` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Characters | `Goose.sum_pair_mul_conj` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Counting | `Goose.sum_exp_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Counting | `Goose.card_le_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Counting | `Goose.exists_dir_of_norm_gt` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Counting | `Goose.exists_good_choice` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.mu_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.mu_sq` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.card_V` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.exp_two_gt_four` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.exp_three_gt` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.four_pow_lt_exp` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.partition_bound` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.signs_bound` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.sum_e3_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.sum_e2_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.norm_e3` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.norm_e2` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.norm_prod_e2` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.exists_partition` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Davie | `Goose.exists_signs` | no | propext, Classical.choice, Quot.sound |  |
| Goose.NoAP | `Goose.exists_c0_subspace_not_approximationProperty` | no | propext, Classical.choice, Quot.sound |  |
| Goose.NoAP | `Goose.exists_separable_banach_not_approximationProperty` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.node_pos` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.node_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.node_le_half` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.hat_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.hat_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.hat_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.continuous_hat` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.lt_of_hat_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.hat_disjoint` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.exists_act` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.hat_eq_zero_of_ne_act` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.act_node` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.F_node` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.F_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.F_right` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.abs_F_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.sum_hat` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.FN_eq` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.continuous_FN` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.continuous_F` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.summable_of_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.abs_tsum_le_of_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.tsum_F_prod` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.abs_trace_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Obstruction | `Goose.not_mazur_of_obstruction` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.extMat_apply` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.extMat_left` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.extMat_right` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.abs_extMat_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.decay_nat` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.not_mazur_of_obstruction_countable` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.rmat_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.abs_rmat_le` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.rmat_mul3` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.rmat_trace` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.rmat_tsum` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.summable_double` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.tsum_double` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Realify | `Goose.not_mazur_of_complex_obstruction` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.LL_eq` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.LL_evec_succ` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.LL_evec_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.LL_evec_other` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.EE_apply` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.V0_eq_default` | no | propext, Quot.sound |  |
| Goose.Trace | `Goose.EE_evec_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.EE_evec_succ` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.EE_phi` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.conj_mul_self_pair` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Trace | `Goose.phi_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.aa_spec` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.eps_spec` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.conj_e2` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.e2_mul_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.conj_sgn` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.sgn_mul_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.norm_sgn` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.one_add_bit_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.bit_injective` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.tauIdx_ne_sigIdx` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.tauIdx_injective` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.sigIdx_injective` | no | propext |  |
| Goose.Vectors | `Goose.evec_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.evec_succ_prev` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.evec_other` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.invG_mul` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.mul_invG` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alp_add` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alp_smul` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alq_add` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alq_smul` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.sum_pair_conj_mul` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alp_evec_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alp_evec_succ` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alp_evec_other` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alq_evec_succ` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alq_evec_self` | no | propext, Classical.choice, Quot.sound |  |
| Goose.Vectors | `Goose.alq_evec_other` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.sδ_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.Ae_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.Ae_pow_eight` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.Ae_pow_nine` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.ce_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.ce_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.Ae_le_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.hasDerivAt_Ae_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.hasDerivAt_Ae_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.hasDerivAt_Ue_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.hasDerivAt_Ue_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.Ue_of_s_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.continuous_Ae` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.continuous_Ue` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.continuous_Pe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.continuous_Qe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.PQ_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.K'_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.f_le_of_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.tendsto_Ae` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.tendsto_ce` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.tendsto_Pe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.tendsto_Qe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.dl_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.dl_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.tendsto_dl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Approx | `Open.P104.approx` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.v_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.v_sq_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.v_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.v_sq_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.gv` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.g_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.t_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.mm_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.mm_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.mm_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.two_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.continuous_glue` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.hasDerivAt_θ₁` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.deriv_θ₁` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.differentiable_θ₁` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.continuous_θ₁` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.contDiff_θ₁` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.hasDerivAt_θ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.deriv_θ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.differentiable_θ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.contDiff_θ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ₁_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ₁_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ₁_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ₁_one_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ₁_of_nonpos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ_of_nonpos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.θ_tangent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.s_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.s_eq_zero_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.s_pos_or_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.A_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.A_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.A_of_s_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.A_pow_eight` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.ξ_sq_add_η_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.le_A_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.V_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.V_sq_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.m_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.m_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.m_of_s_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.m_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.m_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.T_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.S_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.SV` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.two_mul_T_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.B_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.ℓ_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.ℓ_V` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.ℓ_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.H_le_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Defs | `Open.P104.f_eq_H` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.rpow_sub_one_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_A_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_A_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_u₀_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_u₀_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.S1_flat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.S2_flat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_S1_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.hasDerivAt_S2_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.D1_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.D1_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.one_le_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.A_of_s_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.u₀_of_s_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Deriv | `Open.P104.u₀_sq_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.gg_neg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.gg_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.gg_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.intervalIntegrable_gg_zero_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.integrableOn_gg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.A_pow_seven_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.ae_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.measurable_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Integrable | `Open.P104.integrableOn_A_pow_seven` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.f_V'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.calibration'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.one_le_H` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.one_le_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.K_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.B_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.H_V_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.f_V_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.measurable_m` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.integrableOn_f_V` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.integrableOn_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.J₀_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.integral_sq_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Lower | `Open.P104.lower` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.f_z` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.contDiff_φ₀` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.integral_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.lower_E2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.contDiff_ue` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.ue_circle` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.ue_comp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.fderiv_ue_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.fderiv_ue_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.integral_ue` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.no_minimizer` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Main | `Open.P104.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook104.scottish_book_104` |
| Open.P104.Main | `Open.P104.main_c2` | no | propext, Classical.choice, Quot.sound | `ScottishBook104.scottish_book_104.variants.c2` |
| Open.P104.Parts | `Open.P104.ch_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.s_lt_one_iff_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.s_lt_one_iff_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.ch_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.ch_of_one_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.ae_real_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integral_D_eq_zero_of_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integral_D_eq_zero_of_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.continuous_A_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.continuous_A_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.chord_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.chord_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_S1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_S2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_V1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_V2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_D1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.measurable_u₀` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.A_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.S1_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.S2_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.V1_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.V2_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.S1_abs_le'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.S2_abs_le'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.D1_abs_le'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.SV1_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.SV2_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_one_add_A_pow_seven` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_of_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.exists_bound_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.u₀_abs_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_D1_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_S1_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_S2_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.parts` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Parts | `Open.P104.integrableOn_parts` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_symm_apply_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_symm_apply_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.measurePreserving_Φ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.norm_sq_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.preimage_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.mem_circle_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.measurableSet_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.D_subset_square` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.lintegral_disc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.integral_disc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.integrableOn_disc_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.integrableOn_A_pow_seven_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_symm_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.continuous_Φ_symm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.continuous_Φ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_symm_line_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.Φ_symm_line_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.hasDerivAt_line_x` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Plane | `Open.P104.hasDerivAt_line_y` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.hasDerivAt_G_p` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.hasDerivAt_G_q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.fpp_G` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.fqq_G` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.fpq_G` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.regular_G` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.f_eq_G` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.regular_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.growth_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.contDiff_H5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.contDiffAt_f_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.contDiffAt_f_of_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.contDiff_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.isRegularIntegrand_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.S1_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.S2_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.f_V` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.H_convex` | no | propext, Classical.choice, Quot.sound |  |
| Open.P104.Regular | `Open.P104.calibration` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `ScottishBook11.FinAddMeasure.mk.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.measure_compl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.measure_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.ofUltrafilter_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.ofUltrafilter_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.exists_ultrafilter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.diag_isProductExtension` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.mem_tensor` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.tensor_isProductExtension` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.diag_coprimePairs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.tensor_coprimePairs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P11.Main | `Open.P11.part_b` | no | propext, Classical.choice, Quot.sound | `ScottishBook11.scottish_book_11.parts.b` |
| Open.P11.Main | `Open.P11.b_measurable` | no | propext, Classical.choice, Quot.sound | `ScottishBook11.scottish_book_11.variants.b_measurable` |
| Open.P115.Main | `Open.P115.exists_isCompact_mapsTo` | no | propext, Classical.choice, Quot.sound |  |
| Open.P115.Main | `Open.P115.not_forward` | no | propext, Classical.choice, Quot.sound |  |
| Open.P115.Main | `Open.P115.not_parts_ii` | no | propext, Classical.choice, Quot.sound | `ScottishBook115.scottish_book_115.parts.ii` |
| Open.P115.Main | `Open.P115.plane` | no | propext, Classical.choice, Quot.sound | `ScottishBook115.scottish_book_115.variants.plane` |
| Open.P125.Main | `Open.P125.continuous_σ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.contDiff_σ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.σ_pos_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.isOpen_U` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.contDiffOn_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.differentiableAt_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.partialX_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.partialY_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.conditionA_example` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.not_linear` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.no_F` | no | propext, Classical.choice, Quot.sound |  |
| Open.P125.Main | `Open.P125.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook125.scottish_book_125` |
| Open.P164.Main | `Open.P164.mem_P` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.T_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.T_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.neighbor_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.neighbor_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.step_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.step_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.reach_A` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.reach_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P164.Main | `Open.P164.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook164.scottish_book_164` |
| Open.P165.Main | `Open.P165.finite_ratios` | no | propext, Classical.choice, Quot.sound |  |
| Open.P165.Main | `Open.P165.lip_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P165.Main | `Open.P165.le_lip` | no | propext, Classical.choice, Quot.sound |  |
| Open.P165.Main | `Open.P165.dist_le_of_cost_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P165.Main | `Open.P165.cost_symm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P165.Main | `Open.P165.dimension_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook165.scottish_book_165.variants.dimension_one` |
| Open.P166.Bump | `Open.P166.bump_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bump_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bump_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bump_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.continuous_bump` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bump_lipschitz` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.continuous_bumpMap` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bumpMap_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bumpMap_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bumpMap_surjective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bumpMap_mem_ball` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.bumpHomeo_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.not_countable_levelGroup` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Bump | `Open.P166.line_circle` | no | propext, Classical.choice, Quot.sound | `ScottishBook166.scottish_book_166.variants.line_circle` |
| Open.P166.Circle | `Open.P166.exists_pow_eq_add_int` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Circle | `Open.P166.exists_lift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Circle | `Open.P166.exists_pow_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.exists_tendsto_iterate` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.eq_of_tendsto_iterate` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.const_on_uIcc_of_fixed` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.eq_self_of_fixed` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.noLevelInterval_of_countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.countable_levelGroup` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.f₀_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.countable_level_f₀` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.countable_levelGroup_f₀` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Line | `Open.P166.shift_pow_ne_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Main | `Open.P166.coe_pow` | no | propext, Quot.sound |  |
| Open.P166.Main | `Open.P166.eq_one_of_strictMono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Main | `Open.P166.sq_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Main | `Open.P166.rot_pow_three` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Main | `Open.P166.rot_ne_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P166.Main | `Open.P166.circle_line` | no | propext, Classical.choice, Quot.sound | `ScottishBook166.scottish_book_166.variants.circle_line` |
| Open.P167.Main | `Open.P167.hasSum_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.memℓp_shift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.shift_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.shift_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.norm_shift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.shift_sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.continuous_shift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.norm_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.continuous_T` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.term_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.term_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.summable_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.continuous_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.f_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.f_T` | no | propext, Classical.choice, Quot.sound |  |
| Open.P167.Main | `Open.P167.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook167.scottish_book_167` |
| Open.P172.Main | `Open.P172.exists_vanishing` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.exists_seq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.zero_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.not_propASet` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.propB_of_finiteDimensional` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.tendsto_of_pointwise` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.propASet_of_finiteDimensional` | no | propext, Classical.choice, Quot.sound |  |
| Open.P172.Main | `Open.P172.iff_finiteDimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook172.scottish_book_172.variants.arbitrary_sets_iff_finite_dimensional` |
| Open.P172.Main | `Open.P172.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook172.scottish_book_172.variants.arbitrary_sets` |
| Open.P174.Complex | `BoundedContinuousFunction.ofNormedAddCommGroupDiscrete.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.mem_invLim` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.isClosed_invLim` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.shift_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.shift_pow_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.eq_pow_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.exists_inverse` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.resolv_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.general` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.wshift_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.wshift_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.norm_wshift_pow_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.norm_wshift_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.wshift_quasinilpotent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.witness_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.witness_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Complex | `Open.P174.complex` | no | propext, Classical.choice, Quot.sound | `ScottishBook174.scottish_book_174.variants.complex` |
| Open.P174.Main | `Open.P174.J_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.U_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.V_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.φ_J` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.φ_J_pow` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.φ_smul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.continuous_φ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.U_pow_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Main | `Open.P174.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook174.scottish_book_174` |
| Open.P174.Norm | `Open.P174.eq_zero_of_apply_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.norm0_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.continuous_norm0` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wprod_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wprod_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wprod_add_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.factorial_half_le_wprod` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wshift2_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wshift2_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wshift2_pow_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.norm_wshift2_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wshift2_quasinilpotent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.wshift2_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.witness2_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.witness2_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P174.Norm | `Open.P174.with_continuous_norm` | no | propext, Classical.choice, Quot.sound | `ScottishBook174.scottish_book_174.variants.continuous_norm` |
| Open.P185.Main | `Open.P185.D_add_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.continuous_P` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.P_periodic` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.P_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.continuous_F` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.sak_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.measurableSet_N` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.volume_N_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.D_eq_zero_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.sqrt_two_le_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.sqrt_two_lt_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.kappa_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.key_ineq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.η_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.η_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.η_le_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.tendsto_η` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.measurableSet_E` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.E_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.Icc_subset_E_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.mul_three_mem_E` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.mul_three_sub_two_mem_E` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.volume_E_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.volume_E_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.G_eq_staircase` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.D_eq_zero_of_mem_E` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.le_D_of_mem_E` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.lintegral_main` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.lintegral_E_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.tendsto_volume_N` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.L'_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.norm_L'_apply_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.hasFDerivAt_φ'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.norm_gradient_φ'_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.lipschitz_φ'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.graphArea_φ'_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.tendstoUniformlyOn_φ'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.area_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P185.Main | `Open.P185.one_increment_false` | no | propext, Classical.choice, Quot.sound | `ScottishBook185.scottish_book_185` |
| Open.P185.Main | `Open.P185.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook185.scottish_book_185` |
| Open.P188_1.Main | `Open.P188_1.line_ac` | no | propext, Classical.choice, Quot.sound |  |
| Open.P188_1.Main | `Open.P188_1.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook188_1.scottish_book_188_1` |
| Open.P20_1.LowerBound | `Open.P20_1.not_irreducible_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.LowerBound | `Open.P20_1.not_irreducible_binary_quadratic` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.LowerBound | `Open.P20_1.irreducible_quadric` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.LowerBound | `Open.P20_1.lower_bound` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.lower_bound` |
| Open.P20_1.Main | `Open.P20_1.hasIrreducibleRestriction_three` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.Main | `Open.P20_1.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1` |
| Open.P20_1.Main | `Open.P20_1.bounded` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.bounded` |
| Open.P20_1.RealCases | `Open.P20_1.not_irreducible_mul'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.not_irreducible_const'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.not_hasIrreducibleRestriction_zero'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.real_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.real_one` |
| Open.P20_1.RealCases | `Open.P20_1.exists_cubic_root` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.not_irreducible_binary_cubic` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.irreducible_cubicF` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.real_lower_bound` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.real_lower_bound` |
| Open.P20_1.RealCases | `Open.P20_1.irreducible_cubicCurve` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.not_irreducible_restrict_cubicCurve` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealCases | `Open.P20_1.real_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.real_two` |
| Open.P20_1.RealMain | `Open.P20_1.real_hasIrreducibleRestriction_three` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.RealMain | `Open.P20_1.real` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.real` |
| Open.P20_1.SmallCases | `Open.P20_1.restrict_id` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.hasIrreducibleRestriction_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.not_irreducible_const` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.not_irreducible_fin_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.not_hasIrreducibleRestriction_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.k_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.one` |
| Open.P20_1.SmallCases | `Open.P20_1.irreducible_hyperbola` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.not_irreducible_restrict_hyperbola` | no | propext, Classical.choice, Quot.sound |  |
| Open.P20_1.SmallCases | `Open.P20_1.k_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook20_1.scottish_book_20_1.variants.two` |
| Open.P22.Converse | `Open.P22.gen_subgroup` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_univ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Gen.diff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Gen.compl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Gen.inter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_iUnion` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Gen.union` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_iInter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Gen.preimage` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_ker` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.repr_smul_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_pm_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.mem_pm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_pm_range` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.proj_basis_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.proj_basis_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.coef_basis_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.coef_basis_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_pm_smul_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.enumQ_surjective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Valid.tail` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.Valid.disjoint` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.vanish` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.mu_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.mu_U` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.smul_basis_ne_neg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.step_rect` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.gen_of_valid` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.mem_block_pre` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.self_mem_block_pre` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.disjoint_block_pre` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.exists_sep` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.sum_mem_U` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.exists_valid_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.rect_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.exists_basis_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Converse | `Open.P22.rectangles_implies_symmetric` | no | propext, Classical.choice, Quot.sound | `ScottishBook22.scottish_book_22.variants.rectangles_implies_symmetric` |
| Open.P22.Converse | `Open.P22.symmetric_iff_rectangles` | no | propext, Classical.choice, Quot.sound | `ScottishBook22.scottish_book_22.variants.symmetric_iff_rectangles` |
| Open.P22.Main | `Open.P22.neg_mem_of_borelWrt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Main | `Open.P22.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook22.scottish_book_22` |
| Open.P22.Symmetric | `Open.P22.measurableSet_prod` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.measurableSet_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.measurableSet_of_difunctional` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.exists_linearIndependent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.phi_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.phi_ne_neg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.measurableSet_preimage` | no | propext, Classical.choice, Quot.sound |  |
| Open.P22.Symmetric | `Open.P22.symmetric_implies_rectangles` | no | propext, Classical.choice, Quot.sound | `ScottishBook22.scottish_book_22.variants.symmetric_implies_rectangles` |
| Open.P23.Main | `Open.P23.exists_exit` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.exists_max_frontier` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.continuous_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.e₁_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.isSaddle_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.not_lipschitz_f` | no | propext, Classical.choice, Quot.sound |  |
| Open.P23.Main | `Open.P23.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook23.scottish_book_23.parts.a` |
| Open.P31.Main | `Open.P31.conjClass_eq_range` | no | propext, Quot.sound |  |
| Open.P31.Main | `Open.P31.isClosed_conjClass` | no | propext, Classical.choice, Quot.sound |  |
| Open.P31.Main | `Open.P31.isOpen_conjClass_of_interior` | no | propext, Classical.choice, Quot.sound |  |
| Open.P31.Main | `Open.P31.isNowhereDense_conjClass` | no | propext, Classical.choice, Quot.sound |  |
| Open.P31.Main | `Open.P31.connected` | no | propext, Classical.choice, Quot.sound | `ScottishBook31.scottish_book_31.variants.connected` |
| Open.P31.Main | `Open.P31.connectedSpace_of_simple` | no | propext, Classical.choice, Quot.sound |  |
| Open.P31.Main | `Open.P31.simple` | no | propext, Classical.choice, Quot.sound | `ScottishBook31.scottish_book_31.variants.simple` |
| Open.P37.Main | `Open.P37.hset_diff_infinite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.exists_family` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.isRingOfSets_ideal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.finite_mem_ideal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.mem_ideal_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.ideal_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.singleton_image` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.exists_perm_of_ringIso` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.act_one` | no | propext, Quot.sound |  |
| Open.P37.Main | `Open.P37.act_mul` | no | propext, Quot.sound |  |
| Open.P37.Main | `Open.P37.mem_orbit_self` | no | propext, Quot.sound |  |
| Open.P37.Main | `Open.P37.orbit_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.mk_orbit_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.general` | no | propext, Classical.choice, Quot.sound |  |
| Open.P37.Main | `Open.P37.part_a` | no | propext, Classical.choice, Quot.sound | `ScottishBook37.scottish_book_37.parts.a` |
| Open.P37.Main | `Open.P37.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook37.scottish_book_37.parts.b` |
| Open.P45.Baire | `Open.P45.n_eq_two_baire_restricted` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two_baire_restricted` |
| Open.P45.Baire | `Open.P45.nilpotent_baire_restricted` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_baire_restricted` |
| Open.P45.Baire | `Open.P45.n_eq_two_borel'` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two_borel` |
| Open.P45.Baire | `Open.P45.nilpotent_borel'` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_borel` |
| Open.P45.Baire | `Open.P45.n_eq_two_baire_continuum` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two_baire_continuum` |
| Open.P45.Baire | `Open.P45.nilpotent_baire_continuum` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_baire_continuum` |
| Open.P45.Borel | `Open.P45.n_eq_two_borel` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two_borel` |
| Open.P45.Borel | `Open.P45.nilpotent_borel` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_borel` |
| Open.P45.Main | `Open.P45.continuous_prod_ofFn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Main | `Open.P45.prod_continuous_aux` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Main | `Open.P45.prod_continuous` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45` |
| Open.P45.Main | `Open.P45.prod_continuous_baire` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Main | `Open.P45.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45` |
| Open.P45.Main | `Open.P45.hom_continuous` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_one` |
| Open.P45.Main | `Open.P45.n_eq_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_one` |
| Open.P45.Main | `Open.P45.baire_property` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.baire_property` |
| Open.P45.Nilpotent | `Open.P45.nilpotent_range` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Nilpotent | `Open.P45.nilpotent` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent` |
| Open.P45.NilpotentByCountable | `Open.P45.nilpotent_by_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_by_countable` |
| Open.P45.NilpotentByCountable | `Open.P45.nilpotent_by_countable_borel` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_by_countable_borel` |
| Open.P45.NilpotentByCountable | `Open.P45.nilpotent_by_countable_baire_restricted` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_by_countable_baire_restricted` |
| Open.P45.NilpotentByCountable | `Open.P45.nilpotent_by_countable_baire_continuum` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent_by_countable_baire_continuum` |
| Open.P45.NilpotentByCountable | `Open.P45.nilpotent_of_nilpotent_by_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.nilpotent` |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.isNilpotent_ker_snd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.countable_quotient_ker_snd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.not_isNilpotent_prod` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.not_discreteTopology_prod` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.not_discreteTopology_pi` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.instUncountableDiscreteReal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.instDiscreteTopologyDiscreteReal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample | `Open.P45.NilpotentByCountableExample.exists_example` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.left_mk` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.sign_mk` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.ext_iff` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.ext` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.left_mul` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.sign_mul` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.left_one` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.sign_one` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.left_inv` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.sign_inv` | no | propext |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.signHom_apply` | no | propext, Classical.choice |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.isNilpotent_ker_signHom` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.countable_quotient_ker_signHom` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.center_eq_bot` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.not_isNilpotent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.instCompleteSpace` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.continuous_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.continuous_sign` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.continuous_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.instIsTopologicalGroup` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.not_separableSpace` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.Dih.exists_nhds_one_forall_subgroup` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.not_separableSpace_lp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample2 | `Open.P45.NilpotentByCountableExample2.exists_example` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.ind_apply_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.ind_apply_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.one_le_dist_ind` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.not_separableSpace_lp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.mk_lp_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.mk_dih_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.NilpotentByCountableExample3 | `Open.P45.NilpotentByCountableExample3.exists_example` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Three | `Open.P45.three_baire_restricted` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.three_baire_restricted` |
| Open.P45.Three | `Open.P45.three_borel` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.three_borel` |
| Open.P45.Three | `Open.P45.three_baire_continuum` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.three_baire_continuum` |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.mem_initialKer` | no | propext, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.initialKer_normal` | no | propext, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.isOpen_initialKer` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.small_open_normal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.not_separableSpace` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.not_isNilpotent` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.exists_example` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.ThreeExample | `Open.P45.ThreeExample.exists_example_continuum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Two | `Open.P45.exists_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Two | `Open.P45.exists_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Two | `Open.P45.tendsto_on` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Two | `Open.P45.conj_continuous` | no | propext, Classical.choice, Quot.sound |  |
| Open.P45.Two | `Open.P45.two_continuous` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two` |
| Open.P45.Two | `Open.P45.n_eq_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook45.scottish_book_45.variants.n_eq_two` |
| Open.P56.Assembly | `Open.P56.map_rat_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Assembly | `Open.P56.map_nat_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Assembly | `Open.P56.dichotomy` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Assembly | `Open.P56.case_IIc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Assembly | `Open.P56.case_II` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Assembly | `Open.P56.quadratic` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.exists_net` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.norm_shrink_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.shrink_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.mk_le_mk_seq_net` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.mk_seq_net_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CardBanach | `Open.P56.mk_seq_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CaseII | `Open.P56.exists_small_large` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CaseII | `Open.P56.blowUp_of_reduced` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CaseII | `Open.P56.case_IIa` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CaseII | `Open.P56.exists_small_mul_large` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CaseII | `Open.P56.case_IIb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Counter | `Nat.orderEmbeddingOfSet.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Counter | `Open.P56.exists_indep_subseq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Counter | `Open.P56.betaF_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Counter | `Open.P56.isOfDegree_cyc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Counter | `Open.P56.exists_code` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterFamily | `Open.P56.eq_of_basis_support` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterFamily | `Open.P56.exists_functional` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterFamily | `Open.P56.mk_pairs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterFamily | `Open.P56.exists_family` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.cyc_add_block1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.cyc_add_block2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.cyc_add_block3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.tendsto_betaF` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.cyc_not_blowUp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterMain | `Open.P56.cyc_not_continuous` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterSpace | `Open.P56.linearIndependent_geomSeq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterSpace | `Open.P56.mk_bcf_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterSpace | `Open.P56.continuum_le_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.CounterSpace | `Open.P56.counterexample` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.infinite_dimensional` |
| Open.P56.CounterSpace | `Open.P56.infinite_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.infinite_dimensional` |
| Open.P56.CounterSpace | `Open.P56.counter_main` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56` |
| Open.P56.DegreeOne | `Open.P56.add_of_degree_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.DegreeOne | `Open.P56.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.degree_one` |
| Open.P56.DegreeTwo | `Open.P56.third_difference` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.DegreeTwo | `Open.P56.mixed_third_difference` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.DegreeTwo | `Open.P56.exists_repr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.DegreeTwo | `Open.P56.real_degree_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.real_degree_two` |
| Open.P56.Differences | `Open.P56.pure_difference` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Differences | `Open.P56.AS_degree` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Dominance | `Open.P56.exists_leading` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Dominance | `Open.P56.dominance` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.FiniteDim | `Open.P56.exists_repr'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.FiniteDim | `Open.P56.continuous_of_no_generator` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.FiniteDim | `Open.P56.finite_dimensional_degree_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.finite_dimensional_degree_two` |
| Open.P56.General | `Open.P56.proj_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.proj_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.Cf_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.isOfDegree_bilin` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.isOfDegree_cycG` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.cycG_add_basis` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.exists_code3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.tendsto_bilin` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.cycG_not_blowUp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.General | `Open.P56.cycG_not_continuous` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneralAll | `Open.P56.exists_family3'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneralAll | `Open.P56.banach_counterexample` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.infinite_dimensional_banach` |
| Open.P56.GeneralAll | `Open.P56.iff_finite_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.iff_finite_dimensional` |
| Open.P56.GeneralFamily | `Open.P56.exists_family3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneralMain | `Open.P56.general_counterexample` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.infinite_dimensional_continuum` |
| Open.P56.GeneralMain | `Open.P56.mk_le_continuum_of_separable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneralMain | `Open.P56.separable_iff` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.separable_iff` |
| Open.P56.GeneralMain | `Open.P56.hypotheses_nonvacuous` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Generator | `Open.P56.hom_comb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Generator | `Open.P56.b_comb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Generator | `Open.P56.expand` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Generator | `Open.P56.key_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Generator | `Open.P56.tendsto_of_eventually_linear` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneratorSeq | `Open.P56.sq_ge_self_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GeneratorSeq | `Open.P56.strong_of_generator` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.GridSeq | `Open.P56.weak_of_order` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.latD_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.sum_choose_cut` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.lattice_repr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.isOfDegree_fwdDiff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.isOfDegree_fwdDiff_iter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Lattice | `Open.P56.isOfDegree_latD` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Nonvacuous | `Open.P56.exists_discontinuous` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.exists_discontinuous` |
| Open.P56.PsiPoly | `Open.P56.binomPoly_eval_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.PsiPoly | `Open.P56.eval_aeval` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.PsiPoly | `Open.P56.exists_linePoly` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.PsiPoly | `Open.P56.eval_psiPoly_general` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.PsiPoly | `Open.P56.eval_psiPoly` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Quadratic | `Open.P56.map_comb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Quadratic | `Open.P56.tendsto_of_quadratic_lower_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Quadratic | `Open.P56.case_I` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.gFun_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.newtonPoly_eval` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.gFun_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.eval_newton_lattice` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.eval_newton_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.continuous_coords` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.continuous_of_newton` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.RealPoly | `Open.P56.finite_dimensional_all` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.finite_dimensional` |
| Open.P56.Strong | `Open.P56.exists_separated_sequence` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Strong | `Open.P56.strong_of_dependence` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.isOfDegree_sum_mul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.AS_const` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.pure_eq_AS` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.exists_direction` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.eval_indep` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.exists_theta_dependence` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Theta | `Open.P56.strong_of_gFun` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Transfer | `Open.P56.AS_congr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Transfer | `Open.P56.AS_vanish` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Transfer | `Open.P56.fwdDiff_iter_AS` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Transfer | `Open.P56.transfer` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Transfer | `Open.P56.grid_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.Weak | `Open.P56.weak_of_strong` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakAll | `Open.P56.AS_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakAll | `Open.P56.continuous_of_bounded_orders` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakAll | `Open.P56.weak_all` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.weak` |
| Open.P56.WeakDegreeTwo | `Open.P56.third_difference'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakDegreeTwo | `Open.P56.T_at` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakDegreeTwo | `Open.P56.mixed_third_difference'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakDegreeTwo | `Open.P56.weak_of_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakDegreeTwo | `Open.P56.continuous_diag_of_bounded` | no | propext, Classical.choice, Quot.sound |  |
| Open.P56.WeakDegreeTwo | `Open.P56.weak_degree_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook56.scottish_book_56.variants.weak_degree_two` |
| Open.P57.Main | `Open.P57.ev_punctured` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.sym_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.sym_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.sym_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.exists_scales` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Main | `Open.P57.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook57.scottish_book_57` |
| Open.P57.Main | `Open.P57.hypotheses` | no | propext, Classical.choice, Quot.sound | `ScottishBook57.scottish_book_57.variants.hypotheses` |
| Open.P57.Series | `Open.P57.saw_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_le_half` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_le_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.abs_saw_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.abs_saw_sub_le_half` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_neg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.saw_add_half` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.exists_step_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.exists_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.abs_tsum_le_tsum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.a_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.lam_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.a_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.r_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.a_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.summable_shift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.tsum_shift_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.summable_a` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.summable_F` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.F_sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.summable_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.abs_term_le_half` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.abs_term_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.head_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.tail_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.abs_F_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.crs_succ_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.crs_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.crs_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P57.Series | `Open.P57.Scales.exists_big_increment` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.isOpenEmbedding_sigma_val` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.emb_sigma_of_clopen_cover` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.exists_emb_sigma_of_clopen_nhds` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.exists_shells` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.SCone.isEmbedding_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.SCone.emb_of_accPt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.exists_clopen_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.iteratedDerivedSet_univ_eq_empty_of_map` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.iteratedDerivedSet_add_one_eq_empty_of_inter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Absorb | `Open.P58.absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.Eqv.refl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.Eqv.symm` | no | (none) |  |
| Open.P58.Below | `Open.P58.Tm.Eqv.trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.Eqv.cone` | no | (none) |  |
| Open.P58.Below | `Open.P58.Tm.primeAtom_cases` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.fo_of_fe_of_fo` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primeAtom_omP` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.normal_omP` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.fe_omP` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.fo_self_omP` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.fe_omP_omP` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.Eqv.omP` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primeAtom_of_mem_pr` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.eqv_sumL_pr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.fe_of_mem_pr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.mem_of_mem_prune` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.pairwise_prune` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.exists_prune_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.eqv_sumL_prune` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primeAtom_coneL` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.normal_coneL` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.eqv_coneL` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primeAtom_coneOf` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.normal_coneOf` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.eqv_coneOf` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primesBelow_prime_normal` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.mem_primesBelow_cone_of_mem` | no | propext |  |
| Open.P58.Below | `Open.P58.Tm.omP_mem_primesBelow_cone` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.coneOf_mem_primesBelow_cone` | no | propext, Quot.sound |  |
| Open.P58.Below | `Open.P58.Tm.primesBelow_complete` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.Cap.of_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.cap_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.cap_of_tops` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.cap_of_card` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.cap_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.cap_sigma_slot` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CapSum | `Open.P58.absorb_of_cap_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.Cap.mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.heavy_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.shrink` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.fin_succ_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.Cone.homog` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.exists_strictly_between` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.not_cap_of_cover` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.cover_of_precedes` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Capacity | `Open.P58.not_cap_of_precedes` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fe_self_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fe_of_fe_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fe_of_fo` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fe_mono_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fo_mono_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fo_sumL` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.atomic_of_primeAtom` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.atoms_of_primeAtom` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.absOk_sumL_cone` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.bases_sumL_cone` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.fe_cone_mflag` | no | (none) |  |
| Open.P58.Chain | `Open.P58.Tm.exists_of_fe_cone_absOf` | no | propext, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.fe_cone_absOf` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.smallB_absOf` | no | propext, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.nz` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.pz` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.nW` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hWP` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hWz` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hzW` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hD1` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hK` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.ChainHyp.top_new` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.nonempty_z` | no | propext |  |
| Open.P58.Chain | `Open.P58.Tm.Base.hD2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.part_not_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.cone_not_le_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.cone_not_abs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.small_of_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.fo_top_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.top_not_le_part` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.first` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.short` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.Base.chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.mcheck_of_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Chain | `Open.P58.Tm.example_of_chain_hyp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Cov.of_subsets` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Cov.congr_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Flag.fin_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.IsPrime.of_equiv` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Pt.isPrime` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Nn.isPrime` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.not_flag_top_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.isPrime_of_primeAtom` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.atom_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.atomic_dich` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.not_emb_of_fe_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.not_emb_of_fo_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.cov_first` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.cov_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.cov_short` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Checker | `Open.P58.Tm.cov_first_gen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.not_mflag_top_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.small_closed` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.leftAbs_of_absOk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.leftAbs_small` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.small_of_smallB` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.mcov_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.mcov_short` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.mcov_first_gen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.mchain_cov` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CheckerMulti | `Open.P58.Tm.example_of_mcheck` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.eqvB_iff` | no | propext |  |
| Open.P58.Count | `Open.P58.Tm.mem_of_mem_dedupE` | no | propext |  |
| Open.P58.Count | `Open.P58.Tm.pairwise_dedupE` | no | propext, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.exists_dedupE` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.enumTop_mem` | no | propext, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.enumTop_complete` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.pairwise_enumTop` | no | propext, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.length_le_lam` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.lam_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.exists_normal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.cone_not_le_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.Wit.h1` | no | (none) |  |
| Open.P58.Count | `Open.P58.Tm.Wit.h2` | no | (none) |  |
| Open.P58.Count | `Open.P58.Tm.Wit.h3` | no | (none) |  |
| Open.P58.Count | `Open.P58.Tm.Wit.xne` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.Wit.cone_v_not_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.hasChain_of_wit` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.hasChain_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.top_not_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Count | `Open.P58.Tm.lam_ge_of_K` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.univ_derived_eq_empty_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.univ_derived_nonempty_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.adm_of_derived_empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.exists_derived_empty_of_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.lt_omega0_or_exists_limit_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.not_precedes_of_small` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.exists_rankExactly` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.RankSeq.scone_emb_of_derived_nonempty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.emb_USum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.isNFs_of_emb_USum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.no_chain_case2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.no_chain_case1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.no_chain_succ_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.no_chain_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.CountableB | `Open.P58.b_scattered` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.b_scattered` |
| Open.P58.CountableB | `Open.P58.b_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.b_countable` |
| Open.P58.Covers | `Open.P58.T0_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.Ww_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.G2_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.G3_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.AA_sum_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.AA_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.AA_sum_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_T0_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_Ww_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_T0_Ww_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_G2_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G2_emb_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G3_emb_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G2_emb_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G3_emb_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_Sg_emb_Sg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_T0_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_G2_emb_G1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_G2_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_G5_emb_G1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G2_emb_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G3_emb_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G2_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.not_omega_G2_emb_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_G1_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_blocks_H1_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.Ww_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.G1_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.omega_blocks_H1_emb_omega_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_AA_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_G4_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_G5_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.subset_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_H1_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_AA_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Covers | `Open.P58.cover_B_C` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.trace_inl_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.trace_inr_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.exists_interleave` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.sigma_sigma_emb_of_frequently` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.Tm.emb_sumL` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.Tm.finEmb_atoms` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.Tm.dich_of_pointwise` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Deriv | `Open.P58.Tm.dich` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.exists_isClopen_of_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.omega_sum_emb_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.emb_fin_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.sum_emb_fin_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.sigma_nat_sum_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.isEmbedding_of_discrete` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.SCone.emb_of_eventually` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.SCone.dichotomy` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.Cone.subset_dichotomy` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.sigma_emb_of_frequently` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.sigma_emb_of_eventually` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.sigma_subset_dichotomy` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.SCone.pair_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.SCone.cone_sum_emb_of_frequently` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Dich | `Open.P58.Cone.frequently_of_emb_scone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.refl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.of_homeomorph` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_subtype` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_inclusion` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_sigma_scone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.emb_of_blocks` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.emb_subseq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.isEmbedding_sum_of_index` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.isEmbedding_sumMap` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_inl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_inr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.offset_lt_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.offset_strictMono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.le_offset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.emb_cone_finSum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.emb_cone_of_blocks` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.cone_emb_of_frequently` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.nonempty_homeomorph_of_top_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.SCone.emb_sigma_of_top_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.Emb.sigma'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.emb_sigma_nat_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.fin_sigma_emb_nat_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.sigma_nat_sum_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.sigma_nat_sigma_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.sum_emb_fin_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Emb | `Open.P58.sum_emb_sigma_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Every | `Open.P58.part_a` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.parts.a` |
| Open.P58.Exact | `Open.P58.FinEmb.sigma_finite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.col_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.col_fin` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.mem_emb_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.IsNF.of_subset_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.isNF_subset_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.IsNF.finEmb_members` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.SCone.nf_tail` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.Ext.isNF_subset_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Exact | `Open.P58.Ext.isNF_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Examples | `Open.P58.Examples.check3` | no | propext |  |
| Open.P58.Examples | `Open.P58.Examples.check4` | no | propext |  |
| Open.P58.Examples | `Open.P58.Examples.check5` | no | propext |  |
| Open.P58.Examples | `Open.P58.Examples.check6` | no | propext |  |
| Open.P58.Examples | `Open.P58.Examples.check7` | no | propext |  |
| Open.P58.Examples | `Open.P58.three_to_seven` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.three_to_seven` |
| Open.P58.ExamplesChain | `Open.P58.Tm.MultiEx.base6` | no | propext |  |
| Open.P58.ExamplesChain | `Open.P58.Tm.MultiEx.chain6` | no | propext |  |
| Open.P58.ExamplesChain | `Open.P58.Tm.MultiEx.movable6` | no | propext |  |
| Open.P58.ExamplesChain | `Open.P58.Tm.MultiEx.four_to_six` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen8` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen9` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen10` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen11` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen12` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen13` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen14` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen15` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen16` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen17` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen18` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen19` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen20` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.Examples.checkGen21` | no | propext |  |
| Open.P58.ExamplesLarge | `Open.P58.three_to_twenty_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.three_to_twenty_one` |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.mcheck8` | no | propext |  |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.mcheck7` | no | propext |  |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.mcheck6` | no | propext |  |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.mcheck5` | no | propext |  |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.mcheck4` | no | propext |  |
| Open.P58.ExamplesMulti | `Open.P58.Tm.MultiEx.seven` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.length_filter_add` | no | propext, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.exists_D_sumN` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.nrm_mem` | no | propext, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.fe_sumL_nrm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.exists_base_aux` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.exists_base` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.First | `Open.P58.Tm.hasChain_of_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.FlatSum | `Open.P58.not_cap_sum_of_not_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.FlatSum | `Open.P58.interval_bound_flat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.FlatSum | `Open.P58.finite_interval_flat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.FlatSum | `Open.P58.exists_equiv_pair_of_flatNormalForm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.FlatSum | `Open.P58.no_chain_of_flatNormalForm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.precedes_of_cov` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.chain_cov` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.example_of_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.example_of_check` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.General | `Open.P58.Tm.example_of_checkGen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.FinEmb.of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.FinEmb.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.FinEmb.emb_trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.FinEmb.mono_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.FinEmb.trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Cone.isPrime` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Cone.omega_isPrime` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Cone.emb_far` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.sum_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.sum_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.cone_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.cone_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.Flag.omega_blocks` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.cover_first_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.cover_cone_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.cover_flag_closed` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Generic | `Open.P58.cover_closed_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.t1_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.zd_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.t1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.zd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.sc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.embL` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.absorbs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.hasL` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.hasQ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.proper` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.embL_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.scattered_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.ext` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.t1_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.zd_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.sc_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.t1_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.zd_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.sc_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.Q_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.L_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.not_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.Q_emb_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.homog` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Regular.not_cap_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.good_base` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.lev_good` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.flat_nf` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.GoodFlat | `Open.P58.SmallPkg.Good.no_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.fe_dT_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.acc_append` | no | (none) |  |
| Open.P58.Greedy | `Open.P58.Tm.fe_acc_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.fe_mem_acc` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.fe_prime_acc` | no | propext |  |
| Open.P58.Greedy | `Open.P58.Tm.steps_append` | no | propext |  |
| Open.P58.Greedy | `Open.P58.Tm.chainHyp_of_steps` | no | propext |  |
| Open.P58.Greedy | `Open.P58.Tm.Steps.prime_of_mem` | no | propext |  |
| Open.P58.Greedy | `Open.P58.Tm.Steps.not_le_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.Steps.pairwise` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.Steps.eqv_of_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.exists_minimal` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.length_filter_le_of_imp` | no | propext, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.length_filter_lt` | no | propext, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.mem_cand` | no | propext |  |
| Open.P58.Greedy | `Open.P58.Tm.greedy` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.exists_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.length_le_of_eqv` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Greedy | `Open.P58.Tm.hasChain_of_base` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.InfiniteRank | `Open.P58.emb_fin_of_top_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.InfiniteRank | `Open.P58.RankSeq.not_scone_sum_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.InfiniteRank | `Open.P58.exists_triple_of_rankExactly` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.InfiniteRank | `Open.P58.exists_triple_infinite_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.triple_infinite_rank` |
| Open.P58.InfiniteRank | `Open.P58.triple_infinite_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.triple_infinite_rank` |
| Open.P58.Inject | `Open.P58.Tm.exists_of_fe_prime_sumL` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.fe_of_cone_cone` | no | (none) |  |
| Open.P58.Inject | `Open.P58.Tm.eqv_of_eqv_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.phi_eq_some` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.mem_Phi_list` | no | propext, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.primeAtom_img` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.dT_le_rem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.rem_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hn` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.yp` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hyv` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hdy` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.h1` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.h2` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hx1` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hx2` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hx3` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hx4` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.vne` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.hvv'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.v'ne` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.low` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.le_v` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.rem_le_v` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.le_rem_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.y_le_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.cone_rem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.cone_not_v` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.img_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.img_not_v` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.img_big` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.x_not_le_img` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.img_reflect` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.atom_cases` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.bad_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.Phi_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.exists_bad` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.cone_in_U` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.v_le_z` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.omx_le_z` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.omx_not` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.le_sC` | no | propext, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.not_eqv_sC` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.c_not_le_s1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.le_of_sC_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.dom_cases` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.s1_spec` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.s2_spec` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.sC_spec` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.fhat_cone` | no | propext |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.fhat_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.s1_ne` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.sC_ne` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.s2_ne` | no | (none) |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.not_eqv_s1_s2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.not_eqv_s1_sC` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.not_eqv_s2_sC` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.fhat_reflect` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Inject | `Open.P58.Tm.SHyp.lemmaS` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.emb_symm_of_surjective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.sigma_sigma_emb'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.sum_sigma_emb'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.congr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.of_isEmpty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.prime` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.map` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.isNF_nf` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Labelled | `Open.P58.IsNF.exists_nf` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.Fam.mk.injEq` | no | propext |  |
| Open.P58.Levels | `Open.P58.Fam.mk.sizeOf_spec` | no | (none) |  |
| Open.P58.Levels | `Open.P58.Fam.mk.inj` | no | (none) |  |
| Open.P58.Levels | `Open.P58.Scattered.of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.Scattered.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.SCone.scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.scattered_pt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.Fam.fin` | no | (none) |  |
| Open.P58.Levels | `Open.P58.lev_good` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.scattered_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.lev_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.exists_equiv_pair_level` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.no_chain_level` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.AtLevel.of_isNF` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.AtLevel.succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.AtLevel.mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.atLevel_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.no_chain_of_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Levels | `Open.P58.exists_equiv_pair_of_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.derived_eq_relDerivedSet` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.iterate_derived_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.scattered_of_iteratedDerivedSet` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.emb_of_limit_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.not_precedes_of_limit_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.not_precedes_limit_rank` |
| Open.P58.LimitRank | `Open.P58.not_precedes_limit_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.not_precedes_limit_rank` |
| Open.P58.LimitRank | `Open.P58.b_limit_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.b_limit_rank` |
| Open.P58.LimitRank | `Open.P58.Cone.iteratedDerivedSet_add_one_eq_empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.Cone.top_mem_iteratedDerivedSet` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.itCone_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.LimitRank | `Open.P58.exists_limit_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Main | `Open.P58.embeds_range_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Main | `Open.P58.precedes_range` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Main | `Open.P58.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.three` |
| Open.P58.ModSmall | `Open.P58.SmallPkg.mk.inj` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.mk.injEq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.mk.sizeOf_spec` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.nonempty_homeomorph_sigma_split` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.cone_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.omega_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.sub_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.scone_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.scone_small_or` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_of_isEmpty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.sigma_emb_L_of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.sigma_emb_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.sigma_small_or` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.L_sum_L` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.L_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.sub_scone_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.scone_Q_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.IsNFs.congr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_or_of_isNF` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.small_emb_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.IsNFs.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.IsNFs.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.IsNFs.of_subset_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.isNFs_subset_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.nfs_tail` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.IsNFs.up` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.ExtN.absorbs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.ExtN.isNFs_subset_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ModSmall | `Open.P58.SmallPkg.ExtN.isNFs_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.Closed.mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.Closed.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.Closed.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.LeftAbs.cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.LeftAbs.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.MFlag.sum_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.MFlag.absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.MFlag.sum_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.MFlag.fin_absorb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.MFlag.emb_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.mcover_cone_step` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.mcover_flag_closed` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Multi | `Open.P58.mcover_closed_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.emb_of_range` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.emb_set_of_forall_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.SCone.isEmbedding_shift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.SCone.shift_mem_tail` | no | propext |  |
| Open.P58.NonEmb | `Open.P58.SCone.compl_tail_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.emb_of_mem_open` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.emb_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.emb_scone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.infinite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.not_emb_finite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.omega_emb_fiber` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.omega_emb_finite_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.omega_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.sum_emb_scone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.Cone.top_of_emb_sum_scone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.emb_away_of_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.sum_self_emb_sigma_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NonEmb | `Open.P58.not_emb_finite_of_infinite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.emb_sum_right_comm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.absorb_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.absorb_of_compl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.compl_slot_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.cap_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.Slots.mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.cap_column` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.exists_absorbing` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.absorb_omega` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.absorb_of_cap` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.split_slot` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.drop_column` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.exists_reduced` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.interval_bound` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.finite_interval` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.no_chain_of_pairs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.exists_equiv_pair_of_normalForm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NormalForm | `Open.P58.no_chain_of_normalForm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.ConeGen.brecOn` | no | (none) |  |
| Open.P58.NotScattered | `Open.P58.emb_of_countable_of_not_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.Cone.not_emb_of_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.not_precedes_of_scattered_of_not_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.not_precedes_of_countable_of_not_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.scattered_of_precedes_of_countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.exists_notMem_closure_of_scattered` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.NotScattered | `Open.P58.scattered_of_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.scattered_of_countable` |
| Open.P58.NotScattered | `Open.P58.b_countable_not_scattered` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.b_countable_not_scattered` |
| Open.P58.Order | `Open.P58.Tm.fe_zero` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_zero` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_pt` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_pt` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_om` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_om` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_sum` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_sum` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_zero` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_pt` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_cone` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_om` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_sum` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_cone_zero` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_cone_pt` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_cone_cone` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_cone_om` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fo_cone_sum` | no | (none) |  |
| Open.P58.Order | `Open.P58.Tm.fe_refl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.fe_trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.fo_trans` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.nonempty_of_fe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.ht_cone_of_nonempty` | no | propext |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_cone` | no | propext |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_of_coneIn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_of_omConeIn` | no | propext |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_aux` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_of_fe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.ht_le_of_fo` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.fe_cone_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Order | `Open.P58.Tm.ht_lt_of_fo_cone_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.ZD.of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.t1Space_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.ZD.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.SCone.isClosed_image_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.SCone.t1Space` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.SCone.zd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Cone.not_cap_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.tw_emb_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.t1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.zd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.homog` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.tower` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.t1_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.zd_mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.not_tw_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.not_cone_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.good_pt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Primes | `Open.P58.Good.ext` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_sumL` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.fe_mem_sumL` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_sum_left` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_sum_right` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fo_self_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_self_om` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fo_om_of_fe` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_cone_of_fe` | no | (none) |  |
| Open.P58.Proper | `Open.P58.Tm.fe_of_mem_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_prime_sum` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.fe_prime_zero` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.exists_atom_of_fe` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.fe_of_atoms` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.primeAtom_of_normal` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.nonempty_of_normal` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.exists_of_fe_cone_sumL` | no | propext |  |
| Open.P58.Proper | `Open.P58.Tm.fe_cone_D_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_D_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Proper | `Open.P58.Tm.fe_dT_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ProperCone | `Open.P58.Tm.fe_atom` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ProperCone | `Open.P58.Tm.atom_or_dT_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.ProperCone | `Open.P58.Tm.inc_of_mem_pairwise` | no | propext |  |
| Open.P58.ProperCone | `Open.P58.Tm.exists_mem_D_of_nonempty` | no | propext, Quot.sound |  |
| Open.P58.ProperCone | `Open.P58.Tm.fe_dT_cone_self` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.rk_zero` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.rk_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.Rk.of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.Rk.countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.zd_of_countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.emb_scone_of_point` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.emb_cone_of_point` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.Rk.emb_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.derived_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.derived_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.iterate_derived_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.iterate_derived_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.inter_closure_iterate_derived` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.rk_of_derived` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.emb_term_of_derived` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.no_chain_finite_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.finite_between_finite_rank` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Rank | `Open.P58.b_finite_rank` | no | propext, Classical.choice, Quot.sound | `ScottishBook58.scottish_book_58.variants.b_finite_rank` |
| Open.P58.RealLine | `Open.P58.isEmbedding_ub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.abs_ub_lt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.lt_level` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.level_lt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.level_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.level_injective` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.realConeMap_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.realConeMap_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.isEmbedding_realConeMap` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.cone_real_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.SCone.emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.sigma_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.sum_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.Pt_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.Sg_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.Nn_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.Ww_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.T0_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.G1_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.G2_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.G3_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.G4_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.G5_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.H1_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.H3_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.RealLine | `Open.P58.AA_emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.rec` | no | (none) |  |
| Open.P58.SCone | `Open.P58.SCone.mk_ne_top` | no | (none) |  |
| Open.P58.SCone | `Open.P58.SCone.mk_injective` | no | propext |  |
| Open.P58.SCone | `Open.P58.SCone.top_mem_tail` | no | (none) |  |
| Open.P58.SCone | `Open.P58.SCone.mk_mem_tail` | no | propext |  |
| Open.P58.SCone | `Open.P58.SCone.lift_top` | no | (none) |  |
| Open.P58.SCone | `Open.P58.SCone.lift_mk` | no | (none) |  |
| Open.P58.SCone | `Open.P58.SCone.isOpen_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.continuous_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.isOpen_tail` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.mem_nhds_top` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.isOpenEmbedding_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.nhds_mk` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.SCone.isEmbedding_lift` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SCone | `Open.P58.isEmbedding_sigma_of_index` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.fe_dT_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.atoms_sumN` | no | propext |  |
| Open.P58.Shorten | `Open.P58.Tm.fe_mem_sumN` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.fe_sumN` | no | propext |  |
| Open.P58.Shorten | `Open.P58.Tm.normal_of_mem_atoms` | no | propext |  |
| Open.P58.Shorten | `Open.P58.Tm.pairwise_atoms_of_normal` | no | propext, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.normal_sumN` | no | propext, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.D_primeAtom` | no | propext |  |
| Open.P58.Shorten | `Open.P58.Tm.fe_dT_of_mem_D` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.mem_D_sumN` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.head_D_sumN` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.ChainHyp.congr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.Base.add_block` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.shorten_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.shorten_chain_many` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.hasChain_of_chain` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Shorten | `Open.P58.Tm.hasChain_interval` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.emb_fin_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.instSubsingletonConePEmpty` | no | (none) |  |
| Open.P58.Small | `Open.P58.subset_Sg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.Nn_emb_Sg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_Nn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_G1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_omega_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_T0` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_T0_Ww_of_not_T0` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_T0_Ww_of_not_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Small | `Open.P58.subset_omega_Ww_G1_of_not_G1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.mk.inj` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.mk.sizeOf_spec` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.mk.injEq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_empty_mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_empty_of_cover` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_empty_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_empty_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_empty_of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.derived_nonempty_of_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SCone.derived_add_one_empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SCone.top_mem_derived` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.exists_strictMono_of_forall` | no | Classical.choice |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.lim` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.nonempty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.zd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.flat_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SmallO.mono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SmallO.emb_real` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SmallO.flat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SmallO.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.SmallO.adm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.omega` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankExactly.sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.r_lt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.mem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.grow` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.cof` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.clopen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.mem_N` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.inter` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.exists_rankSeq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.r_lt_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.r_strictMono` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.cof'` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.Q_derived_empty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.Q_derived_nonempty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.small_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.emb_Q` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.Q_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.scone_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.RankSeq.scone_small_or` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.SmallRank | `Open.P58.pkg_regular` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.instNonemptySCone` | no | (none) |  |
| Open.P58.Spaces | `Open.P58.instInfiniteConeOfTopologicalSpaceOfNonempty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.instInfiniteSigmaNatOfNonempty_funktor` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.emb_of_fin_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.emb_of_nat_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.not_emb_Nn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.not_emb_Sg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.not_emb_T0` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.cone_not_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.not_omega_emb_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Cone.emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.instInfiniteNn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_Ww_emb_Sg` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_Ww_emb_T0` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_Sg_emb_Nn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G4_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_omega_Ww_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G5_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G5_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G5_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G5_emb_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G5_emb_AA_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G1_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H1_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H1_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H1_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H1_emb_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H1_emb_AA_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G3_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G3_emb_G1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_AA` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_H3_emb_AA_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_G3_emb_G2` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_omega_G3_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_omega_G3_sum_H3_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.not_AA_H3_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.Sg_emb_Ww` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.T0_Ww_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.G4_emb_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.G5_emb_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.G1_emb_G3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.H1_emb_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.AA_emb_G4` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.AA_G4_emb_AA_G5` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.AA_G5_emb_AA_H1` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.AA_H1_emb_AA_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.AA_emb_B` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Spaces | `Open.P58.B_emb_AA_H3` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.sigma_sigma_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.sigma_prod_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.sum_sigma_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.sigma_emb_split_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.congr` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.of_isEmpty` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.of_member` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.of_subset_sigma` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.sigma_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.SCone.group_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.SCone.cone_sigma_emb_of_frequently` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.SCone.nonempty_homeomorph_sigma_of_top_notMem` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.of_emb_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.map` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.SCone.gen_split` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Gen.plus` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Plus.omega` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Plus.gen_subset_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Struct | `Open.P58.Plus.gen_subset` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.nonempty_homeomorph_sum_traces` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.nonempty_homeomorph_sigma_traces` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.isEmbedding_sumElim_of_isClopen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.sum_emb_of_isClopen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.emb_sum_of_isClopen` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.SCone.isClopen_tail` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.SCone.range_shift` | no | propext, Quot.sound |  |
| Open.P58.Sub | `Open.P58.SCone.emb_split` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Sub | `Open.P58.SCone.sum_emb` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.zero.sizeOf_spec` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.om.sizeOf_spec` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.sum.injEq` | no | propext |  |
| Open.P58.Terms | `Open.P58.Tm.om.inj` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.sum.sizeOf_spec` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.sum.inj` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.brecOn.eq` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.cone.sizeOf_spec` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.cone.inj` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.pt.sizeOf_spec` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.om.injEq` | no | propext |  |
| Open.P58.Terms | `Open.P58.Tm.cone.injEq` | no | propext |  |
| Open.P58.Terms | `Open.P58.Cone.finEmb_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Cone.emb_sum_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Cone.emb_omega_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Cone.emb_cone_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.omegaCone_finEmb_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.omegaCone_emb_sum_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.omegaCone_emb_omega_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.omegaCone_emb_cone_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.nonempty_iff` | no | propext |  |
| Open.P58.Terms | `Open.P58.Tm.isEmpty_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.subsingleton_cone` | no | (none) |  |
| Open.P58.Terms | `Open.P58.Tm.finite_of_infinite_false` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.Nn_emb_of_infinite` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.coneIn_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.omConeIn_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.dec_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.fe_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Terms | `Open.P58.Tm.fo_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.exists_min_cone` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.nv` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.hn` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.hω` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.wit` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.hK` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.lam_ge` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.stage_zero` | no | propext, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.Stage.round` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.top_cases` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.low6_complete` | no | propext |  |
| Open.P58.Tower | `Open.P58.Tm.top3_complete` | no | (none) |  |
| Open.P58.Tower | `Open.P58.Tm.lam_zero_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P58.Tower | `Open.P58.Tm.hasChain_of_four_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.mul_one_sub_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.ev_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.ev_sum` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.ev_aeval` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.ev_pderiv_term` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.isCompact_cube` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.elim_mem_cube` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.zero_mem_unitCube` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.single_mem_unitCube` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.exists_small_segment` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.exists_front` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.exists_correction` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.ulam_all` | no | propext, Classical.choice, Quot.sound |  |
| Open.P70.Main | `Open.P70.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook70.scottish_book_70` |
| Open.P70.Main | `Open.P70.unit_constants` | no | propext, Classical.choice, Quot.sound | `ScottishBook70.scottish_book_70.variants.unit_constants` |
| Open.P71.Examples | `Open.P71.exists_perm_image_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Examples | `Open.P71.hasDensity_third` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Examples | `Open.P71.exists_image_density` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Examples | `Open.P71.exists_coquetCondition` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Examples | `Open.P71.exists_not_preservesDensity` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Levy | `Open.P71.cntIn_le_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Levy | `Open.P71.levy_group_same_density` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Levy | `Open.P71.levy_group` | no | propext, Classical.choice, Quot.sound | `ScottishBook71.scottish_book_71.variants.levy_group` |
| Open.P71.Necessity | `Open.P71.partialDensity_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.card_filter_union` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.range_eq_union` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.disjoint_range_Ico` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.cnt_add` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.window` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.exists_pairs` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.matching` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.coquet_of_not_hasDensity` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Necessity | `Open.P71.coquet_converse` | no | propext, Classical.choice, Quot.sound | `ScottishBook71.scottish_book_71.variants.coquet_converse` |
| Open.P71.Necessity | `Open.P71.not_coquetCondition_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.halfBlock_pos` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.halfBlock_bounds` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.halfBlock_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.halfBlock_eq_of` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.halfBlock_tri` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.fwd_eq` | no | propext, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.bwd_eq` | no | propext, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.fwd_bounds` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.bwd_bounds` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.bwd_fwd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.fwd_bwd` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.perm_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.perm_inv_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.fwd_lt_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.le_fwd_of_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.coquetCondition_inv` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.mem_three` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.not_coquetCondition_perm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.NotGroup | `Open.P71.not_group` | no | propext, Classical.choice, Quot.sound | `ScottishBook71.scottish_book_71.variants.not_group` |
| Open.P71.Sufficiency | `Open.P71.cnt_succ` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cnt_eq_cntIn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cntIn_union` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cnt_union` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cntIn_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.le_cntIn` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cnt_compl` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.mem_image_symm` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.cnt_image` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.two_mul_cnt_halfSet` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.hasDensity_half` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.close_mono` | no | propext, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.close_mono'` | no | propext, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.balanced_nat` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.balanced` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.stage` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.exists_stages` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.coquet` | no | propext, Classical.choice, Quot.sound | `ScottishBook71.scottish_book_71.variants.coquet` |
| Open.P71.Sufficiency | `Open.P71.preservesDensity_iff` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.answer_eq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P71.Sufficiency | `Open.P71.same_density` | no | propext, Classical.choice, Quot.sound | `ScottishBook71.scottish_book_71.variants.same_density` |
| Open.P72.Main | `Open.P72.sum_mem_smul` | no | propext, Classical.choice, Quot.sound |  |
| Open.P72.Main | `Open.P72.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook72.scottish_book_72` |
| Open.P72.Main | `Open.P72.real` | no | propext, Classical.choice, Quot.sound | `ScottishBook72.scottish_book_72.variants.real` |
| Open.P80.Main | `Open.P80.mem_F_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.mem_F_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.seqs_mem_F_two` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.seqs_notMem_F_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook80.scottish_book_80.parts.a` |
| Open.P80.Main | `Open.P80.compact` | no | propext, Classical.choice, Quot.sound | `ScottishBook80.scottish_book_80.variants.compact` |
| Open.P80.Main | `Open.P80.mem_F_two_of_countable` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.preimage_mem_F_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.eventually_eq_mem_F_one` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.b_literal` | no | propext, Classical.choice, Quot.sound | `ScottishBook80.scottish_book_80.variants.b_literal` |
| Open.P80.Main | `Open.P80.preimage_mem_F` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.iInter_preimage_mem_F` | no | propext, Classical.choice, Quot.sound |  |
| Open.P80.Main | `Open.P80.seqs_notMem_F_of_reductions` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.abs_add_abs_sub` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.abs_bil_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.Tfun_apply` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.norm_sq` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.Tfun_le` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.le_Tfun` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.finrank_Sp` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.finrank_dual` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.not_euclid` | no | propext, Classical.choice, Quot.sound |  |
| Open.P91.Main | `Open.P91.every_dimension` | no | propext, Classical.choice, Quot.sound | `ScottishBook91.scottish_book_91.variants.every_dimension` |
| Open.P91.Main | `Open.P91.main` | no | propext, Classical.choice, Quot.sound | `ScottishBook91.scottish_book_91` |
| P127.ClopenSeparation | `P127.scottish_book_127_of_exists` | no | propext, Classical.choice, Quot.sound |  |
| P127.ClopenSeparation | `P127.scottish_book_133_of_exists` | no | propext, Classical.choice, Quot.sound |  |
| P127.Kulesza | `P127.exists_metricSpace_not_clopenSeparated` | no | propext, Classical.choice, Quot.sound |  |
| P127.Kulesza | `P127.scottish_book_127` | no | propext, Classical.choice, Quot.sound | `ScottishBook127.scottish_book_127` |
| P127.Kulesza | `P127.scottish_book_133` | no | propext, Classical.choice, Quot.sound | `ScottishBook133.scottish_book_133` |
| P13.Rudin | `ScottishBook13CH.aEq_iff` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.aEq_trans` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.aEq_symm` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.exists_step` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.step_spec` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.match_insert_iUnion` | no | propext, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.chain_eq` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.chain_good` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.chain_mono` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.chain_spec` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.match_iUnion_chain` | no | propext, Classical.choice, Quot.sound |  |
| P13.Rudin | `ScottishBook13CH.exists_nonTrivial_autMod` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.cos_eq_sum_bool` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.prod_cos_eq` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.integral_exp_ite` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.integral_prod_cos` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.coeff_eq_zero_of_sum_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.partialN_eq` | no | propext, Classical.choice, Quot.sound |  |
| P130.CosProd | `P130.N_pos` | no | (none) |  |
| P130.CosProd | `P130.N_growth` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.C1_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.sum_f_eq_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.pow_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_y_pow_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.continuous_integral_y_pow_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_Φ_diag` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.unpair_injective` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.continuous_b` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.Φ_eq` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_b_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_y_pow_Φ_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_sum_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_integral_pow_Φ_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_large` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.continuous_g` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.sum_f_eq_g` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_g_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_small` | no | propext, Classical.choice, Quot.sound |  |
| P130.Moments | `P130.integral_pow_sum_f_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.card_cube` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.Hn_cube` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.sum_range_cube` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.abs_sum_sylvester_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.abs_sum_Hn_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.sum_range_sq_unpair` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.Hn_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.sum_cH_f` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.sum_abs_cH` | no | propext, Classical.choice, Quot.sound |  |
| P130.NonSidon | `P130.not_sidon` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.signed_sum_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.integral_prod_cos_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.integral_prod_cos_eq_zero'` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.integral_prod_one_add_cos` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.exp_le_one_add_mul_exp` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.integral_exp_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.pow_le_factorial_mul_exp` | no | propext, Classical.choice, Quot.sound |  |
| P130.OneFamily | `P130.integral_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.fiber_sum_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.split_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_prod_cos_mul` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.N_strictMono` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_cos_mul_cos_nat` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.continuous_u` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.continuous_v` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.continuous_f` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.abs_u_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.abs_v_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.abs_f_le` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_prod_uv` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_u_mul_u` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_v_mul_v` | no | propext, Classical.choice, Quot.sound |  |
| P130.System | `P130.integral_f_mul_f` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.convex_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.isCompact_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.interior_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.center_mem_interior_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.dist_le_of_mem_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.eq_of_mem_interior_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.exists_index_mem_Icc` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.exists_gridSquare_mem` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.gridSquare_subset` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.exists_pieces_gridSquare` | no | propext, Classical.choice, Quot.sound |  |
| P137.Grid | `P137.exists_dense_step` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.eq_zero_of_det_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.segment_diff_left_subset_interior` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.segment_diff_right_subset_interior` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.exists_mem_interior_detSub_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.exists_small_shift` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.disjoint_segment_segment_shift` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.disjoint_segment_shift_segment` | no | propext, Classical.choice, Quot.sound |  |
| P137.TwoSegments | `P137.exists_disjoint_segments` | no | propext, Classical.choice, Quot.sound |  |
| P14.Approx | `ScottishBook14.exists_mvPolynomial_approx` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.rad_pos` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.rad_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.one_lt_scl` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.scl_pos` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.Icc_eq_closedBall` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.pi_Ioo_eq_ball` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.norm_sub_ctr_lt_of_ker_ne` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.tsupport_ker_subset` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.contDiff_mol` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.exists_bound_fderiv_mol` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.contDiff_ker` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.continuous_ker` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.hasCompactSupport_ker` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.continuous_kerD` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.hasDerivAt_ker_line` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.lineDeriv_ker_right` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.hasDerivAt_avg_line` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.lineDeriv_avg` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.lineDeriv_avg_single` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.lineDeriv_const_mul` | no | propext, Classical.choice, Quot.sound |  |
| P14.Average | `ScottishBook14.partialDeriv_avg` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ContDiffBump.mk.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.ker_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.continuous_ker_uncurry` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integral_mol` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integral_ker_right` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integral_ker_left` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integrable_ker_right` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integrable_ker_left` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.lintegral_ker_right` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.lintegral_ker_left_le` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.dist_lt_of_mem_Icc` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.enorm_avg_rpow_le` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.lintegral_avg_rpow_le` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.exists_bound_mol` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.continuous_avg` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.integral_ker_Icc` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.dist_le_of_ker_ne` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.eventually_abs_avg_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.isFiniteMeasure_cube` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.volume_cube` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.eLpNorm_avg_le` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.avg_sub` | no | propext, Classical.choice, Quot.sound |  |
| P14.Convergence | `ScottishBook14.tendsto_eLpNorm_avg_sub` | no | propext, Classical.choice, Quot.sound |  |
| P14.Polynomial | `ScottishBook14.contDiff_eval` | no | propext, Classical.choice, Quot.sound |  |
| P14.Polynomial | `ScottishBook14.avg_eq_avgK` | no | propext, Classical.choice, Quot.sound |  |
| P14.Polynomial | `ScottishBook14.exists_eval_eq_avgK` | no | propext, Classical.choice, Quot.sound |  |
| P14.Polynomial | `ScottishBook14.hasDerivAt_avgK_line` | no | propext, Classical.choice, Quot.sound |  |
| P14.Polynomial | `ScottishBook14.partialDeriv_avgK` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.LT_apply` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.LS_apply` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.injective_LT` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.injective_LS` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.normDet_LS` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.normDet_LT` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.dist_Q_LT` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.dist_Q_LS` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.f_LT` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.f_LS` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.finrank_U` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.lintegral_slanted` | no | propext, Classical.choice, Quot.sound |  |
| P149.Faces | `P149.lintegral_flat` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.norm_U` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.norm_le_two` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.isCompact_sq` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.measure_face_lt_top` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.LX_apply` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.LY_apply` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.abs_le_one_of_mem_K₂` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.frontier_K₂_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.measure_rest_lt_top` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.f_le_two` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.f_le_two_of_mem_rest` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.lintegral_rest_lt_top` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.f_bottom` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.lintegral_bottom` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.lintegral_bottom_lt_top` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.potential_K₂_lt_top` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.face_bottom_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.isOpen_sq'` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.sq'_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.potential_K₁_pos` | no | propext, Classical.choice, Quot.sound |  |
| P149.Finite | `P149.potential_nondegenerate` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.dist_E3` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.σ_Q` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.f_σ` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.lintegral_σ` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.S_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.mem_quarter` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.T_quarters_disjoint` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.measurableSet_triO` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.measurableSet_quarter` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.lintegral_S_le` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.lintegral_T_ge` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.instIsAddHaarMeasureUHausdorffMeasureOfNatReal` | no | propext, Classical.choice, Quot.sound |  |
| P149.Pieces | `P149.lintegral_S_le_T` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.hasDerivAt_tS` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.hasFDerivAt_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.det_Φ'` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.tS_pos` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.Φ_apply` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.tri_subset_image` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.injOn_Φ` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.measurableSet_tri` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.polyY0` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.polyY1` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.poly` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.key_real` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.det_Φ'_pos` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.rT2_pos` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.rS2_pos` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.pointwise` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.measure_tri_diff` | no | propext, Classical.choice, Quot.sound |  |
| P149.Planar | `P149.planar` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.cont` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.cont_max` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.isClosed_K₁` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.isClosed_K₂` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.K₂_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.isBounded_K₁` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.convex_K₁` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.convex_K₂` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.O₁_subset_interior` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.O₂_subset_interior` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.P₀_mem` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.isConvexBody_K₂` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.isConvexBody_K₁` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.K₂_ne` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.not_mem_interior_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.not_mem_interior_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.Q_mem_frontier_K₁` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.Q_mem_frontier_K₂` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.frontier_K₁_diff` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.frontier_K₁_diff_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.T_subset` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.disjoint_T` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.measurableSet_T` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.potential_eq` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.potential_K₁_le` | no | propext, Classical.choice, Quot.sound |  |
| P149.Solid | `P149.not_scottish_book_149` | no | propext, Classical.choice, Quot.sound | `ScottishBook149.scottish_book_149.variants.false_as_stated` |
| P157.ApproxMax | `ScottishBook157.exists_approxMax` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.ofReal_mul_volume_iUnion_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.ofReal_mul_volume_lt_of_lt_dens` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.le_dens_of_ofReal_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.isOpen_bigG` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.bigG_subset` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.IsComp.lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.IsComp.subset` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.IsComp.left_notMem` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.IsComp.right_notMem` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.exists_isComp` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.dens_le_of_isComp` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.le_dens_of_isComp` | no | propext, Classical.choice, Quot.sound |  |
| P157.Covering | `ScottishBook157.ofReal_mul_volume_bigG_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.volume_inter_Ioo_ne_top` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.dens_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.dens_mono` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.dens_le_two_mul` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.DensityZeroAtZero.exists_dens_lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.le_of_forall_dens_ge` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.exists_dens_gt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.not_maximum` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.nullMeasurable_of_approxContinuous` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.exists_levels` | no | propext, Classical.choice, Quot.sound |  |
| P157.Density | `ScottishBook157.exists_level_volume_lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.volume_shift_inter_Ioo` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.volume_inter_Ioo_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.DensityZeroAtZero.tendsto_ennreal` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.DensityZeroAtZero.mono` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.ApproxContinuousAt.approximatelyContinuousAt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.aemeasurable_of_approxContinuous` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.DensityZeroAtZero.volume_compl_Ioo_neg_pos` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.volume_lt_inter_Ioo_pos` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.not_upperRightApproxDerivPos` | no | propext, Classical.choice, Quot.sound |  |
| P157.Levels | `ScottishBook157.exists_level_point` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.Adm.lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.StepOut.adm` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.exists_seq_of_step` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.nested_facts` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.a_lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.lt_b` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.half` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.level` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.adm` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.dens_gt` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.OMalleyOut.dens_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.OMalley | `ScottishBook157.exists_omalley` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.exists_dens_lt_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.exists_Ioo_around` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.c_lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.lt` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.lt_d` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.half` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.level` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.left_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.right_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.dens_ge` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.dens_le` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.StepOut.exceeds` | no | propext, Classical.choice, Quot.sound |  |
| P157.Step | `ScottishBook157.exists_step` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.termAcc_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.termAcc_two_mul` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.initAcc_add_of_termAcc` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.initAcc_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.initAcc_add` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.isClosed_initAcc` | no | propext, Classical.choice, Quot.sound |  |
| P28.Accessible | `P28.eq_univ_or_eq_range_of_isClosed` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.rearrSums_zero` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.rearrSums_of_summable` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.infinite_pos` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.infinite_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.finite_nonzero_of_bounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Bounded | `P28.rearrSums_bounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.rearrSums_comp` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.cesaroMean_add` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.tendsto_cesaroMean_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.sum_range_partialSum_eq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.tendsto_partialSum_div` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.tendsto_cesaroMean_comp_of_summable` | no | propext, Classical.choice, Quot.sound |  |
| P28.Cesaro | `P28.rearrSums_add_of_summable` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dense | `P28.posDense_comp_rot` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dense | `P28.exists_shift_step` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dense | `P28.mem_rearrSums_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dense | `P28.hasGaps_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dense | `P28.denseTermsClaim` | no | propext, Classical.choice, Quot.sound |  |
| P28.DenseWindows | `P28.abs_sum_Ico_partialSum_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.DenseWindows | `P28.posDense_of_not_hasGaps` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.St.mk.inj` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.St.mk.sizeOf_spec` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.St.mk.injEq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.inv_init` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.Inv.u_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.inv_nxt` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.st_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.step_cases` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.D_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.s_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.s_eq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.D_eq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.cesaroMean_arr` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.inv_st` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.pos_eq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.mono_counters` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.ip_mono` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.ineg_mono` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.iz_mono` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.N_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.ip_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.ineg_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.N_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.h_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.iz_unbounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.h_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.counters_succ_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.run_succ_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.run_block` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.pos_run_of_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.arr_injective` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.arr_surjective` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.h_le_sqrt` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.abs_D_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.tendsto_D_div` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.not_hasGaps_arr` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.Dwell.exists_perm` | no | propext, Classical.choice, Quot.sound |  |
| P28.Dwell | `P28.exists_perm_not_hasGaps_of_bounded` | no | propext, Classical.choice, Quot.sound |  |
| P28.Gaps | `P28.tendsto_partialSum_of_gaps` | no | propext, Classical.choice, Quot.sound |  |
| P28.Gaps | `P28.initAcc_of_hasGaps` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.tendsto_mean_of_stages` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.sum_map_eq_of_subset` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.exists_finset_chain` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.exists_zero_block` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.chain_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.nodup_newPart` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.nodup_chain` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.prefix_chain` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.subset_newPart` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.subset_chain_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.mem_chain_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.length_chain_succ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.length_newPart_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Greedy | `P28.mem_rearrSums_of_initAcc` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.progPat_block` | no | propext, Quot.sound |  |
| P28.Progression | `P28.sum_progPat_block` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.sum_range_progPat` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.sum_range_progPat_add_two` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.two_pow_le_abs_progPat` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.abs_progSeries_ge` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.sum_progSeries` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.infinite_zero_progSeries` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.exists_abs_le_of_tendsto_cesaroMean` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.hasGaps_progSeries` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.mem_range_of_initAcc_progSeries` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.rearrSums_progSeries` | no | propext, Classical.choice, Quot.sound |  |
| P28.Progression | `P28.exists_rearrSums_eq_range` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.Q_lt_P_of_lt` | no | propext, Quot.sound |  |
| P28.Rotate | `P28.le_Q_self` | no | (none) |  |
| P28.Rotate | `P28.le_Q_bIdx` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.bIdx_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.lt_of_lt_bIdx` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.bIdx_eq` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotFun_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotInv_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.bIdx_rotFun` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.bIdx_rotInv` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotInv_rotFun` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotFun_rotInv` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotPerm_apply` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.bIdx_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.sum_range_rotFun_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.sum_range_rotFun_of_not_mem` | no | propext, Classical.choice, Quot.sound |  |
| P28.Rotate | `P28.rotInv_eq_or_mem` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.rotPerm.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.psBound_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.abs_le_psBound` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.abs_sum_le_psBound` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.tendsto_psBound_div` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.abs_sum_Ico_le` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.rot_hQP` | no | (none) |  |
| P28.Shift | `P28.partialSum_rot_block` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.sum_Ico_partialSum_rot` | no | propext, Classical.choice, Quot.sound |  |
| P28.Shift | `P28.tendsto_cesaroMean_rot` | no | propext, Classical.choice, Quot.sound |  |
| P28.SlowBlocks | `P28.exists_slow_blocks` | no | propext, Classical.choice, Quot.sound |  |
| P28.Small | `P28.summable_of_nonneg_of_tendsto_cesaroMean` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.posSmall_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.posSmall_mono` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.cesaroMean_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.mem_rearrSums_neg` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.initAcc_of_not_summable` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.not_summable_negPart` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.rearrSums_eq_univ_of_infinite_zero` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.exists_summable_sub_infinite_zero` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.rearrSums_eq_univ_of_posSmall` | no | propext, Classical.choice, Quot.sound |  |
| P28.SmallTerms | `P28.smallTermsClaim` | no | propext, Classical.choice, Quot.sound |  |
| P28.Sparse | `P28.HasGaps.infinite_zero` | no | propext, Classical.choice, Quot.sound |  |
| P28.Sparse | `P28.infinite_zero_of_comp` | no | propext, Classical.choice, Quot.sound |  |
| P28.Sparse | `P28.rearrSums_eq_initAcc` | no | propext, Classical.choice, Quot.sound |  |
| P28.Sparse | `P28.rearrSums_eq_univ_or_zmultiples` | no | propext, Classical.choice, Quot.sound |  |
| P28.Synthesis | `P28.image_add_univ` | no | propext, Classical.choice, Quot.sound |  |
| P28.Synthesis | `P28.rearrSums_eq_range_of_claims` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.two_pow_add_eq` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.det2_V₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.θ_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.θ_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_sub_θ_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_det2_V₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.θ_sub_ne` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_det2_V₀_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_θ_sub` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.two_pow_sub_inj` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_det2_V₀_inj` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.det2_map` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_coord_le_norm` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Base | `ScottishBook41.Fin.abs_det2_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.abs_sg` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.sg_mul_self` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.sg_not` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.vert_neg` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.δ_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.δ_sub` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.norm_δ_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.norm_δ_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.dist_le_of_δ` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.V_sub_V` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.V_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.norm_V₀_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.norm_vert_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.norm_vert_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.det2_self` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.det2_comm` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.cramer` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.abs_det2_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.k₀_ne_k₁` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.abs_D₀_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.V_k₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.V_k₁` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Family | `ScottishBook41.Fin.convexHull_vert_mem_nhds` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.ψ_apply` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.u_sq` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.u_injective` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.ψ_self` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.abs_u_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.abs_ψ_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.norm_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.exists_gap` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.g₀_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.g₀_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.ψ_u_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.norm_u_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.ψ_vert_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.norm_vert_sub_vert` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.A_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Match | `ScottishBook41.Fin.exists_match` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Rigid | `ScottishBook41.Fin.rigid` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.exists_beta` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.exists_gamma` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.β_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.β_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.γ_pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.γ_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.pos` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.lt_quarter` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.small` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.gap` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.beta` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.e_beta` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.e_gamma` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.Good.toSmall` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.V_eq_vert` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.norm_V_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.abs_det2_V_sub_d₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.exists_three` | no | propext, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.rigid_step` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.sep_small` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.exists_good` | no | propext, Classical.choice, Quot.sound |  |
| P41.Fin.Sep | `ScottishBook41.Fin.separated` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.exists_match` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.exists_vertex_map` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.check` | no | propext |  |
| P41.Match | `ScottishBook41.Octagon.vx_t₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.vy_t₀` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.vx_near` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.vy_near` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.lin_approx` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.natAbs_lt_of_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.index_cases` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.norm_comb_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.vert_two` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.vert_three` | no | propext, Classical.choice, Quot.sound |  |
| P41.Match | `ScottishBook41.Octagon.separated` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.ψ₀_apply` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.vert_neg` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.smul_mem_convexHull` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.convexHull_vert_mem_nhds` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.InBox.bounds` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.norm_fin_two_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.sharp_coord` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.sharp` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.ψ₀_vert_self` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.norm_vert_le` | no | propext, Classical.choice, Quot.sound |  |
| P41.Octagon | `ScottishBook41.Octagon.sep` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.rowSet_subset` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.exists_row` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.tendsto_rowLevel` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.mat_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.summable_mat` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.tsum_mat` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.row_sub` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.abs_row_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.rows_of_cesaroDev` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.cesaroDev_of_rows` | no | propext, Classical.choice, Quot.sound |  |
| P5.Bounded | `SB5.matrixSums_mat_iff` | no | propext, Classical.choice, Quot.sound |  |
| P5.Statistical | `SB5.hasDensityOne_iff` | no | propext, Classical.choice, Quot.sound |  |
| P5.Statistical | `SB5.cesaroDev_eq` | no | propext, Classical.choice, Quot.sound |  |
| P5.Statistical | `SB5.asymp_of_cesaroDev` | no | propext, Classical.choice, Quot.sound |  |
| P5.Statistical | `SB5.cesaroDev_of_asymp` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.append_not_mem` | no | propext |  |
| P52.Branch | `ScottishBook52.F_eq_zero_of_not_mem` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.differentiable_F_nil` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.child_right_le_child_left` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.left_pref_mono` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.right_pref_anti` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.left_le_right_pref` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.width_pref_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.tendsto_width_pref` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.bddAbove_left_pref` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.left_le_branchPoint` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.branchPoint_le_right` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.branchPoint_mem_Ioo` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.F_pref_succ` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.F_nil_branchPoint_eq` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.F_nil_branchPoint` | no | propext, Classical.choice, Quot.sound |  |
| P52.Branch | `ScottishBook52.not_differentiableAt_branchPoint` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.φ_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.φ_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.φ_mid` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.φ_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.contDiff_φ` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.differentiable_φ` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.term_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.term_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.term_le_φ` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.term_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.term_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.differentiable_term` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.summable_term` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.F_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.F_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.F_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.le_F` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.F_eq` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.F_child_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.hasSum_half_succ` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.summable_F_children` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.tsum_children_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Bumps | `ScottishBook52.differentiable_F_of_children` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.ρ_nil` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.ρ_cons` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.ρ_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.ρ_le_one` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.node_append` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.node_append_singleton` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.left_append_singleton` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.width_append_singleton` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.foldl_step_snd` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.foldl_step_mem` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.width_pos` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.width_append` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.left_le_left_append` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.right_append_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.left_nil` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.width_nil` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.quarter_le_left` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.right_le_three_quarters` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.child_right_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.child_right_le_three_eighths` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.hasSum_eighth` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.sum_rho_le_aux` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.sum_rho_le` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.summable_rho` | no | propext, Classical.choice, Quot.sound |  |
| P52.Geometry | `ScottishBook52.tsum_rho_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.ofReal_intervalIntegral_le_lintegral` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.lineDeriv_pt` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.abs_lineDeriv_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.iter_le_graphArea` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.abs_saw_succ_half_sub` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.mem_mid` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.mid_subset` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.not_mem_mid_of_ne` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.volume_mid` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.inner_ge` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.graphArea_ge` | no | propext, Classical.choice, Quot.sound |  |
| P53.Area | `ScottishBook53.lebesgueGraphArea_F` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.saw_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.saw_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.saw_intCast` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.saw_add_half` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.abs_saw_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.lipschitzWith_saw` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.tent_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.tent_le_one` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.tent_eq_zero_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.tent_eq_zero_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.tent_ge_half` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.abs_tent_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.continuous_tent` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.continuous_saw` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.lipschitzWith_of_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.term_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.term_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.lipschitzWith_coord` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.abs_coord_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.abs_term_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.exists_lipschitzWith_term` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.continuous_term` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.summable_term` | no | propext, Classical.choice, Quot.sound |  |
| P53.Construction | `ScottishBook53.continuous_F` | no | propext, Classical.choice, Quot.sound |  |
| P53.Paths | `ScottishBook53.sqrt_add_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Paths | `ScottishBook53.dist_graphPt_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.Paths | `ScottishBook53.dist_le_dist_graphPt` | no | propext, Classical.choice, Quot.sound |  |
| P53.Paths | `ScottishBook53.eVariationOn_id_Icc` | no | propext, Classical.choice, Quot.sound |  |
| P53.Paths | `ScottishBook53.joinIn_segment` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.pt_zero` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.pt_one` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.eq_pt` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.dist_pt_pt` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.dist_pt_pt_same_y` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.dist_pt_pt_same_x` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.pt_mem_unitSquare` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.segment_coord` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.segment_subset_unitSquare` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.lipschitzOnWith_of_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.joinIn_segment'` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.term_eq_zero_of_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.term_eq_zero_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.two_pow_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.F_eq_term` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.F_eq_zero_of_y_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.F_eq_zero_vertical` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.F_eq_G` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.abs_G_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.one_lt_two_pow_mul_of_half_pow_lt` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.two_pow_mul_le_one_of_le_half_pow` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.joinIn_self` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.descent` | no | propext, Classical.choice, Quot.sound |  |
| P53.ShortArcs | `ScottishBook53.shortArcs_F` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.measurable_walshFun` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.abs_walshFun_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.memLp_walshFun` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.walshVec_ae_eq` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_abs_walshVec_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.integral_indicator_Ico_eq_intervalIntegral` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_uIoc_of_ae_Ioo` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_walshVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.integral_comp_sub_start` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_walshVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.exists_ae_eq_const_of_inner_walshVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_eq_zero_of_forall_inner_walshVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.walshVec_ae_eq_zero_of_notMem` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_walshVec_eq_zero_of_ae` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_walshVec_walshVec_of_disjoint` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.abs_inner_walshVec_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_pool` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_abs_pool_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_eq_zero_of_forall_inner_pool` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellLen_pos` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_add_cellLen` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.two_thirds_le_cellStart` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_lt_one` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_add_cellLen_le_one` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_mono` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.sqrt_cellLen` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_abs_cellVec_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.abs_inner_cellVec_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_cellVec_cellVec_of_ne` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_cellVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_pool_cellVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.exists_ae_eq_const_of_inner_cellVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.ae_eq_zero_of_forall_inner_cellVec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.gvecCoef_succ` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.gvecCoef_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_cellVec_pair` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.summable_gvecCoef_smul` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.hasSum_inner_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_gvec_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_cellVec_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_cellVec_succ_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_pool_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_vvec_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellVec_mem_aeBoundedSubmodule` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.vvec_mem_aeBoundedSubmodule` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_cellVec_succ_vvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_pool_vvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.vvec_eq_vflat` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_famTwo` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.span_famTwo` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.span_vflat_le_aeBoundedSubmodule` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_eq_zero_of_mem_span_vflat` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.famTwo_mem_span` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_famOne` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.orthonormal_famE` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.inner_famE_pool` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.famE_bounded` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.span_famE` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.mem_orthogonal_span_famE_pool_iff` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.gvec_mem_orthogonal` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.linearIndependent_gvec` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.not_finiteDimensional_orthogonal_span_famE_pool` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.cellStart_zero` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.eq_zero_of_mem_orthogonal_of_boundedBy` | no | propext, Classical.choice, Quot.sound |  |
| P86.Kazarian | `ScottishBook86.Kazarian.exists_kazarian` | no | propext, Classical.choice, Quot.sound | `ScottishBook86.scottish_book_86.variants.kazarian` |
| P86.Kazarian | `ScottishBook86.scottish_book_86.variants.kazarian` | no | propext, Classical.choice, Quot.sound | `ScottishBook86.scottish_book_86.variants.kazarian` |
| P86.Walsh | `ScottishBook86Walsh.sum_range_mul_div` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_range_two_mul` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.wd_two_mul` | no | propext, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.wd_two_mul_add_one` | no | propext, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_wd` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_wd_mul_wd` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_wd_div_mul_wd` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.cell_eq_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.cell_div` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.integral_step` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.row_lt` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.eq_of_lvl_row` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.lvl_two_pow_add` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.row_two_pow_add` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.walsh_zero` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.walsh_eq_W` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.abs_walsh_le` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_W_mul_W_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.sum_W_mul_W` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.integral_walsh_mul_walsh` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.integral_walsh_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.eq_zero_of_sum_walshSign` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.walsh_two_pow_add` | no | propext, Classical.choice, Quot.sound |  |
| P86.Walsh | `ScottishBook86Walsh.integral_cell_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| P96.Kallman | `ScottishBook96.Kallman.isTopologicalGroup_pointwise` | no | propext, Classical.choice, Quot.sound |  |
| P96.Kallman | `ScottishBook96.Kallman.polishSpace_pointwise` | no | propext, Classical.choice, Quot.sound |  |
| P96.Kallman | `ScottishBook96.scottish_book_96_variants_kallman` | no | propext, Classical.choice, Quot.sound | `ScottishBook96.scottish_book_96.variants.kallman` |
| P96.LocallyCompact | `ScottishBook96.LocallyCompact.hypotheses_bot` | no | propext, Classical.choice, Quot.sound |  |
| P96.LocallyCompact | `ScottishBook96.scottish_book_96_variants_locally_compact` | no | propext, Classical.choice, Quot.sound | `ScottishBook96.scottish_book_96.variants.locally_compact` |
| ScottishBook10 | `ScottishBook10.pointwiseSeqContinuous_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10 | `ScottishBook10.scottish_book_10` | no | propext, Classical.choice, Quot.sound | `ScottishBook10.scottish_book_10` |
| ScottishBook100 | `ScottishBook100.Good.of_homeomorph` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook100 | `ScottishBook100.good_radial` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook100 | `ScottishBook100.good_infty` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook100 | `ScottishBook100.good_of_infty_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook100 | `ScottishBook100.scottish_book_100` | no | propext, Classical.choice, Quot.sound | `ScottishBook100.scottish_book_100` |
| ScottishBook101 | `ScottishBook101.isInfinitelyTransitive_piecewiseMonoSubgroup` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.sqrt_eq_of_mem_block` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.rev_of_block` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.mem_block_sqrt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.rev_rev` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.revPerm_notMem_piecewiseMonoSubgroup` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.scottish_book_101` | no | propext, Classical.choice, Quot.sound | `ScottishBook101.scottish_book_101` |
| ScottishBook101 | `ScottishBook101.preimage_code` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.code_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.code_infinite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.code_compl_infinite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook101 | `ScottishBook101.scottish_book_101.variants.card` | no | propext, Classical.choice, Quot.sound | `ScottishBook101.scottish_book_101.variants.card` |
| ScottishBook101 | `ScottishBook101.mem_piecewiseMonoSubgroup_of_finite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook103 | `ScottishBook103.scottish_book_103` | no | propext, Classical.choice, Quot.sound | `ScottishBook103.scottish_book_103` |
| ScottishBook103 | `ScottishBook103.scottish_book_103_variants_compact` | no | propext, Classical.choice, Quot.sound | `ScottishBook103.scottish_book_103.variants.compact` |
| ScottishBook103SecondCountable | `ScottishBook103SecondCountable.exists_embedding` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook103SecondCountable | `ScottishBook103SecondCountable.scottish_book_103_variants_second_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook103.scottish_book_103.variants.second_countable` |
| ScottishBook106 | `ScottishBook106.iv_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.iv_two_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.iv_two_mul_add_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.iv_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.volume_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.S_split` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.S_disjoint` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.coeFn_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.e_split` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.norm_e_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.tendsto_norm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_sum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.not_isInt_half` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.isInt_term` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.partial_A` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.partial_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.tendsto_A` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.tendsto_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook106 | `ScottishBook106.scottish_book_106` | no | propext, Classical.choice, Quot.sound | `ScottishBook106.scottish_book_106` |
| ScottishBook106FiniteDim | `ScottishBook106FiniteDim.scottish_book_106.variants.finite_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook106.scottish_book_106.variants.finite_dimensional` |
| ScottishBook108 | `ScottishBook108.scottish_book_108` | no | propext, Classical.choice, Quot.sound | `ScottishBook108.scottish_book_108` |
| ScottishBook108 | `ScottishBook108.scottish_book_108_linear` | no | propext, Classical.choice, Quot.sound | `ScottishBook108.scottish_book_108.variants.linear` |
| ScottishBook108 | `ScottishBook108.scottish_book_108_complex` | no | propext, Classical.choice, Quot.sound | `ScottishBook108.scottish_book_108.variants.complex` |
| ScottishBook109 | `ScottishBook109.const_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook109 | `ScottishBook109.add_const_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook109 | `ScottishBook109.mem_of_hasDerivAt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook109 | `ScottishBook109.scottish_book_109` | no | propext, Classical.choice, Quot.sound | `ScottishBook109.scottish_book_109` |
| ScottishBook10General | `ScottishBook10General.ulam_of_property` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10General | `ScottishBook10General.ulam_of_card_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10General | `ScottishBook10General.property_of_ulam` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10General | `ScottishBook10General.scottish_book_10.variants.iff_ulam_nonmeasurable` | no | propext, Classical.choice, Quot.sound | `ScottishBook10.scottish_book_10.variants.iff_ulam_nonmeasurable` |
| ScottishBook10General | `ScottishBook10General.scottish_book_10.variants.card_le_continuum` | no | propext, Classical.choice, Quot.sound | `ScottishBook10.scottish_book_10.variants.card_le_continuum` |
| ScottishBook10_1 | `ScottishBook10_1.not_tsum_le_of_dim_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10_1 | `ScottishBook10_1.det_repr_of_orientation_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook10_1 | `ScottishBook10_1.scottish_book_10_1_proper` | no | propext, Classical.choice, Quot.sound | `ScottishBook10_1.scottish_book_10_1.variants.proper` |
| ScottishBook10_1 | `ScottishBook10_1.scottish_book_10_1` | no | propext, Classical.choice, Quot.sound | `ScottishBook10_1.scottish_book_10_1` |
| ScottishBook111 | `ScottishBook111.countablyInFG_homeomorph` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111.variants.homeomorph` |
| ScottishBook111 | `ScottishBook111.scottish_book_111_homeomorph` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111.variants.homeomorph` |
| ScottishBook111 | `ScottishBook111.scottish_book_111` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111` |
| ScottishBook111Perm | `ScottishBook111Perm.countablyInFG_perm` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111.variants.perm` |
| ScottishBook111Perm | `ScottishBook111Perm.scottish_book_111_perm` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111.variants.perm` |
| ScottishBook111Perm | `ScottishBook111Perm.scottish_book_111_uncountable` | no | propext, Classical.choice, Quot.sound | `ScottishBook111.scottish_book_111.variants.uncountable` |
| ScottishBook112 | `ScottishBook112.swapPair_involutive` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.swapPair_swapPair` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.swapPair_div` | no | propext, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.swapPair_ne` | no | propext, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.π_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.π_inv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.σK_involutive` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.conj_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.isConj_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.swap_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112 | `ScottishBook112.scottish_book_112` | no | propext, Classical.choice, Quot.sound | `ScottishBook112.scottish_book_112` |
| ScottishBook112Finite | `ScottishBook112.Hol8.mk.inj` | no | (none) |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.mk.sizeOf_spec` | no | (none) |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.mk.injEq` | no | propext |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.ext_iff` | no | (none) |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.ext` | no | (none) |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.u_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.u_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.add_self_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.z_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.z_add_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.phiFun_phiFun` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.phi_isConj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.Hol8.phi_not_inner` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook112Finite | `ScottishBook112.scottish_book_112.variants.finite` | no | propext, Classical.choice, Quot.sound | `ScottishBook112.scottish_book_112.variants.finite` |
| ScottishBook113 | `Homeomorph.neg.congr_simp` | no | (none) |  |
| ScottishBook113 | `ScottishBook113.continuous_symm_of_bijective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.eq_const_of_comp_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.F_const` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.F_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.bijective_eval` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.scottish_book_113` | no | propext, Classical.choice, Quot.sound | `ScottishBook113.scottish_book_113` |
| ScottishBook113 | `ScottishBook113.continuous_conj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.conj_comp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook113 | `ScottishBook113.scottish_book_113_literal` | no | propext, Classical.choice, Quot.sound | `ScottishBook113.scottish_book_113.variants.literal` |
| ScottishBook113 | `ScottishBook113.scottish_book_113_no_continuity` | no | propext, Classical.choice, Quot.sound | `ScottishBook113.scottish_book_113.variants.no_continuity` |
| ScottishBook114Circle | `ScottishBook114Circle.rad_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.norm_L_exp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.norm_spiral` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.normalize_spiral` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.continuous_rad` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.continuous_spiral` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.injective_spiral` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.tendsto_val_cocompact` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.tendsto_cocompact_of_val` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.tendsto_rad` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.clusterSet_spiral` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.isDiscrete_range_intCast` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.not_uniformlyHomotopic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook114Circle | `ScottishBook114Circle.scottish_book_114.variants.circle` | no | propext, Classical.choice, Quot.sound | `ScottishBook114.scottish_book_114.variants.circle` |
| ScottishBook115 | `ScottishBook115.not_denseOrbit_of_invariant` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook115 | `ScottishBook115.scottish_book_115_line` | no | propext, Classical.choice, Quot.sound | `ScottishBook115.scottish_book_115.variants.line` |
| ScottishBook115 | `ScottishBook115.denseOrbit_denseFullOrbit` | no | propext, Classical.choice, Quot.sound | `ScottishBook115.DenseOrbit.denseFullOrbit` |
| ScottishBook116 | `MeasureTheory.ProbabilityMeasure.haar.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.range_pair` | no | propext, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.walk_eq` | no | propext |  |
| ScottishBook116 | `ScottishBook116.sum_sub_Pu` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.W_flip` | no | propext, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.D_flip_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.D_flip_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.abs_D_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.measurable_flip` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.coin_map_flip` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.integral_comp_flip` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.measurable_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.measurable_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.instIsProbabilityMeasureForallNatBoolCoin_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.ae_tendsto_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.A_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.abs_le_norm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.abs_A_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.tendsto_A_of_dense` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.tendsto_A_walk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.scottish_book_116` | no | propext, Classical.choice, Quot.sound | `ScottishBook116.scottish_book_116` |
| ScottishBook116 | `IsOpen.exists_isOpen_measure_frontier_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook116 | `ScottishBook116.scottish_book_116.variants.dense` | no | propext, Classical.choice, Quot.sound | `ScottishBook116.scottish_book_116.variants.dense` |
| ScottishBook116 | `ScottishBook116.scottish_book_116.variants.ae_pair` | no | propext, Classical.choice, Quot.sound | `ScottishBook116.scottish_book_116.variants.ae_pair` |
| ScottishBook117 | `ScottishBook117.factor_ge` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.factor_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.abs_X_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.abs_X_ge` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_eq_zero_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.continuous_X` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.hasDerivAt_X` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_apply_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_apply_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_apply_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_eq_zero_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.continuous_P` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.norm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.e_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_eq_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.hasDerivAt_P` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.nrm_smul_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.nrm_smul_of_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.continuousAt_nrm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.nrm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.hasOrientedTangentAt_of_hasDerivAt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.tendsto_ratio` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.tangent_half` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.tangent_γ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.continuous_coord` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.P_eq_P_sqrt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.X_b` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.a_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.a_le_b` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.exists_b_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.exp_pi_div_four_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.key_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.continuous_γ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.injective_γ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook117 | `ScottishBook117.scottish_book_117_noninjective` | no | propext, Classical.choice, Quot.sound | `ScottishBook117.scottish_book_117.variants.noninjective` |
| ScottishBook117 | `ScottishBook117.scottish_book_117` | no | propext, Classical.choice, Quot.sound | `ScottishBook117.scottish_book_117` |
| ScottishBook118 | `ScottishBook118.natAbs_det_le_maxDet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook118 | `ScottishBook118.exists_maxDet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook118 | `ScottishBook118.scottish_book_118.variants.hadamard_bound` | no | propext, Classical.choice, Quot.sound | `ScottishBook118.scottish_book_118.variants.hadamard_bound` |
| ScottishBook118 | `ScottishBook118.factorial_le_maxDet_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook118 | `ScottishBook118.scottish_book_118.variants.log_asymptotic` | no | propext, Classical.choice, Quot.sound | `ScottishBook118.scottish_book_118.variants.log_asymptotic` |
| ScottishBook118 | `ScottishBook118.signMatrix_walsh` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook118 | `ScottishBook118.scottish_book_118.variants.clements_lindstrom` | no | propext, Classical.choice, Quot.sound | `ScottishBook118.scottish_book_118.variants.clements_lindstrom` |
| ScottishBook121 | `ScottishBook121.Mb_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.Mb_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.lt_two_mul_Mb` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.succ_le_car` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.Mb_le_car` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.car_succ` | no | propext |  |
| ScottishBook121 | `ScottishBook121.blk_unique` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.le_blkStart` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.a_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.b_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.S_blk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.abs_avg_sub_cos_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.stage_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.exists_pair` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.cast_blkStart_add_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.not_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.a_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.b_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.Mb_gt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.summable_coeff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.scottish_book_121` | no | propext, Classical.choice, Quot.sound | `ScottishBook121.scottish_book_121` |
| ScottishBook121 | `ScottishBook121.blkIdx_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.summable_sq_div_log` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook121 | `ScottishBook121.scottish_book_121.variants.log` | no | propext, Classical.choice, Quot.sound | `ScottishBook121.scottish_book_121.variants.log` |
| ScottishBook122 | `ScottishBook122.scottish_book_122` | no | propext, Classical.choice, Quot.sound | `ScottishBook122.scottish_book_122` |
| ScottishBook123 | `ScottishBook123.D_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.D_neg_R_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.D_R_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.D_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.D_strict` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.continuousAt_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.continuousAt_D_sph` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.exists_root_fun` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.continuous_Δ_comp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.exists_bisect` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.ham_sandwich` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.ham_sandwich_of_ne_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook123 | `ScottishBook123.scottish_book_123.variants.three` | no | propext, Classical.choice, Quot.sound | `ScottishBook123.scottish_book_123.variants.three` |
| ScottishBook123General | `ScottishBook123General.scottish_book_123` | no | propext, Classical.choice, Quot.sound | `ScottishBook123.scottish_book_123` |
| ScottishBook124 | `ScottishBook124.indicator_mul_indicator` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook124 | `ScottishBook124.abs_lap_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook124 | `ScottishBook124.mul_lap_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook124 | `ScottishBook124.tendsto_mul_lap` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook124 | `ScottishBook124.ae_eq_zero_Icc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook124 | `ScottishBook124.scottish_book_124` | no | propext, Classical.choice, Quot.sound | `ScottishBook124.scottish_book_124` |
| ScottishBook126 | `ScottishBook126.instIsProbabilityMeasureRealμ₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook126 | `ScottishBook126.intervalIntegral_eq_integral_μ₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook126 | `ScottishBook126.scottish_book_126_variants_probability` | no | propext, Classical.choice, Quot.sound | `ScottishBook126.scottish_book_126.variants.probability` |
| ScottishBook126 | `ScottishBook126.scottish_book_126_variants_measurable` | no | propext, Classical.choice, Quot.sound | `ScottishBook126.scottish_book_126.variants.measurable` |
| ScottishBook126 | `ScottishBook126.scottish_book_126` | no | propext, Classical.choice, Quot.sound | `ScottishBook126.scottish_book_126` |
| ScottishBook126 | `ScottishBook126.scottish_book_126_variants_finite_variance` | no | propext, Classical.choice, Quot.sound | `ScottishBook126.scottish_book_126.variants.finite_variance` |
| ScottishBook127 | `ScottishBook127.scottish_book_127_separable` | no | propext, Classical.choice, Quot.sound | `ScottishBook127.scottish_book_127.variants.separable` |
| ScottishBook13 | `ScottishBook13.aEq_refl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.finite_F₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.isHomMod_F₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.not_isTrivial_F₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.scottish_book_13` | no | propext, Classical.choice, Quot.sound | `ScottishBook13.scottish_book_13` |
| ScottishBook13 | `ScottishBook13.mem_hyperfilter_of_aEq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.aEq_of_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.isHomMod_Fᵤ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.not_induced_Fᵤ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook13 | `ScottishBook13.scottish_book_13.variants.preimage` | no | propext, Classical.choice, Quot.sound | `ScottishBook13.scottish_book_13.variants.preimage` |
| ScottishBook130 | `ScottishBook130.isBoundedONS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook130 | `ScottishBook130.isLacunary` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook130 | `ScottishBook130.scottish_book_130` | no | propext, Classical.choice, Quot.sound | `ScottishBook130.scottish_book_130` |
| ScottishBook132 | `ScottishBook132.measurable_decode` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook132 | `ScottishBook132.scottish_book_132` | no | propext, Classical.choice, Quot.sound | `ScottishBook132.scottish_book_132` |
| ScottishBook133 | `ScottishBook133.scottish_book_133_separable` | no | propext, Classical.choice, Quot.sound | `ScottishBook133.scottish_book_133.variants.separable` |
| ScottishBook134 | `ScottishBook134.continuous_tent` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.tent_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.tent_half` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.tent_iterate_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.Q_iterate` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.Q_antitone` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.KnSet_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isClosed_Q` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isCompact_Q` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isConnected_Q` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isCompact_KnSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isConnected_KnSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.d_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.zero_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.K_iterate` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.Full.pred` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.eq_univ_of_full` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.tent_surj_of` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.continuous_proj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.pt_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.pt_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.aux` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.indecomposable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.isConnected_compl_prod` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.decomposable_prod` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook134 | `ScottishBook134.scottish_book_134` | no | propext, Classical.choice, Quot.sound | `ScottishBook134.scottish_book_134` |
| ScottishBook135 | `ScottishBook135.unicoherent_of_lifts` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.rank_V` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.norm_sq_V` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.mem_S1` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.ψ_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.ψ_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.ψ_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.N_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.ψ_N` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.eq_pole` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_F` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.F_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.F_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_π` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.surjective_π` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.compact_Sph` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isQuotientMap_π` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.eq_or_anti` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.π_inl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.π_inr` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.lift_Y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.S2_mem_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.X_mem_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isCompact_S2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isCompact_X` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.instCompactSpaceElemVX` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isConnected_S2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.instConnectedSpaceElemVX` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_σ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.surjective_σ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.instLocallyConnectedSpaceElemVX` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.not_unicoherent_X` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.surjective_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.continuous_negX` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.X_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.f_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isOpenMap_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.isLocalHomeomorph_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.instConnectedSpaceElemForallFinOfNatNatForallRealY` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook135 | `ScottishBook135.scottish_book_135` | no | propext, Classical.choice, Quot.sound | `ScottishBook135.scottish_book_135` |
| ScottishBook137 | `P137.exists_isClosed_isTotallyDisconnected_image_eq_range` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook137 | `P137.exists_isClosed_hasSmallInductiveDimensionLE_zero_image_eq_range` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook137 | `P137.scottish_book_137_square` | no | propext, Classical.choice, Quot.sound | `ScottishBook137.scottish_book_137.parts.square` |
| ScottishBook138 | `ScottishBook138.abs_cl_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.cl_of_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.continuous_cl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.norm_jf_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.sq_le_half_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.two_toReal` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.memℓp_of_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.J_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.JN_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.continuous_JN` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.dist_J_JN` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.continuous_J` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.exists_separating_seq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook138 | `ScottishBook138.scottish_book_138_variants_metric` | no | propext, Classical.choice, Quot.sound | `ScottishBook138.scottish_book_138.variants.metric` |
| ScottishBook138 | `ScottishBook138.scottish_book_138` | no | propext, Classical.choice, Quot.sound | `ScottishBook138.scottish_book_138` |
| ScottishBook139CompactGroup | `ScottishBook139CompactGroup.scottish_book_139.variants.compact_group` | no | propext, Classical.choice, Quot.sound | `ScottishBook139.scottish_book_139.variants.compact_group` |
| ScottishBook139Line | `ScottishBook139Line.scottish_book_139_line` | no | propext, Classical.choice, Quot.sound | `ScottishBook139.scottish_book_139.variants.line` |
| ScottishBook139Main | `ScottishBook139Main.scottish_book_139` | no | propext, Classical.choice, Quot.sound | `ScottishBook139.scottish_book_139` |
| ScottishBook139Sequence | `ScottishBook139Sequence.measurableEmbedding_word` | no | propext, Quot.sound |  |
| ScottishBook139Sequence | `ScottishBook139Sequence.scottish_book_139.variants.sequence` | no | propext, Classical.choice, Quot.sound | `ScottishBook139.scottish_book_139.variants.sequence` |
| ScottishBook13CH | `ScottishBook13.scottish_book_13_automorphisms_CH` | no | propext, Classical.choice, Quot.sound | `ScottishBook13.scottish_book_13.variants.automorphisms_CH` |
| ScottishBook14 | `ScottishBook14.tendsto_scl_inv_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook14 | `ScottishBook14.tendsto_eLpNorm_partialDeriv_avg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook14 | `ScottishBook14.norm_arg_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook14 | `ScottishBook14.exists_poly_close` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook14 | `ScottishBook14.scottish_book_14.variants.one_le` | no | propext, Classical.choice, Quot.sound | `ScottishBook14.scottish_book_14.variants.one_le` |
| ScottishBook14 | `ScottishBook14.scottish_book_14` | no | propext, Classical.choice, Quot.sound | `ScottishBook14.scottish_book_14` |
| ScottishBook14 | `ScottishBook14.scottish_book_14.variants.order_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook14.scottish_book_14.variants.order_one` |
| ScottishBook141 | `MeasurableEquiv.neg.congr_simp` | no | Quot.sound |  |
| ScottishBook141 | `ScottishBook141.scottish_book_141` | no | propext, Classical.choice, Quot.sound | `ScottishBook141.scottish_book_141` |
| ScottishBook141 | `ScottishBook141.exists_zsmul_eq_of_measurable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook141 | `ScottishBook141.scottish_book_141.variants.semiconj` | no | propext, Classical.choice, Quot.sound | `ScottishBook141.scottish_book_141.variants.semiconj` |
| ScottishBook141 | `ScottishBook141.exists_zsmul_eq_of_conj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook141 | `ScottishBook141.scottish_book_141.variants.not_neg` | no | propext, Classical.choice, Quot.sound | `ScottishBook141.scottish_book_141.variants.not_neg` |
| ScottishBook141 | `ScottishBook141.scottish_book_141.variants.iff` | no | propext, Classical.choice, Quot.sound | `ScottishBook141.scottish_book_141.variants.iff` |
| ScottishBook142 | `ScottishBook142.Z.m.inj` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.Z.l.sizeOf_spec` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.Z.v.injEq` | no | propext |  |
| ScottishBook142 | `ScottishBook142.Z.m.injEq` | no | propext |  |
| ScottishBook142 | `ScottishBook142.Z.v.inj` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.Z.m.sizeOf_spec` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.Z.l.inj` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.Z.l.injEq` | no | propext |  |
| ScottishBook142 | `ScottishBook142.Z.v.sizeOf_spec` | no | (none) |  |
| ScottishBook142 | `ScottishBook142.mem_autRel` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.act_mul` | no | propext |  |
| ScottishBook142 | `ScottishBook142.act_one` | no | propext |  |
| ScottishBook142 | `ScottishBook142.R_act` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.not_R_l_l` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.into_maps_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.into_maps_m` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.into_maps_l` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.into_eq_act` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.hom_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.hom_surjective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.scottish_book_142` | no | propext, Classical.choice, Quot.sound | `ScottishBook142.scottish_book_142` |
| ScottishBook142 | `ScottishBook142.into_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142 | `ScottishBook142.scottish_book_142_into` | no | propext, Classical.choice, Quot.sound | `ScottishBook142.scottish_book_142.variants.into` |
| ScottishBook142Poset | `ScottishBook142Poset.Q.c.sizeOf_spec` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.a.inj` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.c.inj` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.a.sizeOf_spec` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.c.injEq` | no | propext |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.d.injEq` | no | propext |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.a.injEq` | no | propext |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.d.inj` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.Q.d.sizeOf_spec` | no | (none) |  |
| ScottishBook142Poset | `ScottishBook142Poset.a_le_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.a_le_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.a_le_d` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.c_le_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.c_le_d` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.d_le_d` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.not_c_le_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.not_d_le_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.not_d_le_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.isMin_iff_eq_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.isMax_not_isMin_iff_eq_d` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.isMid_iff_eq_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.mapX_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.mapX_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.qmap_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.qmap_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.mapX_inj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.qmap_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.qhom_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.maps_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.maps_d` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.maps_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.qhom_surjective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook142Poset | `ScottishBook142Poset.scottish_book_142_poset` | no | propext, Classical.choice, Quot.sound | `ScottishBook142.scottish_book_142.variants.poset` |
| ScottishBook143 | `ScottishBook143.inK_of_eq` | no | (none) |  |
| ScottishBook143 | `ScottishBook143.InK.mul'` | no | (none) |  |
| ScottishBook143 | `ScottishBook143.InK.succ'` | no | (none) |  |
| ScottishBook143 | `ScottishBook143.InK.app` | no | (none) |  |
| ScottishBook143 | `ScottishBook143.InK.const` | no | (none) |  |
| ScottishBook143 | `ScottishBook143.InK.rec1` | no | Quot.sound |  |
| ScottishBook143 | `ScottishBook143.pow_mem` | no | propext, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.z_mem` | no | propext, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.sg_mem` | no | propext, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.pred_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.add_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.glue_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.R_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.R_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.R_eq_zero_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.val_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.val_three` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.two_pow_mul_three_pow_eq_six_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.scottish_book_143` | no | propext, Classical.choice, Quot.sound | `ScottishBook143.scottish_book_143` |
| ScottishBook143 | `ScottishBook143.inK_primrec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook143 | `ScottishBook143.not_inK_ack` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.I_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.I_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.eq_of_mem_I` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.exists_injective_Ioo_subset_image` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.volume_pos_of_Ioo_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.scottish_book_144` | no | propext, Classical.choice, Quot.sound | `ScottishBook144.scottish_book_144` |
| ScottishBook144 | `ScottishBook144.scottish_book_144_closed_ball` | no | propext, Classical.choice, Quot.sound | `ScottishBook144.scottish_book_144.variants.closed_ball` |
| ScottishBook144 | `ScottishBook144.exists_good` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.good_pick` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.acc_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.acc_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.piece_disjoint` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.exists_measurable_injective_Ioo_subset_image` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook144 | `ScottishBook144.scottish_book_144_variants_measurable` | no | propext, Classical.choice, Quot.sound | `ScottishBook144.scottish_book_144.variants.measurable` |
| ScottishBook145 | `ScottishBook145.charFun_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook145 | `ScottishBook145.continuous_cantorEmbedding` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook145 | `ScottishBook145.injective_cantorEmbedding` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook145 | `ScottishBook145.measurableEmbedding_cantorEmbedding` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook145 | `ScottishBook145.measurable_code` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook145 | `ScottishBook145.scottish_book_145` | no | propext, Classical.choice, Quot.sound | `ScottishBook145.scottish_book_145` |
| ScottishBook146Density | `ScottishBook146.cantorMeasure_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146Density | `ScottishBook146.dyadicCylinder_eq_wordCylinder` | no | (none) |  |
| ScottishBook146Density | `ScottishBook146.dyadicCylinder_eq` | no | propext, Quot.sound |  |
| ScottishBook146Density | `ScottishBook146.measurableSet_dyadicCylinder` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146Density | `ScottishBook146.measure_dyadicCylinder` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146Density | `ScottishBook146.card_goodWords` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146Density | `ScottishBook146.density` | no | propext, Classical.choice, Quot.sound | `ScottishBook146.scottish_book_146.variants.density` |
| ScottishBook146Density | `scottish_book_146_density` | no | propext, Classical.choice, Quot.sound | `ScottishBook146.scottish_book_146.variants.density` |
| ScottishBook146NoRate | `ScottishBook146.measurableSet_piece` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measurableSet_below` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.mem_cyl_digitWord` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.pairwise_disjoint_piece` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measure_piece` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measure_below` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measurableSet_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measurableSet_D_coordsσ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.range_pair_subset_T` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.Iio_subset_T` | no | (none) |  |
| ScottishBook146NoRate | `ScottishBook146.T_mono` | no | propext, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.disjoint_T` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.ρ_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.ρ_le_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.prob_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measure_compl_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.measure_Y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook146NoRate | `ScottishBook146.no_rate` | no | propext, Classical.choice, Quot.sound | `ScottishBook146.scottish_book_146.variants.no_rate` |
| ScottishBook146NoRate | `scottish_book_146_no_rate` | no | propext, Classical.choice, Quot.sound | `ScottishBook146.scottish_book_146.variants.no_rate` |
| ScottishBook147 | `ScottishBook147.tri_nat_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook147 | `ScottishBook147.exists_int_of_tri` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook147 | `ScottishBook147.tri_walls` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook147 | `ScottishBook147.corner_at` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook147 | `ScottishBook147.not_corner_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook147 | `ScottishBook147.scottish_book_147_variants_first_corner` | no | propext, Classical.choice, Quot.sound | `ScottishBook147.scottish_book_147.variants.first_corner` |
| ScottishBook147 | `ScottishBook147.scottish_book_147` | no | propext, Classical.choice, Quot.sound | `ScottishBook147.scottish_book_147` |
| ScottishBook147 | `ScottishBook147.scottish_book_147_variants_irrational` | no | propext, Classical.choice, Quot.sound | `ScottishBook147.scottish_book_147.variants.irrational` |
| ScottishBook148 | `ScottishBook148.exists_ne_zero_mem_ball` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook148 | `ScottishBook148.scottish_book_148_necessary` | no | propext, Classical.choice, Quot.sound | `ScottishBook148.scottish_book_148.variants.necessary` |
| ScottishBook148 | `ScottishBook148.scottish_book_148_plane` | no | propext, Classical.choice, Quot.sound | `ScottishBook148.scottish_book_148.variants.plane` |
| ScottishBook149 | `ScottishBook149.scottish_book_149_false_as_stated` | no | propext, Classical.choice, Quot.sound | `ScottishBook149.scottish_book_149.variants.false_as_stated` |
| ScottishBook151 | `ScottishBook151.iteratedFDeriv_two_line` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.iteratedDeriv_two_shift` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.hasDerivAt_sin_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.hasDerivAt_cos_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.hasDerivAt_sinh_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.hasDerivAt_cosh_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.contDiff_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.coord` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.laplacian_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.harmonic_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.sin_pi_mul_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.f_edges` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.scottish_book_151` | no | propext, Classical.choice, Quot.sound | `ScottishBook151.scottish_book_151` |
| ScottishBook151 | `ScottishBook151.hasDerivAt_quartic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.hasDerivAt_quartic'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.contDiff_g` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.laplacian_g` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.g_edges` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.eval_poly` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook151 | `ScottishBook151.scottish_book_151.variants.polynomial` | no | propext, Classical.choice, Quot.sound | `ScottishBook151.scottish_book_151.variants.polynomial` |
| ScottishBook152 | `ScottishBook152.latticeCount_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.latticeCount_add_int` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.eventually_latticeCount_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.chi_pi2_ne_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.mp_mk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.mp_pi2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.measurableSet_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.finite_sq_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.volume_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.exists_int_of_pi2_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.latticeCount_eq_of_pi2_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.Circ_add_int` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.mem_Circ_of_pi2_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.isClosed_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.isOpenMap_pi2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.continuous_pi2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.surjective_pi2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.preimage_image_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.isClosed_image_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.measure_image_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.mem_Sk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.boundary_Sk_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.measure_boundary_Sk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.real_Sk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.pi2_orbit` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.scottish_book_152.variants.equidistributed` | no | propext, Classical.choice, Quot.sound | `ScottishBook152.scottish_book_152.variants.equidistributed` |
| ScottishBook152 | `ScottishBook152.linearIndependent_one_irrational` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.exists_linearIndependent_three` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.exists_int_relation` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.latticeCount_residue` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.lineCount_add_int` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.lineCount_eq_of_coe_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.mem_lineSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.finite_quadratic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.countable_line_Circ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.boundary_lineSet_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.haar_boundary_lineSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.exists_tendsto_line` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook152 | `ScottishBook152.scottish_book_152` | no | propext, Classical.choice, Quot.sound | `ScottishBook152.scottish_book_152` |
| ScottishBook153 | `ScottishBook153.scottish_book_153` | no | propext, Classical.choice, Quot.sound | `ScottishBook153.scottish_book_153` |
| ScottishBook154 | `ScottishBook154.T_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.inner_T` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.integral_pow_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.dense_poly` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.tent_ne_poly` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.mem_V` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.dense_V` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.exists_bad_system` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.notMem_closure_span` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook154 | `ScottishBook154.scottish_book_154_a` | no | propext, Classical.choice, Quot.sound | `ScottishBook154.scottish_book_154.parts.a` |
| ScottishBook154 | `ScottishBook154.scottish_book_154_b` | no | propext, Classical.choice, Quot.sound | `ScottishBook154.scottish_book_154.parts.b` |
| ScottishBook155 | `ScottishBook155.continuous_of_isLocallyIsometric` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook155 | `ScottishBook155.dist_le_of_isLocallyIsometric` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook155 | `ScottishBook155.isLocallyIsometric_symm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook155 | `ScottishBook155.scottish_book_155_continuous_inverse` | no | propext, Classical.choice, Quot.sound | `ScottishBook155.scottish_book_155.variants.continuous_inverse` |
| ScottishBook155Separable | `ScottishBook155Separable.scottish_book_155.variants.separable` | no | propext, Classical.choice, Quot.sound | `ScottishBook155.scottish_book_155.variants.separable` |
| ScottishBook157 | `ScottishBook157.not_upperRightApproxDerivPos_of_dens` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook157 | `ScottishBook157.scottish_book_157` | no | propext, Classical.choice, Quot.sound | `ScottishBook157.scottish_book_157` |
| ScottishBook157 | `ScottishBook157.hypotheses_id` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook159 | `ScottishBook159.not_exists_of_le_half` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook159 | `ScottishBook159.scottish_book_159` | no | propext, Classical.choice, Quot.sound | `ScottishBook159.scottish_book_159` |
| ScottishBook159 | `ScottishBook159.scottish_book_159.variants.threshold` | no | propext, Classical.choice, Quot.sound | `ScottishBook159.scottish_book_159.variants.threshold` |
| ScottishBook159 | `ScottishBook159.scottish_book_159.variants.mazur_necessary` | no | propext, Classical.choice, Quot.sound | `ScottishBook159.scottish_book_159.variants.mazur_necessary` |
| ScottishBook159 | `ScottishBook159.scottish_book_159.variants.mazur` | no | propext, Classical.choice, Quot.sound | `ScottishBook159.scottish_book_159.variants.mazur` |
| ScottishBook15_1 | `ScottishBook15_1.sqrt_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.sqrt_abs_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.E.summable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.c_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.c_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.c_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.c_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.c_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.E.ext` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.cL_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.norm_smul'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.sqrt_abs_c_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.instContinuousSMulRealE` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.uniformContinuous_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.instCompleteSpaceE` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.e_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.norm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.isVonNBounded_ball` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.not_locallyConvex` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1 | `ScottishBook15_1.scottish_book_15_1` | no | propext, Classical.choice, Quot.sound | `ScottishBook15_1.scottish_book_15_1` |
| ScottishBook15_1 | `ScottishBook15_1.scottish_book_15_1.variants.not_normable` | no | propext, Classical.choice, Quot.sound | `ScottishBook15_1.scottish_book_15_1.variants.not_normable` |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.sqrt_abs_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.sum_abs_le_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.summable_abs_of_summable_sqrt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.sqrt_abs_tsum_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.integrable_tsum_and_ae_summable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.toE_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.f_sum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.aestronglyMeasurable_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.memLp_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.memLp_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.integrable_sqrt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_congr` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.N_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.eq_zero_of_N_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.norm_smul'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.instContinuousSMulRealE` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.instCompleteSpaceE` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.isVonNBounded_ball` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.norm_constOne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.instNontrivialE` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.exists_split` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.exists_halving` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.dual_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook15_1TrivialDual | `ScottishBook15_1TrivialDual.scottish_book_15_1_trivial_dual` | no | propext, Classical.choice, Quot.sound | `ScottishBook15_1.scottish_book_15_1.variants.trivial_dual` |
| ScottishBook16 | `ScottishBook16.μ_preimage` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook16 | `ScottishBook16.scottish_book_16` | no | propext, Classical.choice, Quot.sound | `ScottishBook16.scottish_book_16` |
| ScottishBook16 | `ScottishBook16.scottish_book_16_variants_countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook16.scottish_book_16.variants.countable` |
| ScottishBook16 | `ScottishBook16.scottish_book_16_variants_real_valued` | no | propext, Classical.choice, Quot.sound | `ScottishBook16.scottish_book_16.variants.real_valued` |
| ScottishBook160 | `ScottishBook160.scottish_book_160.variants.locallyCompact` | no | propext, Classical.choice, Quot.sound | `ScottishBook160.scottish_book_160.variants.locallyCompact` |
| ScottishBook160 | `ScottishBook160.scottish_book_160.variants.compact` | no | propext, Classical.choice, Quot.sound | `ScottishBook160.scottish_book_160.variants.compact` |
| ScottishBook160Main | `ScottishBook160Main.two_le_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.c_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.c_succ` | no | propext |  |
| ScottishBook160Main | `ScottishBook160Main.c_dvd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.pow_le_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.w_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.w_antitone` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.w_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.summable_abs` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.norm_eq_tsum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.summable_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.φ_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.abs_φ_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.φ_single` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.mem_L` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.isClosed_L` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.instCompleteSpaceSubtypePreLpNatRealMemAddSubgroupEL` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.abs_φL_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.continuous_φL` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.isClosed_K` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.instCompleteSpaceG` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.single_mem_L` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.norm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.φL_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.e_eq_zsmul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.mk_e_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.mem_S_of_norm_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.mk_e_mem_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.mem_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.tsum_shift_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.abs_φ_sub_sum_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.exists_int_sum_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.sqrt_two_notMem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.φQ_mk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.continuous_φQ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.not_connectedSpace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.epsGenerated` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Main | `ScottishBook160Main.scottish_book_160.parts.i` | no | propext, Classical.choice, Quot.sound | `ScottishBook160.scottish_book_160.parts.i` |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.sol_iter` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.exp_div_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.continuous_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.denseRange_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.connectedSpace_Sol` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.two_mul_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.exp_add_int` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.xbad_notMem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.not_pathConnectedSpace_Sol` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook160Solenoid | `ScottishBook160Solenoid.scottish_book_160_parts_ii` | no | propext, Classical.choice, Quot.sound | `ScottishBook160.scottish_book_160.parts.ii` |
| ScottishBook161 | `ScottishBook161.tendsto_distr` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook161 | `ScottishBook161.superInc_of_forall` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook161 | `ScottishBook161.sum_two_pow_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook161 | `ScottishBook161.scottish_book_161` | no | propext, Classical.choice, Quot.sound | `ScottishBook161.scottish_book_161` |
| ScottishBook161 | `ScottishBook161.sum_two_pow_sq_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook161 | `ScottishBook161.scottish_book_161_example` | no | propext, Classical.choice, Quot.sound | `ScottishBook161.scottish_book_161.variants.example` |
| ScottishBook161 | `ScottishBook161.scottish_book_161_largeGaps` | no | propext, Classical.choice, Quot.sound | `ScottishBook161.scottish_book_161.variants.largeGaps` |
| ScottishBook161 | `ScottishBook161.scottish_book_161_kac` | no | propext, Classical.choice, Quot.sound | `ScottishBook161.scottish_book_161.variants.kac` |
| ScottishBook162 | `ScottishBook162.scottish_book_162` | no | propext, Classical.choice, Quot.sound | `ScottishBook162.scottish_book_162` |
| ScottishBook162 | `ScottishBook162.scottish_book_162_limsup` | no | propext, Classical.choice, Quot.sound | `ScottishBook162.scottish_book_162.variants.limsup` |
| ScottishBook162 | `ScottishBook162.scottish_book_162_banach` | no | propext, Classical.choice, Quot.sound | `ScottishBook162.scottish_book_162.variants.banach` |
| ScottishBook162 | `ScottishBook162.scottish_book_162_banach_lebesgue` | no | propext, Classical.choice, Quot.sound | `ScottishBook162.scottish_book_162.variants.banach_lebesgue` |
| ScottishBook163 | `ScottishBook163.isCountablyAdditive` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook163 | `ScottishBook163.countableChainCondition_iff` | no | (none) |  |
| ScottishBook163 | `ScottishBook163.weaklyDistributive_iff` | no | (none) |  |
| ScottishBook163 | `ScottishBook163.scottish_book_163.variants.necessary` | no | propext, Classical.choice, Quot.sound | `ScottishBook163.scottish_book_163.variants.necessary` |
| ScottishBook168 | `ScottishBook168.mk_fam_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook168 | `ScottishBook168.section_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook168 | `ScottishBook168.image_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook168 | `ScottishBook168.scottish_book_168.variants.of_rectangles` | no | propext, Classical.choice, Quot.sound | `ScottishBook168.scottish_book_168.variants.of_rectangles` |
| ScottishBook168 | `ScottishBook168.scottish_book_168` | no | propext, Classical.choice, Quot.sound | `ScottishBook168.scottish_book_168` |
| ScottishBook169 | `ScottishBook169.scottish_book_169` | no | propext, Classical.choice, Quot.sound | `ScottishBook169.scottish_book_169` |
| ScottishBook169 | `ScottishBook169.scottish_book_169.variants.hausdorff` | no | propext, Classical.choice, Quot.sound | `ScottishBook169.scottish_book_169.variants.hausdorff` |
| ScottishBook17 | `ScottishBook17.ae_tendsto_avg_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook17 | `ScottishBook17.scottish_book_17` | no | propext, Classical.choice, Quot.sound | `ScottishBook17.scottish_book_17` |
| ScottishBook17 | `ScottishBook17.scottish_book_17.variants.iff` | no | propext, Classical.choice, Quot.sound | `ScottishBook17.scottish_book_17.variants.iff` |
| ScottishBook170Line | `ScottishBook170Line.scottish_book_170_line` | no | propext, Classical.choice, Quot.sound | `ScottishBook170.scottish_book_170.variants.line` |
| ScottishBook170Main | `ScottishBook170Main.scottish_book_170` | no | propext, Classical.choice, Quot.sound | `ScottishBook170.scottish_book_170` |
| ScottishBook171 | `ScottishBook171.scottish_book_171` | no | propext, Quot.sound | `ScottishBook171.scottish_book_171` |
| ScottishBook171 | `ScottishBook171.scottish_book_171_surjective` | no | propext, Quot.sound | `ScottishBook171.scottish_book_171.variants.surjective` |
| ScottishBook171 | `ScottishBook171.scottish_book_171_iff_subsingleton` | no | propext, Classical.choice, Quot.sound | `ScottishBook171.scottish_book_171.variants.iff_subsingleton` |
| ScottishBook171 | `ScottishBook171.scottish_book_171_comp_or_flip` | no | propext, Quot.sound | `ScottishBook171.scottish_book_171.variants.comp_or_flip` |
| ScottishBook173 | `ScottishBook173.Hilbert.restr.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.ext.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.not_dense_isUnit_of_mul_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.not_dense_of_shift` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.L_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.S_apply_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.L_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.L_e₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.e₀_ne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.scottish_book_173` | no | propext, Classical.choice, Quot.sound | `ScottishBook173.scottish_book_173` |
| ScottishBook173 | `ScottishBook173.dense_isUnit_of_finiteDimensional` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.scottish_book_173.variants.finiteDimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook173.scottish_book_173.variants.finiteDimensional` |
| ScottishBook173 | `ScottishBook173.not_dense_boundedBelow_of_shift` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.S_ne_e₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.scottish_book_173.variants.boundedBelow` | no | propext, Classical.choice, Quot.sound | `ScottishBook173.scottish_book_173.variants.boundedBelow` |
| ScottishBook173 | `ScottishBook173.Hilbert.two_toReal_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.sum_comp_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.restr_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.norm_extend_rpow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.memℓp_extend` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.Hilbert.restr_ext` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook173 | `ScottishBook173.scottish_book_173.variants.hilbert` | no | propext, Classical.choice, Quot.sound | `ScottishBook173.scottish_book_173.variants.hilbert` |
| ScottishBook176 | `ScottishBook176.instFactLtRealOfNat_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.integrable_of_cont` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.fourierCoeff_fourier_eq_ite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.fourier_one_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.fourierCoeff_aeval_complex` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.fourierCoeff_aeval` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.norm_fourierCoeff_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.fourierCoeff_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.inv_notMem_closure` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook176 | `ScottishBook176.scottish_book_176` | no | propext, Classical.choice, Quot.sound | `ScottishBook176.scottish_book_176` |
| ScottishBook176 | `ScottishBook176.scottish_book_176.variants.complex` | no | propext, Classical.choice, Quot.sound | `ScottishBook176.scottish_book_176.variants.complex` |
| ScottishBook176 | `ScottishBook176.scottish_book_176.variants.near_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook176.scottish_book_176.variants.near_one` |
| ScottishBook178 | `ScottishBook178.g_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.measurable_g` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.g_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.g_of_nonpos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.g_mul_exp_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.g_mul_exp_nonpos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.integrableOn_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.integrableOn_nonpos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.integrable_g_mul_exp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.integral_g_mul_exp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.charFun_μ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.isProbabilityMeasure_μ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.laplace_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178 | `ScottishBook178.scottish_book_178` | no | propext, Classical.choice, Quot.sound | `ScottishBook178.scottish_book_178` |
| ScottishBook178GID | `ScottishBook178GID.mul_one_add_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.ψ_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.re_ψ_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.exists_charFun_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.re_ψ_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.ψ_add_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.im_ψ_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.charFun_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.ψ_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.re_ψ_add_add_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.continuous_re_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.charFun_eq_of_re_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178GID | `ScottishBook178GID.scottish_book_178_refined` | no | propext, Classical.choice, Quot.sound | `ScottishBook178.scottish_book_178.variants.refined` |
| ScottishBook178Refined | `ScottishBook178Refined.ofReal_one_add_mul_sq_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.charFun_laplace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.isProbabilityMeasure_laplace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.geomInfDivisible_dirac` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.geomInfDivisible_laplace_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.refined_degenerate_pair` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.geomInfDivisible_laplace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.eq_dirac_or_laplace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.refined_eq_dirac_or_laplace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.exists_mul_add_one_mul_eq_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.geomInfDivisible_μ12` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.geomInfDivisible_μ21` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook178Refined | `ScottishBook178Refined.refined_false_without_hreal` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179 | `ScottishBook179.scottish_book_179.variants.real` | no | propext, Classical.choice, Quot.sound | `ScottishBook179.scottish_book_179.variants.real` |
| ScottishBook179 | `ScottishBook179.sum_sgn` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179 | `ScottishBook179.scottish_book_179.variants.sharp` | no | propext, Classical.choice, Quot.sound | `ScottishBook179.scottish_book_179.variants.sharp` |
| ScottishBook179Complex | `ScottishBook179Complex.B_step` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.ssum_snoc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.two_le_norm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.good_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.mx_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.sgn_true` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.sgn_false` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.sep_step` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.fib_false` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.fib_true` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.cnt_step` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.exists_good` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook179Complex | `ScottishBook179Complex.scottish_book_179` | no | propext, Classical.choice, Quot.sound | `ScottishBook179.scottish_book_179` |
| ScottishBook17_1 | `ScottishBook17_1.scottish_book_17_1.variants.isolated` | no | propext, Classical.choice, Quot.sound | `ScottishBook17_1.scottish_book_17_1.variants.isolated` |
| ScottishBook17_1 | `ScottishBook17_1.scottish_book_17_1.variants.local` | no | propext, Classical.choice, Quot.sound | `ScottishBook17_1.scottish_book_17_1.variants.local` |
| ScottishBook17_1 | `ScottishBook17_1.scottish_book_17_1` | no | propext, Classical.choice, Quot.sound | `ScottishBook17_1.scottish_book_17_1` |
| ScottishBook180 | `ScottishBook180.no_uncountable_indep_of_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook180 | `ScottishBook180.no_uncountable_indep` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook180 | `ScottishBook180.no_uncountable_indep_of_not_ae_const` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook180 | `ScottishBook180.isProbabilityMeasure_unif` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook180 | `ScottishBook180.scottish_book_180` | no | propext, Classical.choice, Quot.sound | `ScottishBook180.scottish_book_180` |
| ScottishBook180 | `ScottishBook180.scottish_book_180.variants.positive_variance` | no | propext, Classical.choice, Quot.sound | `ScottishBook180.scottish_book_180.variants.positive_variance` |
| ScottishBook180 | `ScottishBook180.scottish_book_180.variants.no_moments` | no | propext, Classical.choice, Quot.sound | `ScottishBook180.scottish_book_180.variants.no_moments` |
| ScottishBook181 | `ScottishBook181.φ_strictAnti` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.tendsto_φ_atTop` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.tendsto_φ_atBot` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.f_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.f_analytic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.sum_nat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.sum_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.hasSum_nat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.hasSum_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.cast_neg_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.hasSum_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.scottish_book_181` | no | propext, Classical.choice, Quot.sound | `ScottishBook181.scottish_book_181` |
| ScottishBook181 | `ScottishBook181.sqrt_pi_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.exp_neg_nat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.sum_lower` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.scottish_book_181.variants.gaussian` | no | propext, Classical.choice, Quot.sound | `ScottishBook181.scottish_book_181.variants.gaussian` |
| ScottishBook181 | `ScottishBook181.tendsto_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.scottish_book_181.variants.not_unique` | no | propext, Classical.choice, Quot.sound | `ScottishBook181.scottish_book_181.variants.not_unique` |
| ScottishBook181 | `ScottishBook181.tsum_add_int` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.summable_of_dom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook181 | `ScottishBook181.scottish_book_181.variants.mazur` | no | propext, Classical.choice, Quot.sound | `ScottishBook181.scottish_book_181.variants.mazur` |
| ScottishBook185 | `ScottishBook185.G_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.continuous_G` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.G_add_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.monotone_G` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.G_le_add_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.G_eq_of_avoid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.intervalIntegrable_G` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.integral_G_shift` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.D_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.D_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.continuous_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.integral_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.lintegral_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.isCompact_Kc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.volume_Kc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.mem_cthickening_of_ne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.measurableSet_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.D_eq_zero_of_not_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.key_ineq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.lintegral_indicator_C_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.three_le_inner` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.sak_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.three_le_sak` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.hasDerivAt_ψ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.ψ_bounds` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.L_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.norm_L_apply_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.hasFDerivAt_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.norm_gradient_φ_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.lipschitz_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.lintegral_unitSquare` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.graphArea_φ_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.one_div_succ_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.tendstoUniformlyOn_φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.area_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.tendsto_volume_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook185 | `ScottishBook185.scottish_book_185_two_increments` | no | propext, Classical.choice, Quot.sound | `ScottishBook185.scottish_book_185.variants.two_increments` |
| ScottishBook191 | `ScottishBook191.measure_inter_eq_mul_of_generateFrom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.exists_ae_eq_generateFrom_nontrivial` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.coin_singleton` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.instIsProbabilityMeasureBoolCoin` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.instIsProbabilityMeasureForallBoolP` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.measurableSet_H` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.P_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.P_H` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.P_symmDiff_H` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.exists_split` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.μ0_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.instIsProbabilityMeasureSpμ0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.μ0_inl_part` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.μ0_inr_image` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.isConvex_μ0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.not_isBase_μ0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook191 | `ScottishBook191.scottish_book_191` | no | propext, Classical.choice, Quot.sound | `ScottishBook191.scottish_book_191` |
| ScottishBook191Separable | `ScottishBook191Separable.scottish_book_191_separable` | no | propext, Classical.choice, Quot.sound | `ScottishBook191.scottish_book_191.variants.separable` |
| ScottishBook191Separable | `ScottishBook191Separable.scottish_book_191_variants_separable` | no | propext, Classical.choice, Quot.sound | `ScottishBook191.scottish_book_191.variants.separable` |
| ScottishBook192 | `ScottishBook192.propK_indexed` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook192 | `ScottishBook192.exists_rect` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook192 | `ScottishBook192.not_countable_diff_singleton_empty` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook192 | `ScottishBook192.scottish_book_192.variants.knaster_prod` | no | propext, Classical.choice, Quot.sound | `ScottishBook192.scottish_book_192.variants.knaster_prod` |
| ScottishBook192 | `ScottishBook192.scottish_book_192.variants.suslin_prod_knaster` | no | propext, Classical.choice, Quot.sound | `ScottishBook192.scottish_book_192.variants.suslin_prod_knaster` |
| ScottishBook193 | `ScottishBook193.foldl_inr` | no | (none) |  |
| ScottishBook193 | `ScottishBook193.cnt_inr` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.cnt_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.step_swapBoxes` | no | propext |  |
| ScottishBook193 | `ScottishBook193.cnt_swapBoxes` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.cntFormula_comm` | no | propext |  |
| ScottishBook193 | `ScottishBook193.cnt_inl_aux` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.cnt_inl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.foldl_isInr` | no | propext, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.bnd_foldl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.remaining_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.remaining_eq_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.card_remaining_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.scottish_book_193.variants.distribution` | no | propext, Classical.choice, Quot.sound | `ScottishBook193.scottish_book_193.variants.distribution` |
| ScottishBook193 | `ScottishBook193.card_remaining_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.sum_remaining` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook193 | `ScottishBook193.scottish_book_193.variants.fifty` | no | propext, Classical.choice, Quot.sound | `ScottishBook193.scottish_book_193.variants.fifty` |
| ScottishBook20 | `ScottishBook20.osc_lt_of_avoid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.exists_isArg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.cos_sin_of_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.cos_sin_of_eq'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.osc_step_fst` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.isArg_swap` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.osc_step` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.compF_props` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.osc_comp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.osc_close` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.pos_or_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.sin_add_two_pi_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.cos_add_two_pi_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.continuous_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.osc_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.rad_rot` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.rot_neg_rot` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.rot_rot_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.continuous_rad` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.continuous_rot` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.twist_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.two_le_abs_of_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.two_le_norm_twist_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.twist_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook20 | `ScottishBook20.scottish_book_20_injective` | no | propext, Classical.choice, Quot.sound | `ScottishBook20.scottish_book_20.variants.injective` |
| ScottishBook20 | `ScottishBook20.scottish_book_20` | no | propext, Classical.choice, Quot.sound | `ScottishBook20.scottish_book_20` |
| ScottishBook24 | `ScottishBook24.continuous_ramp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_eq_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.ramp_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.continuous_digit` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.fract_add_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.fract_add_half_of_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.δ_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.δ_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.N_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.τ_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.τ_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.shift_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.shift_gt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.shift_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.tendsto_τ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.not_window` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.digit_add_gt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.digit_add_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.digit_add_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.volume_fract_mem_Ioo_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.volume_window_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.volume_good` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook24 | `ScottishBook24.scottish_book_24` | no | propext, Classical.choice, Quot.sound | `ScottishBook24.scottish_book_24` |
| ScottishBook26 | `ScottishBook26.a_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.a_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.a_of_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.le_a_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.a_mul_le_a_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.a_mul_le_a_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.mem_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.isClosed_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.instIsUniformAddGroupSubtypeForallNatBMemSubmoduleRealS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.instCompleteSpaceSubtypeForallNatBMemSubmoduleRealS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.instPseudoMetrizableSpaceSubtypeForallNatBMemSubmoduleRealS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.comp_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.F_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.isTypeF0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.exists_norm_le_of_isVonNBounded` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.tendstoUniformlyOn_of_isVonNBounded` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.abs_apply_mul_le_of_a_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.exists_finset_abs_le_of_isVonNBounded` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.instMontelSpace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.single_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.norm_single_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.F_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.not_tendstoUniformlyOn_of_mem_nhds` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook26 | `ScottishBook26.scottish_book_26.variants.montel` | no | propext, Classical.choice, Quot.sound | `ScottishBook26.scottish_book_26.variants.montel` |
| ScottishBook26 | `ScottishBook26.scottish_book_26.variants.locally_convex` | no | propext, Classical.choice, Quot.sound | `ScottishBook26.scottish_book_26.variants.locally_convex` |
| ScottishBook26 | `ScottishBook26.scottish_book_26` | no | propext, Classical.choice, Quot.sound | `ScottishBook26.scottish_book_26` |
| ScottishBook26 | `ScottishBook26.scottish_book_26.variants.locally_bounded` | no | propext, Classical.choice, Quot.sound | `ScottishBook26.scottish_book_26.variants.locally_bounded` |
| ScottishBook26 | `ScottishBook26.scottish_book_26.variants.normed` | no | propext, Classical.choice, Quot.sound | `ScottishBook26.scottish_book_26.variants.normed` |
| ScottishBook28 | `ScottishBook28.rearrSums_eq_cesaroRearrangementSums` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook28 | `ScottishBook28.scottish_book_28.variants.classification` | no | propext, Classical.choice, Quot.sound | `ScottishBook28.scottish_book_28.variants.classification` |
| ScottishBook28 | `ScottishBook28.scottish_book_28` | no | propext, Classical.choice, Quot.sound | `ScottishBook28.scottish_book_28` |
| ScottishBook28 | `ScottishBook28.scottish_book_28.variants.empty_example` | no | propext, Classical.choice, Quot.sound | `ScottishBook28.scottish_book_28.variants.empty_example` |
| ScottishBook28 | `ScottishBook28.scottish_book_28.variants.progression_realized` | no | propext, Classical.choice, Quot.sound | `ScottishBook28.scottish_book_28.variants.progression_realized` |
| ScottishBook28 | `ScottishBook28.scottish_book_28.variants.bounded` | no | propext, Classical.choice, Quot.sound | `ScottishBook28.scottish_book_28.variants.bounded` |
| ScottishBook29Circle | `ScottishBook29Circle.scottish_book_29_circle` | no | propext, Classical.choice, Quot.sound | `ScottishBook29.scottish_book_29.variants.circle` |
| ScottishBook3 | `ScottishBook3.isometry_iterate` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook3 | `ScottishBook3.surjective_of_isometry` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook3 | `ScottishBook3.scottish_book_3` | no | propext, Classical.choice, Quot.sound | `ScottishBook3.scottish_book_3` |
| ScottishBook30 | `ScottishBook30.InS_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.InS_inv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.mem_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.conj_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.scottish_book_30.variants.symmetric_six` | no | propext, Classical.choice, Quot.sound | `ScottishBook30.scottish_book_30.variants.symmetric_six` |
| ScottishBook30 | `ScottishBook30.scottish_book_30.variants.abelian` | no | propext, Quot.sound | `ScottishBook30.scottish_book_30.variants.abelian` |
| ScottishBook30 | `ScottishBook30.GLTwo.coe_u` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.u_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.u_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.u_neg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.u_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.isConj_u` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.lift_u` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.int_add_mul_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.wordConj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.GLTwo.not_simConj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook30 | `ScottishBook30.scottish_book_30.variants.gl_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook30.scottish_book_30.variants.gl_two` |
| ScottishBook31 | `ScottishBook31.scottish_book_31` | no | propext, Classical.choice, Quot.sound | `ScottishBook31.scottish_book_31` |
| ScottishBook31 | `ScottishBook31.act_one_right` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.act_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.act_act` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.continuous_act` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.instCompactSpaceCircleIsom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.instMetrizableSpaceCircleIsom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.ext_toProd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.continuous_toProd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.instContinuousMulCircleIsom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.instContinuousInvCircleIsom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.instIsTopologicalGroupCircleIsom` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.not_isOpen_singleton` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.refl_conj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook31 | `ScottishBook31.scottish_book_31.variants.perfect` | no | propext, Classical.choice, Quot.sound | `ScottishBook31.scottish_book_31.variants.perfect` |
| ScottishBook32 | `ScottishBook32.scottish_book_32` | no | propext, Classical.choice, Quot.sound | `ScottishBook32.scottish_book_32` |
| ScottishBook32 | `ScottishBook32.dist_circleExp_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook32 | `ScottishBook32.toCircle_intCast_eq_circleExp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook32 | `ScottishBook32.dist_circleExp_toCircle_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook32 | `ScottishBook32.scottish_book_32.variants.circle` | no | propext, Classical.choice, Quot.sound | `ScottishBook32.scottish_book_32.variants.circle` |
| ScottishBook32 | `ScottishBook32.scottish_book_32.variants.finite` | no | propext, Classical.choice, Quot.sound | `ScottishBook32.scottish_book_32.variants.finite` |
| ScottishBook32 | `ScottishBook32.scottish_book_32.dense_of_unit_quaternions` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.range_pattern_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.mem_range_pattern_iff_of_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.code_injective` | no | propext, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.seqA_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.pattern_seqA` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.mem_iff_code_mem_range` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.cardinal_measurableSet_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook33 | `ScottishBook33.scottish_book_33` | no | propext, Classical.choice, Quot.sound | `ScottishBook33.scottish_book_33` |
| ScottishBook33 | `ScottishBook33.scottish_book_33.variants.injective` | no | propext, Classical.choice, Quot.sound | `ScottishBook33.scottish_book_33.variants.injective` |
| ScottishBook35 | `ScottishBook35.coe_diam` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.near` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.hausdorffDist_pair` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.dist_p` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.continuous_negS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.negS_negS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.p_negS` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.p_eq_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.p_surjective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.norm_add_ge` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.isLocalHomeomorph_p` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.isClosedMap_p` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.isCoveringMap_p` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.norm_e0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.norm_e1` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.inner_e0_e1` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.norm_arc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook35 | `ScottishBook35.scottish_book_35` | no | propext, Classical.choice, Quot.sound | `ScottishBook35.scottish_book_35` |
| ScottishBook36 | `ScottishBook36.scottish_book_36_finite_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook36.scottish_book_36.variants.finite_dimensional` |
| ScottishBook36 | `ScottishBook36.scottish_book_36` | no | propext, Classical.choice, Quot.sound | `ScottishBook36.scottish_book_36` |
| ScottishBook36 | `ScottishBook36.scottish_book_36_complex` | no | propext, Classical.choice, Quot.sound | `ScottishBook36.scottish_book_36.variants.complex` |
| ScottishBook38 | `ScottishBook38.assignments_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.card_assignments` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.card_closed` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.closed_compl` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.exists_closed_of_not_connected` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.card_not_connected_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.choose_ratio_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.sum_mul_half_pow_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.term_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook38 | `ScottishBook38.scottish_book_38` | no | propext, Classical.choice, Quot.sound | `ScottishBook38.scottish_book_38` |
| ScottishBook39 | `ScottishBook39.scottish_book_39` | no | propext, Classical.choice, Quot.sound | `ScottishBook39.scottish_book_39` |
| ScottishBook39 | `ScottishBook39.absOfRingHom_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook39 | `ScottishBook39.lt_one_of_abs_lt_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook39 | `ScottishBook39.scottish_book_39.variants.continuous` | no | propext, Classical.choice, Quot.sound | `ScottishBook39.scottish_book_39.variants.continuous` |
| ScottishBook39 | `ScottishBook39.eq_id_or_conj_of_norm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook39 | `ScottishBook39.eq_id_or_conj_of_continuous` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook39 | `ScottishBook39.scottish_book_39.variants.nontrivial` | no | propext, Classical.choice, Quot.sound | `ScottishBook39.scottish_book_39.variants.nontrivial` |
| ScottishBook39 | `ScottishBook39.scottish_book_39.variants.of_ringHom` | no | propext, Classical.choice, Quot.sound | `ScottishBook39.scottish_book_39.variants.of_ringHom` |
| ScottishBook39 | `ScottishBook39.scottish_book_39.variants.nonarchimedean` | no | propext, Classical.choice, Quot.sound | `ScottishBook39.scottish_book_39.variants.nonarchimedean` |
| ScottishBook4 | `ScottishBook4.sum_ite_eq_sum_nth` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.instIsProbabilityMeasureBoolCoin_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.instIsProbabilityMeasureForallNatBoolRandomSubset_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.integral_coord` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.ae_avg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.scottish_book_4` | no | propext, Classical.choice, Quot.sound | `ScottishBook4.scottish_book_4` |
| ScottishBook4 | `ScottishBook4.integral_coord_biased` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.ae_avg_biased` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook4 | `ScottishBook4.scottish_book_4_biased` | no | propext, Classical.choice, Quot.sound | `ScottishBook4.scottish_book_4.variants.biased` |
| ScottishBook40 | `ScottishBook40.scottish_book_40.variants.of_nullMeasurableSet` | no | propext, Classical.choice, Quot.sound | `ScottishBook40.scottish_book_40.variants.of_nullMeasurableSet` |
| ScottishBook40 | `ScottishBook40.isDiffuseProb_of_isBanachUlamMeasure` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.IsDiffuseProb.empty` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.IsDiffuseProb.union` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.IsDiffuseProb.mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.IsDiffuseProb.biUnion` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.not_countable_seq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.measurable_E_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.countable_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.exists_codes` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.exists_leastCode` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.LeastCode.unique` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.mem_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.C_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.disjoint_C_left` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.disjoint_C_right` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.iUnion_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.isProjective_seg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.isProjective_codes` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.isProjective_leastCode` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.isProjective_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook40 | `ScottishBook40.scottish_book_40.variants.diffuse` | no | propext, Classical.choice, Quot.sound | `ScottishBook40.scottish_book_40.variants.diffuse` |
| ScottishBook40 | `ScottishBook40.scottish_book_40` | no | propext, Classical.choice, Quot.sound | `ScottishBook40.scottish_book_40` |
| ScottishBook41 | `ScottishBook41.finrank_body` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook41 | `ScottishBook41.interior_box_nonempty` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook41 | `ScottishBook41.body_separated` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook41 | `ScottishBook41.scottish_book_41` | no | propext, Classical.choice, Quot.sound | `ScottishBook41.scottish_book_41` |
| ScottishBook41 | `ScottishBook41.finrank_finBody` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook41 | `ScottishBook41.finBody_separated` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook41 | `ScottishBook41.scottish_book_41.variants.finite_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook41.scottish_book_41.variants.finite_dimensional` |
| ScottishBook41 | `ScottishBook41.scottish_book_41.variants.k_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook41.scottish_book_41.variants.k_dimensional` |
| ScottishBook42 | `ScottishBook42.Φ.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `TopologicalSpace.NonemptyCompacts.mk.congr_simp` | no | propext, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.combo.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.le_supp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.supp_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.exists_supp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.supp_le_supp_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.abs_supp_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.supp_lipschitz` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.Φ_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.continuous_Φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.subset_of_Φ_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.injective_Φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.isClosed_convex` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.isCompact_convexSubsets` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.Φ_combo` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.scottish_book_42` | no | propext, Classical.choice, Quot.sound | `ScottishBook42.scottish_book_42` |
| ScottishBook42 | `ScottishBook42.coe_combo` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook42 | `ScottishBook42.scottish_book_42_mazur` | no | propext, Classical.choice, Quot.sound | `ScottishBook42.scottish_book_42.variants.mazur` |
| ScottishBook43 | `ScottishBook43.history_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.length_history` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.getLast?_history_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.nested_append` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.move_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.nested_history` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.legal_move` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.move_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.move_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.move_fst_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.move_snd_anti` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.Icc_move_anti` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.outcome_nonempty` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.exists_short_avoid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.exists_closed_nowhereDense_of_isMeagre` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.avoid_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isStrategy_avoid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.getD_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.bWins_of_isMeagre` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.aWins_of_isMeagre` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isOpen_reg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.reg_ext` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.legalMove_of_reg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.nested_ext` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.pick_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.pos_concat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isStrategy_sim` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isMeagre_reg_diff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isStrategy_follow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.eq_of_forall_abs_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.isMeagre_of_bWins` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.exists_isMeagre_of_aWins` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook43 | `ScottishBook43.scottish_book_43` | no | propext, Classical.choice, Quot.sound | `ScottishBook43.scottish_book_43` |
| ScottishBook43 | `ScottishBook43.scottish_book_43.variants.complete_metric` | no | propext, Classical.choice, Quot.sound | `ScottishBook43.scottish_book_43.variants.complete_metric` |
| ScottishBook44 | `ScottishBook44.ne_zero_of_det_left` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.ne_zero_of_det_right` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.solve2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.H2.sub_affine` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.H2.comp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.line_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.zero_of_not_exc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.eq_zero_of_triangle` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.AffOn.smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.AffOn.eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.exists_dir_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.affine_of_triangle` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.affOn_swap` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.H2.swap` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.normal_form` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.exists_smul_of_det_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.affine_of_line` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.H2_of_lines` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.scottish_book_44` | no | propext, Classical.choice, Quot.sound | `ScottishBook44.scottish_book_44` |
| ScottishBook44 | `ScottishBook44.not_two_of_plane` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.scottish_book_44.variants.exactly_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook44.scottish_book_44.variants.exactly_two` |
| ScottishBook44 | `ScottishBook44.line_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.encard_linesThrough_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.encard_linesThrough_prod` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.exists_prod_of_isHyperbolicParaboloid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.encard_linesThrough_of_isHyperbolicParaboloid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook44 | `ScottishBook44.scottish_book_44.variants.exactly_two_iff` | no | propext, Classical.choice, Quot.sound | `ScottishBook44.scottish_book_44.variants.exactly_two_iff` |
| ScottishBook46 | `ScottishBook46.scottish_book_46` | no | propext, Classical.choice, Quot.sound | `ScottishBook46.scottish_book_46` |
| ScottishBook47 | `ScottishBook47.three_axial` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47 | `ScottishBook47.scottish_book_47` | no | propext, Classical.choice, Quot.sound | `ScottishBook47.scottish_book_47` |
| ScottishBook47Four | `ScottishBook47Four.three_axial_avoid` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.infinite_col` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.infinite_preimage_row` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.exists_first_labelling` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.four_axial_of_cols` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.tr_apply` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.tr_mul_tr` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.isAxial_conj` | no | propext, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.prod_map_conj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.four_of_conj` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.cols_or_rows` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.rowP_one` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.colP_one` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.rowP_mul` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.colP_mul` | no | Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.three_form` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.not_rcr` | no | propext, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.not_crc` | no | propext, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.f0_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.f0_involutive` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.σ0_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.σ0_row` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.σ0_col` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.σ0_one_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.σ0_zero_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.not_three` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook47Four | `ScottishBook47Four.scottish_book_47.variants.four` | no | propext, Classical.choice, Quot.sound | `ScottishBook47.scottish_book_47.variants.four` |
| ScottishBook48 | `ScottishBook48.not_nonempty_equiv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.isClosed_schreier` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.indicator_mem_schreier` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.finite_of_mem_schreier` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.schreier_countable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.schreier_infinite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.continuous_ι` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.injective_ι` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.instCompactSpaceElemForallNatBoolSchreier` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.instCompactSpaceElemRealE₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.f_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.norm_f_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.half_le_norm_cesaro` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.blockStart_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.exists_small_convex` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook48 | `ScottishBook48.scottish_book_48` | no | propext, Classical.choice, Quot.sound | `ScottishBook48.scottish_book_48` |
| ScottishBook49i | `ScottishBook49i.exists_reflexive_iterate` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook49i | `ScottishBook49i.scottish_book_49.parts.i` | no | propext, Classical.choice, Quot.sound | `ScottishBook49.scottish_book_49.parts.i` |
| ScottishBook49ii | `ScottishBook49ii.scottish_book_49.parts.ii` | no | propext, Classical.choice, Quot.sound | `ScottishBook49.scottish_book_49.parts.ii` |
| ScottishBook49iii | `ScottishBook49iii.scottish_book_49.parts.iii` | no | propext, Classical.choice, Quot.sound | `ScottishBook49.scottish_book_49.parts.iii` |
| ScottishBook5 | `SB5.hasDensityOne_compl_range` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.asymp_zero_of_support` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.exists_gt_of_hasDensityOne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.exists_sparse_in` | no | propext, Classical.choice |  |
| ScottishBook5 | `SB5.row_finite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.not_bounded_support` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.le_rowBound` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.humpVal_spec` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.hump` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.all_sequences` | no | propext, Classical.choice, Quot.sound | `ScottishBook5.scottish_book_5.variants.all_sequences` |
| ScottishBook5 | `SB5.bounded` | no | propext, Classical.choice, Quot.sound | `ScottishBook5.scottish_book_5` |
| ScottishBook5 | `SB5.cesaroDev_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.matrixSums_mat_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook5 | `SB5.permanent` | no | propext, Classical.choice, Quot.sound | `ScottishBook5.scottish_book_5.variants.permanent` |
| ScottishBook5 | `SB5.addendum_two_false` | no | propext, Classical.choice, Quot.sound | `ScottishBook5.scottish_book_5.variants.addendum_two_false` |
| ScottishBook52 | `ScottishBook52.norm_termC_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.summable_termC` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.tsum_termC_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.continuous_Φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.IccExtend_Φ_eventuallyEq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.Φ_mem_interior_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.IccExtend_Φ_eventuallyEq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.Φ_mem_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.not_measurableSet_of_preimage_Φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook52 | `ScottishBook52.scottish_book_52` | no | propext, Classical.choice, Quot.sound | `ScottishBook52.scottish_book_52` |
| ScottishBook52 | `ScottishBook52.scottish_book_52.variants.interior` | no | propext, Classical.choice, Quot.sound | `ScottishBook52.scottish_book_52.variants.interior` |
| ScottishBook53 | `ScottishBook53.scottish_book_53` | no | propext, Classical.choice, Quot.sound | `ScottishBook53.scottish_book_53` |
| ScottishBook54 | `ScottishBook54.scottish_book_54_locally_convex` | no | propext, Classical.choice, Quot.sound | `ScottishBook54.scottish_book_54.variants.locally_convex` |
| ScottishBook55 | `ScottishBook55.projO_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.norm_projO_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.mem_of_projO_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.bddMod_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.BddMod.inf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.BddMod.biInf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.eq_of_forall_small` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.exists_periods` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook55 | `ScottishBook55.scottish_book_55_system` | no | propext, Classical.choice, Quot.sound | `ScottishBook55.scottish_book_55.variants.system` |
| ScottishBook55 | `ScottishBook55.scottish_book_55` | no | propext, Classical.choice, Quot.sound | `ScottishBook55.scottish_book_55` |
| ScottishBook59 | `SquaredSquare.S_pos` | no | propext |  |
| ScottishBook59 | `SquaredSquare.S_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.separated` | no | propext |  |
| ScottishBook59 | `SquaredSquare.inside` | no | propext |  |
| ScottishBook59 | `SquaredSquare.covers` | no | propext, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.BX_zero` | no | propext |  |
| ScottishBook59 | `SquaredSquare.BX_last` | no | propext |  |
| ScottishBook59 | `SquaredSquare.BY_zero` | no | propext |  |
| ScottishBook59 | `SquaredSquare.BY_last` | no | propext |  |
| ScottishBook59 | `SquaredSquare.exists_consecutive` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.Ioo_disjoint_of_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.isPerfectSquaredSquare_21` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.scottish_book_59` | no | propext, Classical.choice, Quot.sound | `ScottishBook59.scottish_book_59` |
| ScottishBook59 | `SquaredSquare.RS_pos` | no | propext |  |
| ScottishBook59 | `SquaredSquare.RS_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.R_separated` | no | propext |  |
| ScottishBook59 | `SquaredSquare.R_inside` | no | propext |  |
| ScottishBook59 | `SquaredSquare.R_covers` | no | propext, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.isPerfectSquaredRectangle_9` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook59 | `SquaredSquare.scottish_book_59_rectangle` | no | propext, Classical.choice, Quot.sound | `ScottishBook59.scottish_book_59.variants.rectangle` |
| ScottishBook6 | `LocalUniformBound.ofFin.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Lmap.congr_simp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.grp_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.grp_bounds` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.not_isSign_of_isTop` | no | propext, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.N_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.N_eq_zero_of_not_isTop` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.lt_of_N_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.applyN_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.applyN_eq_zero_of_not_isTop` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.applyN_applyN` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.T_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Tinv_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.apply_T` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.apply_Tinv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.T_rowFinite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.apply_T_Tinv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.apply_Tinv_T` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.T_bijective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.pow_facts` | no | propext |  |
| ScottishBook6 | `ScottishBook6.grp_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.isTop_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.grp_col` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.isSign_col` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.N_top_col` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.eq_col_of_N_top_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.col_injOn` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.applyN_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.lt_of_N_ne_zero_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.lt_of_N_ne_zero_of_lt'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Tinv_rowFinite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Lmap_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_Lmap` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Lmap_local` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_eq_of_Tinv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_local` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_block` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.bdd_of_tendsto` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Lmap_bdd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Mmap_bdd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.Lmap_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.abs_Lmap_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.not_equiv_normal` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook6 | `ScottishBook6.scottish_book_6` | no | propext, Classical.choice, Quot.sound | `ScottishBook6.scottish_book_6` |
| ScottishBook62 | `ScottishBook62.mem_H` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.H_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.iSup_H` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.H_iso` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.not_isCyclic_rat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.not_iso` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.scottish_book_62` | no | propext, Classical.choice, Quot.sound | `ScottishBook62.scottish_book_62` |
| ScottishBook62 | `ScottishBook62.exists_eq_top_of_fg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook62 | `ScottishBook62.scottish_book_62_fg` | no | propext, Classical.choice, Quot.sound | `ScottishBook62.scottish_book_62.variants.fg` |
| ScottishBook62 | `ScottishBook62.scottish_book_62_coHopfian` | no | propext, Classical.choice, Quot.sound | `ScottishBook62.scottish_book_62.variants.coHopfian` |
| ScottishBook63 | `ScottishBook63.mem_of_sup_zpowers_eq_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.not_isBase_rat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.not_isBase_of_mulEquiv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.tr_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_inv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.apply_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slope_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slope_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slopeHom_coe` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slope_tr` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slope_sc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.eq_tr_mul_sc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.slope_primeSc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_nat_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.sc_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.tr_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.closure_base` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.closure_ne_top_of` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.mem_fix0` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.mem_posSlope` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.mem_valKer` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.isBase_base` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.constVAddHom_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.scottish_book_63` | no | propext, Classical.choice, Quot.sound | `ScottishBook63.scottish_book_63` |
| ScottishBook63 | `ScottishBook63.Abelian.q_surjective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.Abelian.coord_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.Abelian.closure_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.Abelian.closure_ne_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.Abelian.isBase_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.Abelian.inr_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook63 | `ScottishBook63.scottish_book_63_abelian` | no | propext, Classical.choice, Quot.sound | `ScottishBook63.scottish_book_63.variants.abelian` |
| ScottishBook64 | `ScottishBook64.scottish_book_64_eidelheit` | no | propext, Classical.choice, Quot.sound | `ScottishBook64.scottish_book_64.variants.eidelheit` |
| ScottishBook64 | `ScottishBook64.scottish_book_64` | no | propext, Classical.choice, Quot.sound | `ScottishBook64.scottish_book_64` |
| ScottishBook64 | `ScottishBook64.scottish_book_64_strict` | no | propext, Classical.choice, Quot.sound | `ScottishBook64.scottish_book_64.variants.strict` |
| ScottishBook65 | `ScottishBook65.convex_monotoneMaps` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.zero_mem_monotoneMaps` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.isClosed_monotoneMaps` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.interior_monotoneMaps` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.isNowhereDense_monotoneMaps` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.toContinuousMapOn_mem_monotoneMaps_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.closure_monotoneMaps_sub_eq_univ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.scottish_book_65` | no | propext, Classical.choice, Quot.sound | `ScottishBook65.scottish_book_65` |
| ScottishBook65 | `ScottishBook65.sub_subset_two_smul_convexHull` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.convexHull_subset_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.isNowhereDense_sub_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook65 | `ScottishBook65.scottish_book_65_symmetric_hull` | no | propext, Classical.choice, Quot.sound | `ScottishBook65.scottish_book_65.variants.symmetric_hull` |
| ScottishBook65 | `ScottishBook65.scottish_book_65_closed` | no | propext, Classical.choice, Quot.sound | `ScottishBook65.scottish_book_65.variants.closed` |
| ScottishBook65 | `ScottishBook65.scottish_book_65_finiteDimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook65.scottish_book_65.variants.finiteDimensional` |
| ScottishBook66 | `ScottishBook66.q_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.rho_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.rho_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.rho_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.sep_of_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.covered_of_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.covered` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.disjoint_closedBall` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.exists_q_near` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.isClosed_closedUnion` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.accum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.contDiff_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.β_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.β_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.differentiable_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.contDiff_deriv_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.differentiable_deriv_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.continuous_deriv_deriv_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasCompactSupport_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.exists_bound_deriv_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.exists_bound_deriv_deriv_β` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.r_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.ε_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.rho_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.kept_of_ψ_ne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.kept_of_term_ne` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.eq_of_mem_balls` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.f_eq_term` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.f_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.contDiff_f_x` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.κ_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.κ_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.κε_div_r` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.κε_div_r_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.κε_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.abs_β_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_bump` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_bump'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_term` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_term'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.abs_sc_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.bound_term` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.bound_term'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.bound_term''` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.summable_geom_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_f_y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.hasDerivAt_f_y'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.diff_x` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.diff_xx` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.diff_y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.diff_yy` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.deriv_at_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.not_mixed` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.volume_B_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook66 | `ScottishBook66.scottish_book_66` | no | propext, Classical.choice, Quot.sound | `ScottishBook66.scottish_book_66` |
| ScottishBook67 | `ScottishBook67.mk_eq_nat_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.isHalf_count` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.oddHalf_isHalf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.count_mono` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.count_oddHalf_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.strategy_append` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.isLegal_strategy` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.strategy_play` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.nat_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook67.scottish_book_67.variants.nat_one` |
| ScottishBook67 | `ScottishBook67.evenHalf_isHalf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.find_mem_evenHalf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.strategyTwo_append` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67 | `ScottishBook67.nat_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook67.scottish_book_67.variants.nat_two` |
| ScottishBook67General | `ScottishBook67General.fb_finite` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.exists_pred` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.exists_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.mk_part_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.isHalf_parts` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.odd_pred` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.wins_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.rest_succ` | no | propext, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.wins_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.legal₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.legal₂` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook67General | `ScottishBook67General.scottish_book_67_parts_one` | no | propext, Classical.choice, Quot.sound | `ScottishBook67.scottish_book_67.parts.one` |
| ScottishBook67General | `ScottishBook67General.scottish_book_67_parts_two` | no | propext, Classical.choice, Quot.sound | `ScottishBook67.scottish_book_67.parts.two` |
| ScottishBook69 | `ScottishBook69.statement_centerSets_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.statement_isMetricCenter_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.isometry_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.v_re` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.v_im` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.dist_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.re_eq_of_dist_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.seg_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.centerSets_v_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.diam_v_Icc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.centerSets_v_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.centerSets_v_succ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.iInter_centerSets_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.isMetricCenter_v_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.coe_rot_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.denom_rot_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.rot_smul_I` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.re_rot_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.exists_rot_re_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.eq_v_of_re_eq_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.v_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.rot_half_pi_v` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.exists_SL2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.center_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.exists_unique_center` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.dist_of_center` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.center_of_dist` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.cosh_dist_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.ext_unique` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.exists_unique_extension` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.cosh_dist_pt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.center_of_cosh` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.not_isometric_normed` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook69 | `ScottishBook69.scottish_book_69` | no | propext, Classical.choice, Quot.sound | `ScottishBook69.scottish_book_69` |
| ScottishBook7 | `ScottishBook7.c_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.c_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.c_anti` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.abs_clamp_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.clamp_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.abs_clamp_sub_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.Φ_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.continuous_Φ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.convex_Q` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.Φ_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.isCompact_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.convex_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.single_mem_Q` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.x_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.linearIndependent_x` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.zero_mem_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.not_finiteDimensional_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook7 | `ScottishBook7.scottish_book_7` | no | propext, Classical.choice, Quot.sound | `ScottishBook7.scottish_book_7` |
| ScottishBook7 | `ScottishBook7.scottish_book_7_variants_not_closed` | no | propext, Classical.choice, Quot.sound | `ScottishBook7.scottish_book_7.variants.not_closed` |
| ScottishBook73 | `ScottishBook73.opNorm_le_of_forall_norm_apply_diag_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.mem_polarizationConstants` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.G_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.G_symm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.G_diag` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.G_basis` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.abs_prod_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.le_of_forall_G` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook73 | `ScottishBook73.scottish_book_73` | no | propext, Classical.choice, Quot.sound | `ScottishBook73.scottish_book_73` |
| ScottishBook73 | `ScottishBook73.scottish_book_73_normed` | no | propext, Classical.choice, Quot.sound | `ScottishBook73.scottish_book_73.variants.normed` |
| ScottishBook74 | `ScottishBook74.exists_word` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.Sym_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.Sym_symm` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.Sym_diag` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.Sym_basis` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.prod_word` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.card_eq_of_comp` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook74 | `ScottishBook74.scottish_book_74` | no | propext, Classical.choice, Quot.sound | `ScottishBook74.scottish_book_74` |
| ScottishBook74 | `ScottishBook74.scottish_book_74_sharp` | no | propext, Classical.choice, Quot.sound | `ScottishBook74.scottish_book_74.variants.sharp` |
| ScottishBook75 | `ScottishBook75.scottish_book_75.variants.forall_delta` | no | propext, Classical.choice, Quot.sound | `ScottishBook75.scottish_book_75.variants.forall_delta` |
| ScottishBook75 | `ScottishBook75.scottish_book_75` | no | propext, Classical.choice, Quot.sound | `ScottishBook75.scottish_book_75` |
| ScottishBook75 | `ScottishBook75.Banach.quarter_pow_mul_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.diagFun_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.norm_diagFun_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.diag_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.norm_diag_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.memℓp_half_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.u_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.diag_r` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.inner_diag_r_self` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.inner_u_r` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.abs_inner_diag_r_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.W_r_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.W_half_r` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.abs_W_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.W_smul_r` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.isBounded_W_thickening` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.not_isBounded_W_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.Banach.W_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook75 | `ScottishBook75.scottish_book_75.variants.banach_every_alpha` | no | propext, Classical.choice, Quot.sound | `ScottishBook75.scottish_book_75.variants.banach_every_alpha` |
| ScottishBook75 | `ScottishBook75.scottish_book_75.variants.banach` | no | propext, Classical.choice, Quot.sound | `ScottishBook75.scottish_book_75.variants.banach` |
| ScottishBook75 | `ScottishBook75.scottish_book_75.variants.homogeneous` | no | propext, Classical.choice, Quot.sound | `ScottishBook75.scottish_book_75.variants.homogeneous` |
| ScottishBook76 | `ScottishBook76.muH_two_eq_volume` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.muH_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.le_muH` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_proj12` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.isCompact_cube` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.convex_cube` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.O_mem_interior` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.vol_unit` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.inner_e₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.inner_e₂` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.inner_w` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_proj02` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_g₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_g₂` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.lipschitz_g₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.mem_Icc_fin2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.area_e₁` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.area_e₂` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.area_w` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook76 | `ScottishBook76.scottish_book_76` | no | propext, Classical.choice, Quot.sound | `ScottishBook76.scottish_book_76` |
| ScottishBook77 | `ScottishBook77.Blocks.mk.inj` | no | (none) |  |
| ScottishBook77 | `ScottishBook77.Blocks.mk.sizeOf_spec` | no | (none) |  |
| ScottishBook77 | `ScottishBook77.Blocks.mk.injEq` | no | propext |  |
| ScottishBook77 | `ScottishBook77.sqrt_two_mul_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.ratEquiv_coe` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.iso_fst` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.iso_snd` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.sq_sqrt_two_mul_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.dist_iso` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.not_isometric` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.scottish_book_77.parts.b` | no | propext, Classical.choice, Quot.sound | `ScottishBook77.scottish_book_77.parts.b` |
| ScottishBook77 | `ScottishBook77.Blocks.ext'` | no | propext |  |
| ScottishBook77 | `ScottishBook77.card_block` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.continuous_blk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.continuous_to_blocks` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.inseparable_iff_blk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.isEmpty_fiber_zero_A` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.isEmpty_fiber_zero_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.infinite_fiber_A` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.infinite_fiber_B` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.not_homeomorphic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook77 | `ScottishBook77.scottish_book_77.parts.a` | no | propext, Classical.choice, Quot.sound | `ScottishBook77.scottish_book_77.parts.a` |
| ScottishBook77Compact | `ScottishBook77.scottish_book_77.variants.compact` | no | propext, Classical.choice, Quot.sound | `ScottishBook77.scottish_book_77.variants.compact` |
| ScottishBook77Compact | `ScottishBook77.scottish_book_77.variants.finite` | no | propext, Classical.choice, Quot.sound | `ScottishBook77.scottish_book_77.variants.finite` |
| ScottishBook79 | `ScottishBook79.scottish_book_79` | no | propext, Classical.choice, Quot.sound | `ScottishBook79.scottish_book_79` |
| ScottishBook79 | `ScottishBook79.scottish_book_79.variants.one_dimensional` | no | propext, Classical.choice, Quot.sound | `ScottishBook79.scottish_book_79.variants.one_dimensional` |
| ScottishBook8 | `ScottishBook8.sum_sum_d2` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.coeff_mk_mul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.sum_sum_cauchy` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.sum_mul_conv` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.log_eq_of_blk_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.abs_blk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.w_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.abs_w_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.continuous_w` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.cesaro_c` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.isClosed_F` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.sum_blk_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.abs_pairing_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.scottish_book_8` | no | propext, Classical.choice, Quot.sound | `ScottishBook8.scottish_book_8` |
| ScottishBook8 | `ScottishBook8.eq_of_sum_sum_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.scottish_book_8.variants.b` | no | propext, Classical.choice, Quot.sound | `ScottishBook8.scottish_book_8.variants.b` |
| ScottishBook8 | `ScottishBook8.isClosed_FC` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.norm_pairing_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook8 | `ScottishBook8.scottish_book_8.variants.complex_factors` | no | propext, Classical.choice, Quot.sound | `ScottishBook8.scottish_book_8.variants.complex_factors` |
| ScottishBook8 | `ScottishBook8.scottish_book_8.variants.complex` | no | propext, Classical.choice, Quot.sound | `ScottishBook8.scottish_book_8.variants.complex` |
| ScottishBook82 | `ScottishBook82.isProbabilityMeasure_μ` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.fact_one_ne_top` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.countable` | no | propext, Classical.choice, Quot.sound | `ScottishBook82.scottish_book_82.variants.countable` |
| ScottishBook82 | `ScottishBook82.indepFun_of_indepOf` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.indepFun_pair` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.indepFun_triple` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.not_complete_of_two` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.measureReal_third` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.disjoint_third` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.measurableSet_third` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.coeFn_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.linearIndependent_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.not_complete_of_subsingleton` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook82 | `ScottishBook82.not_complete` | no | propext, Classical.choice, Quot.sound | `ScottishBook82.scottish_book_82.variants.not_complete` |
| ScottishBook83 | `ScottishBook83.abs_f_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.differentiableAt_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.continuous_f` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.eventually_le_of_differentiableAt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.pointwise` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.test_points` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.scottish_book_83` | no | propext, Classical.choice, Quot.sound | `ScottishBook83.scottish_book_83` |
| ScottishBook83 | `ScottishBook83.isClosed_boundSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.iUnion_boundSet` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook83 | `ScottishBook83.scottish_book_83.variants.dense_intervals` | no | propext, Classical.choice, Quot.sound | `ScottishBook83.scottish_book_83.variants.dense_intervals` |
| ScottishBook86 | `ScottishBook86.measurable_walsh` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.measurable_F` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.abs_F_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.instIsFiniteMeasureRealμ_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.memLp_F` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.integral_indicator_Ico` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.inner_φ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.orthonormal_φ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.boundedBy_φ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.ae_eq_zero_of_orthogonal` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.norm_sq_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.measurableSet_I` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.I_subset` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.disjoint_I` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.volume_I` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.inner_u` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.inner_u_φ₀` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.inner_u_u` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.u_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.not_finiteDimensional` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook86 | `ScottishBook86.scottish_book_86` | no | propext, Classical.choice, Quot.sound | `ScottishBook86.scottish_book_86` |
| ScottishBook87 | `ScottishBook87.instIsFiniteMeasureRealμ_funktor` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook87 | `ScottishBook87.scottish_book_87` | no | propext, Classical.choice, Quot.sound | `ScottishBook87.scottish_book_87` |
| ScottishBook87 | `ScottishBook87.scottish_book_87_lipschitz` | no | propext, Classical.choice, Quot.sound | `ScottishBook87.scottish_book_87.variants.lipschitz` |
| ScottishBook88 | `ScottishBook88.blk_eq_zero_of_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.blk_eq_zero_of_ge` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.mem_of_blk_ne_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.eq_of_mem_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.a_eq_sum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.a_eq_blk` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.abs_a_of_mem` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.abs_a_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.summable_abs_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.sum_blk_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.norm_sum_blk_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.sqrt_two_pow` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.block_bound` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.partial_bound` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.mazurCondition_a` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.one_le_block_sum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.not_summable` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.scottish_book_88` | no | propext, Classical.choice, Quot.sound | `ScottishBook88.scottish_book_88` |
| ScottishBook88 | `ScottishBook88.banach_remark_of` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook88 | `ScottishBook88.banach_remark` | no | propext, Classical.choice, Quot.sound | `ScottishBook88.scottish_book_88.variants.banach_remark` |
| ScottishBook89 | `ScottishBook89.e_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.norm_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.abs_apply_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.continuous_apply_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.Dfun_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.D_apply` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.norm_D_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.D_injective` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.D_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.P_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.P_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.continuous_P` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.continuous_N` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.N_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.N_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.N_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.norm_le_N` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.frontier_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.e0_mem_frontier` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.isStrictlyConvexBody_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.N_y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.one_le_N_y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.N_y_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.tendsto_N_y` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.tendsto_apply_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89 | `ScottishBook89.scottish_book_89` | no | propext, Classical.choice, Quot.sound | `ScottishBook89.scottish_book_89` |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.P_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.P_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.continuous_P` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.continuous_M` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.max_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.M_add_le` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.M_smul` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.M_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.norm_le_norm_P_add` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.norm_le_M` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.frontier_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.mem_frontier_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.isStrictlyConvexBody_W` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.exists_unit_weaklyNull` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.exists_counterexample` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook89OtherSpaces | `ScottishBook89.OtherSpaces.scottish_book_89_other_spaces` | no | propext, Classical.choice, Quot.sound | `ScottishBook89.scottish_book_89.variants.other_spaces` |
| ScottishBook9 | `ScottishBook9.scottish_book_9` | no | propext, Classical.choice, Quot.sound | `ScottishBook9.scottish_book_9` |
| ScottishBook9 | `ScottishBook9.scottish_book_9_variants_mycielski` | no | propext, Classical.choice, Quot.sound | `ScottishBook9.scottish_book_9.variants.mycielski` |
| ScottishBook90 | `ScottishBook90.mul_comm_of_dense_zpowers` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook90 | `ScottishBook90.scottish_book_90_variants_one_generator` | no | propext, Classical.choice, Quot.sound | `ScottishBook90.scottish_book_90.variants.one_generator` |
| ScottishBook92 | `ScottishBook92.e_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.t_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.t_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.t_le_one` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.block_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.block_et` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.partial_sums` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.sum_shift` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.P_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.Q_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.disc` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.P_pos` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.tendsto_P` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.tendsto_QP` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.e_le_of_log_lt` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.antitone_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.antitone_e'` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.not_summable_e` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook92 | `ScottishBook92.scottish_book_92` | no | propext, Classical.choice, Quot.sound | `ScottishBook92.scottish_book_92` |
| ScottishBook93 | `ScottishBook93.scottish_book_93` | no | propext, Classical.choice, Quot.sound | `ScottishBook93.scottish_book_93` |
| ScottishBook93 | `ScottishBook93.scottish_book_93.variants.euclidean` | no | propext, Classical.choice, Quot.sound | `ScottishBook93.scottish_book_93.variants.euclidean` |
| ScottishBook93 | `ScottishBook93.scottish_book_93.variants.attained` | no | propext, Classical.choice, Quot.sound | `ScottishBook93.scottish_book_93.variants.attained` |
| ScottishBook94 | `ScottishBook94.integral_cubic` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.continuous_dens` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.integral_dens` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.integral_dens_mul_center` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.integral_dens_mul_center_sq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.isCompact_C` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.integral_C_prod` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.D_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.continuous_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.D_nonneg` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.integral_D` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.second_moment` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.measurableSet_le_sum` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.chebyshev` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.sum_mean` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.T_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.normalizedIntegral_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.scottish_book_94` | no | propext, Classical.choice, Quot.sound | `ScottishBook94.scottish_book_94` |
| ScottishBook94 | `ScottishBook94.swapHalves_lt_iff` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.volume_sum_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.normalizedIntegral_eq_one_sub` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.normalizedIntegral_add_self_half` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook94 | `ScottishBook94.scottish_book_94_variants_rate` | no | propext, Classical.choice, Quot.sound | `ScottishBook94.scottish_book_94.variants.rate` |
| ScottishBook94 | `ScottishBook94.scottish_book_94_variants_printed_threshold` | no | propext, Classical.choice, Quot.sound | `ScottishBook94.scottish_book_94.variants.printed_threshold` |
| ScottishBook94 | `ScottishBook94.scottish_book_94_variants_at_threshold` | no | propext, Classical.choice, Quot.sound | `ScottishBook94.scottish_book_94.variants.at_threshold` |
| ScottishBook95 | `ScottishBook95.scottish_book_95.variants.pi` | no | propext, Classical.choice, Quot.sound | `ScottishBook95.scottish_book_95.variants.pi` |
| ScottishBook95 | `ScottishBook95.exists_injective_perm_nat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook95 | `ScottishBook95.exists_injective_pi_perm_nat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook95 | `ScottishBook95.exists_injective_of_module_rat` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook95 | `ScottishBook95.scottish_book_95` | no | propext, Classical.choice, Quot.sound | `ScottishBook95.scottish_book_95` |
| ScottishBook96 | `ScottishBook96.conj_swap_one_apply_zero` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook96 | `ScottishBook96.mem_S` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook96 | `ScottishBook96.not_compactSpace` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook96 | `ScottishBook96.scottish_book_96_variants_hausdorff` | no | propext, Classical.choice, Quot.sound | `ScottishBook96.scottish_book_96.variants.hausdorff` |
| ScottishBook96 | `ScottishBook96.scottish_book_96` | no | propext, Classical.choice, Quot.sound | `ScottishBook96.scottish_book_96` |
| ScottishBook99 | `ScottishBook99.rectangleSigma_eq` | no | propext, Classical.choice, Quot.sound |  |
| ScottishBook99 | `ScottishBook99.scottish_book_99` | no | propext, Classical.choice, Quot.sound | `ScottishBook99.scottish_book_99` |
| ScottishBook99 | `ScottishBook99.scottish_book_99_projective_of_CH` | no | propext, Classical.choice, Quot.sound | `ScottishBook99.scottish_book_99.variants.projective_of_CH` |

## For manual review: natural-number exponent that is not a literal

Statements whose type contains `b ^ e` with `e : ℕ` not a literal and base outside `ℕ`. Often correct (e.g. `x ^ k` in a polynomial), but an untyped `∃ β > 0, … ^ β` elaborates to `β : ℕ`, which once made a statement wrong. Check by hand.

- `ScottishBook73.scottish_book_73` (l. 45)
- `ScottishBook73.scottish_book_73.variants.normed` (l. 69)
- `ScottishBook74.scottish_book_74` (l. 35)
- `ScottishBook74.scottish_book_74.variants.sharp` (l. 49)
- `ScottishBook75.scottish_book_75.variants.homogeneous` (l. 96)
- `ScottishBook126.scottish_book_126` (l. 40)
- `ScottishBook126.scottish_book_126.variants.measurable` (l. 56)
- `ScottishBook126.scottish_book_126.variants.probability` (l. 69)
- `ScottishBook126.scottish_book_126.variants.finite_variance` (l. 82)
- `ScottishBook146.scottish_book_146.variants.density` (l. 76)
- `ScottishBook159.scottish_book_159` (l. 39)
- `ScottishBook159.scottish_book_159.variants.threshold` (l. 55)
- `ScottishBook159.scottish_book_159.variants.mazur` (l. 69)
- `ScottishBook159.scottish_book_159.variants.mazur_necessary` (l. 85)
- `ScottishBook174.scottish_book_174` (l. 37)
- `ScottishBook174.scottish_book_174.variants.complex` (l. 58)
- `ScottishBook174.scottish_book_174.variants.continuous_norm` (l. 88)
- `ScottishBook193.scottish_book_193.variants.distribution` (l. 72)

## Forbidden constructs

None (`axiom`, `opaque`, `constant`, `native_decide`, `implemented_by`, `extern`, `unsafe`, disabled linters, `sorry` in `Funktor/` or the library).
