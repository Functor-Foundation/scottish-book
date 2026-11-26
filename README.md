# The Scottish Book, machine-checked (release 1.0)

The Scottish Book is the notebook of problems kept by Banach, Mazur, Ulam and their colleagues in Lwów
(today Lviv, Ukraine) between 1935 and 1941. This repository records its 198 entries in Lean 4 and
proves the solved ones where we could.

**Status: under review.** This release accompanies the preprint *The Scottish Book, machine-checked*
by Miłosz Sadurski (Functor Foundation), arXiv:XXXX.XXXXX. The work is being reviewed by
mathematicians. No formal statement or result in this repository has yet been checked by a
specialist, and both the preprint and this repository will be updated as the review proceeds.

The repository is derived from [formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
(Google DeepMind), pinned at upstream commit `e4e4a9b0`, with Mathlib at `0df444a3` and Lean `v4.33.1`.
Tag `v1.0` is a single snapshot of our development history; the audit in `audit/` was run on the
development commit `c2f0d56f`, whose Lean files are identical to this snapshot except for the
copyright header of the files in `Funktor/` (see Licence).

## What is here

| Directory | Contents |
|---|---|
| `FormalConjectures/ScottishBook/` | one file per entry: the problem stated in Lean, with sources, status and reading choices in the docstring. No proofs. Format of upstream formal-conjectures. |
| `FormalConjecturesForMathlib/` | general mathematics built along the way (measure theory, topology, functional analysis, group theory and more), written to Mathlib standards with imports from Mathlib only. Our files are listed in `scripts/scottish_book_library.txt`. |
| `Funktor/` | proofs of the recorded statements, one file `Funktor/ScottishBook<n>.lean` per entry plus helper directories. `Funktor/ScottishBook153.lean` with `Funktor/Goose/` is Problem 153 (Mazur's goose). `Funktor/Open/` holds results on problems listed as open in the 2015 edition. |
| `audit/` | the audit report (`audit.md`) and its data (`audit.json`). |
| `data/problems.json` | one record per entry: author, date, short description, status with sources, whether there is a statement and a proof, and a note for entries without a statement. Schema in `data/README.md`. |

All other directories are those of upstream formal-conjectures, unchanged. The only upstream files we
changed are `lakefile.toml` (the `Funktor` library), `FormalConjecturesForMathlib.lean` (index of
modules) and this README; `scripts/scottish_book_audit.py` and `scripts/scottish_book_library.txt`
are new.

## Numbers (audit of commit `c2f0d56f`)

- Entries with a Lean statement: 188 of 198. Of the other ten, nine pose no mathematical statement
  (a definition, an open-ended request) and are listed with a reason in `data/problems.json`, and one
  is in progress.
- Statements (main statements and variants): 486. Main statements: 196.
- Statements proved: 394, of which 142 are main statements. Of these, 13 are proved only in a literal
  or restricted reading, marked as such in the audit.
- Five variants are independent of ZFC and are not counted as provable.
- Theorems in `Funktor/` and in the library: 8389 (4546 and 3843), none with `sorry`, all using only the standard
  axioms `propext`, `Classical.choice` and `Quot.sound`.

"Proved" has one meaning here: `Funktor/` contains a theorem whose type is identical to the type of
the statement in `FormalConjectures/ScottishBook/` (alpha-equivalence after normalising universe
names, which is stronger than `rfl` on types), the proof uses no `sorry`, and only the three standard
axioms. Constructions such as `axiom`, `opaque`, `native_decide` and `implemented_by` are forbidden
and checked by the audit.

A machine-checked proof shows that the Lean statement is true. It does not show that the Lean
statement says what the author of the entry meant. Each statement file explains the reading we chose.
Human review of the readings is in progress and no entry has been signed off yet; the preprint
reports the state of the review.

## Build

```
lake exe cache get
lake build Funktor
```

`lake build Funktor` builds every proof together with the statements and library modules it imports.
The first build takes a while after the Mathlib cache is downloaded. To check a single proof:

```
lake env lean Funktor/ScottishBook153.lean
```

## Reproduce the audit

```
python3 scripts/scottish_book_audit.py --out audit/
```

A full run takes about 45 minutes on a machine with a warm Mathlib cache. `--no-build` skips the
build, `--from-json audit/audit.json` only re-renders the Markdown report. The library files are read
from `scripts/scottish_book_library.txt` (the files of `FormalConjecturesForMathlib/` added or changed
relative to upstream `e4e4a9b0`). The script builds every module with `--wfail`, imports all
statements and proofs into one Lean file, collects the axioms of every theorem with
`Lean.collectAxioms` (the same as `#print axioms`), compares types, scans the sources for forbidden
constructions and writes `audit.md` and `audit.json`. The numbers above must match `audit.json`.

## How this was made

The statements and proofs were written by autonomous loops of the AI agent Claude (Anthropic),
working under rules set by the Functor Foundation: Lean as the only judge of correctness, the audit
as the only source of numbers, independent reviews of proofs and readings by separate agent
sessions, and sources read before they are cited. People set the scope and the rules and make the
publication decisions. The method is described in the preprint.

## Sources

The entries are quoted or paraphrased from S. Ulam (ed.), *The Scottish Book*, Los Alamos report
LA-6832 (1977), [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289). Statuses follow
R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), cited by page, and the
literature named in each file.

## Licence

Code: Apache License 2.0 (`LICENSE`), the licence of upstream formal-conjectures. Files inherited from
upstream keep the header "The Formal Conjectures Authors"; so do our files in
`FormalConjectures/ScottishBook/` and `FormalConjecturesForMathlib/`, which follow upstream
conventions. Files in `Funktor/` carry the header "Copyright 2026 Functor Foundation" under the same
licence; the upstream header linter is therefore switched off for the `Funktor` library in
`lakefile.toml`.

Text and data: the data in `data/` and the audit report in `audit/` are licensed under the Creative
Commons Attribution 4.0 International licence
([CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)). The text of the preprint is under the
same licence.

## Citation

M. Sadurski, *The Scottish Book, machine-checked*, preprint, arXiv:XXXX.XXXXX (2026). Code and data:
Functor Foundation, `https://github.com/Functor-Foundation/scottish-book`, release `v1.0`.

## Contact

Functor Foundation, hello@functorfoundation.org
