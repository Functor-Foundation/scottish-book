# `problems.json`: data for the Scottish Book problems page

One record for each of the 198 entries of the Scottish Book, for a public problems page in the style of
erdosproblems.com. The file was generated from the audit (`audit/audit.json`), our status notes and
the docstrings of the Lean statements; do not edit it by hand. Licence: CC BY 4.0.

All text fields are in English. Mathematical notation in `summary` is Markdown with inline code (`` `x` ``, as in
the Lean docstrings) and occasional TeX (`$...$`); the page should render both or strip them.

## Top level

| Field | Type | Meaning |
|---|---|---|
| `title` | string | Name of the data set. |
| `audit` | object | `date` and `repo_commit` of the audit the data come from (a commit of our development history; see the top-level README). |
| `count` | int | Number of records (198). |
| `status_classes` | list of strings | The allowed values of `status_class`, in display order. |
| `problems` | list | One record per entry, in the order of the Book (10.1 after 10, etc.). |

## Record

| Field | Type | Meaning |
|---|---|---|
| `number` | string | Entry number as in the Book (`"10.1"`, `"153"`). |
| `author` | string | Author(s) of the entry as recorded in LA-6832 (comma-separated). |
| `kind` | string | `Problem`, `Theorem`, `Definition` etc., as in the heading of the entry in LA-6832. |
| `date` | string or null | Date of the entry when LA-6832 gives one (from OCR; may contain errors). |
| `prize` | string or null | Prize offered for the solution, as recorded (from OCR; 77 corrected by hand). |
| `summary` | string | Short description of the question: the first paragraph of the docstring of the main Lean statement (or of the first variant, when there is no main statement); for entries without a statement, the title of the note. A paraphrase, except where the docstring quotes LA-6832 (see "Open points"). |
| `status_class` | string | One of `status_classes` (see below). |
| `status` | string | One or two sentences on the status, with names and years. |
| `status_sources` | list of strings | Pointers to the sources of the status: pages of Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015; the survey of Domoradzki, Stawiska and Zarichnyi (arXiv:2603.27867); LA-6832; arXiv identifiers, DOIs, zbMATH numbers and journal references (journal, volume, year) extracted automatically from our status notes. Journal references come without author and title; `This project: …` marks a status that rests on our own Lean-checked argument. |
| `statement` | bool | Whether the entry has a statement in Lean. |
| `lean_file` | string or null | Path of the statement file in the Lean repository. |
| `main_statements` | list of strings | Lean names of the main statements (the reading of the entry we consider primary). |
| `main_proved` | list of strings | Main statements proved in Lean with standard axioms only, with type identical to the recorded statement. |
| `variants` | list of strings | Lean names of variants (other readings, special cases, known partial results). |
| `variants_proved` | list of strings | Variants proved in Lean (same standard as above). |
| `variants_independent_of_ZFC` | list of strings | Variants recorded as independent of ZFC (not counted as provable). |
| `proof` | string | `full` (all main statements proved), `literal or restricted` (main statement proved in a literal or restricted reading, explained in its docstring), `partial` (some main statements proved), `variant only` (only variants proved), `refuted` (the statement as recorded is false and its negation is proved, entry 149), `none`, `no statement`. |
| `open_as_recorded` | bool | All main statements carry the label `research open` in Lean. |
| `independent_ai_review` | bool | The Lean proofs of the entry received a separate review by independent AI agents (a section in the review log of the paper). |
| `human_review` | null | Reserved for the sign-off of a human reviewer (name, date, scope, verdict). No entry has been signed yet. |
| `work_in_progress` | string or null | Why the entry is marked as work in progress in release 1.0. |
| `no_statement_label` | string or null | For entries without a statement: `no question posed`, `open-ended question`, `ill-posed according to <source>` or `direction of the answer unknown`. |
| `note` | string or null | For entries without a statement: a short note for the reader (what the entry asks, why there is no statement, what is known). |

## Status classes

| Class | Meaning |
|---|---|
| `solved` | Answered in the literature (direction in `status`). |
| `partially solved` | Some parts or cases answered. |
| `answered here` | Answered by an argument of this project (checked in Lean or, where `status` says so, by our inference), without a published source; not yet reviewed by a human expert. |
| `independent of ZFC` | The answer depends on the axioms of set theory. |
| `depends on reading` | The answer differs between the literal and the intended reading. |
| `disputed` | Sources disagree, or our reading disagrees with the commentary. |
| `open` | Open according to the latest source we found. |
| `status unknown` | We have not established the status. |
| `no question posed` | The entry is a theorem, a definition or a computation. |
| `ill-posed` | The author of the entry or a commentator calls it ill-posed or not a question. |

## Notes

- Several `summary` fields quote LA-6832 (in quotation marks), as the Lean docstrings do.
- `human_review` is empty until reviewers sign off; the review is in progress.
- Links to Lean files are given as repository paths.
