# CertCore — Report for a General Audience

This directory contains a detailed, academic-style description of the CertCore
project, written for readers who have taken an introductory programming course
but may have no prior exposure to program verification. Every concept that is
not everyday computer-science vocabulary is explained on first use.

| Document | Purpose | Length |
|---|---|---|
| [`CertCore-report.md`](CertCore-report.md) | **The main report, Part 1.** Motivation and the story of the problem, background in brief, problem statement and scope, literature review, and the proposed solution (architecture, pipeline, use cases). | Long (~40–60 minutes of reading) |
| [`CertCore-implementation-results.md`](CertCore-implementation-results.md) | **The main report, Part 2.** Full implementation walk-through (every component, its design rationale and limitations), the evaluation results, threats to validity, conclusion, and references. | Long (~40–60 minutes of reading) |
| [`background-tutorial.md`](background-tutorial.md) | **Appendix A.** A self-contained tutorial on the background material the report relies on: operational semantics, safety vs. termination, invariants, abstract interpretation, certificates, and trusted computing bases. Includes a fully worked example and a glossary. | Medium (~30 minutes of reading) |

## How to read

1. If you have never seen the words *operational semantics*, *invariant*, or
   *abstract interpretation* before, read
   [`background-tutorial.md`](background-tutorial.md) first, then the main
   report.
2. If you are comfortable with those ideas, read the main report in order —
   [Part 1](CertCore-report.md), then
   [Part 2](CertCore-implementation-results.md) — and consult the appendix
   only when a term is unclear.
3. Throughout the report, cross-references of the form *(§A.3)* point into
   the appendix.

## Status and provenance

The report describes the artifact at tag `m12` plus the small post-release fix
commit (`7f3c7f2`, "fix: tighten checker doc, canonicalise hash keys, clean
Haskell warnings"). All numbers in the evaluation section were reproduced from
the checked-in harness scripts in `bench/`; see the report's reproducibility
section for the exact commands.

The report is an expository document, not a substitute for the formal
contracts. The authoritative statements remain:

- [`docs/core/THEOREMS.md`](../core/THEOREMS.md) — the T1–T10 theorem ledger;
- [`docs/core/TCB.md`](../core/TCB.md) — the trusted computing base;
- [`docs/paper/paper-draft.md`](../paper/paper-draft.md) — the 8-page paper
  draft the report expands upon.
