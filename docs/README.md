# Documentation

CertCore's documentation is organized by **current contract**, **release**,
**paper**, and **historical snapshots**.

## Current core

| Document | Purpose |
|---|---|
| [`core/THEOREMS.md`](core/THEOREMS.md) | Authoritative T1–T10 ledger: proved, post-month, and proof locations |
| [`core/TCB.md`](core/TCB.md) | Trusted computing base: every trusted component and assumption |
| [`core/known-gaps.md`](core/known-gaps.md) | Deferred theorems and standing limitations |
| [`core/NONGOALS.md`](core/NONGOALS.md) | Deliberate scope fence |
| [`core/introduction.md`](core/introduction.md) | From-zero introduction to the design |
| [`core/certcore-project-plan.md`](core/certcore-project-plan.md) | Original project plan and amended DoD |
| [`core/certcore-roadmap.md`](core/certcore-roadmap.md) | Milestone roadmap |
| [`core/prior-art.md`](core/prior-art.md) | What is borrowed and what is new |

## Specifications

| Document | Purpose |
|---|---|
| [`specs/certificate-v1.md`](specs/certificate-v1.md) | Certificate wire format |
| [`specs/ast-json.md`](specs/ast-json.md) | Canonical AST JSON and program hash |
| [`specs/imp-syntax.md`](specs/imp-syntax.md) | `.imp` surface syntax |

## Release and M12

| Document | Purpose |
|---|---|
| [`release/RELEASE.md`](release/RELEASE.md) | M12 release note, claims, deviations and reproduction |
| [`release/FINAL-review.md`](release/FINAL-review.md) | Whole-project final review and release verdict |
| [`release/M12-review.md`](release/M12-review.md) | M12 milestone review |
| [`release/M12-DoD.md`](release/M12-DoD.md) | Original vs amended DoD, with explicit deviations |
| [`release/M12/M12.1.md`](release/M12/M12.1.md) | Theorem ledger reconciliation |
| [`release/M12/M12.2.md`](release/M12/M12.2.md) | Paper scope and limitations |
| [`release/M12/M12.3.md`](release/M12/M12.3.md) | Demo script/status |
| [`release/M12/M12.4.md`](release/M12/M12.4.md) | Tested clean-clone reproduction |
| [`release/M12/T3-analysis.md`](release/M12/T3-analysis.md) | Edge-annotated T3 statement and proof |
| [`release/demo.md`](release/demo.md) | Demo transcript |
| [`paper/paper-draft.md`](paper/paper-draft.md) | Eight-page-target paper draft |

## Report for a general audience

An academic-style report describing the project for readers without a
verification background, in two parts plus a tutorial appendix:

| Document | Purpose |
|---|---|
| [`report/README.md`](report/README.md) | Report index and reading guide |
| [`report/CertCore-report.md`](report/CertCore-report.md) | Part 1: motivation, background, problem statement, related work, design |
| [`report/CertCore-implementation-results.md`](report/CertCore-implementation-results.md) | Part 2: implementation walk-through, evaluation, limitations, references |
| [`report/background-tutorial.md`](report/background-tutorial.md) | Appendix A: beginner's tutorial (semantics, invariants, abstract interpretation, certificates, TCB) |

## Historical snapshots (not current status)

These are frozen records of earlier milestones. They may contain statements that
were later superseded; do not use them as the current contract.

| Directory | Contents |
|---|---|
| [`history/M1/`](history/M1/) | M1 review |
| [`history/M2/`](history/M2/) | M2 review |
| [`history/M3/`](history/M3/) | M3 review |
| [`history/M4/`](history/M4/) | M4 review/fixes |
| [`history/M5/`](history/M5/) | M5.0–M5.7, G2, differential, review/fixes |
| [`history/M6/`](history/M6/) | M6 product milestone review/fixes |
| [`history/M9/`](history/M9/) | M9 labels, routing, review, F4A/F1A/F6A/F7A |
| [`history/M10/`](history/M10/) | M10 suite/frontier/fuzzer/plot/failure-analysis records |
| [`history/M11/`](history/M11/) | M11 hardening, fuzz triage, TCB/axiom, `ble` benchmark |

See [`history/README.md`](history/README.md) for the historical-file policy.
