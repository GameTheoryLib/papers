# College Admissions and the Stability of Marriage (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **D. Gale, L. S. Shapley**, *College Admissions and the Stability of Marriage*, The American Mathematical Monthly, 69(1), 9–15, (1962), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.2307/2312726) · [Interactive Audit Report](https://gametheorylib.org/papers/GS62/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/GS62/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 21/21 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **18** | **2** | **1** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published PDF (The American Mathematical Monthly 69(1), 9–15, 1962; JSTOR scan) *(audited 2026-12-30)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** None yet. No human has reviewed this work.
- **Non-vacuity witness:** [`GS62.theorem2_sample`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1185) *(Verified: compiled · standard axioms · applies paper result)* — Applies Theorem 2 to four applicants and two colleges. Theorem 1 is applied to Example 1 in `theorem1_example1`.
- **Errata / author status:** Findings not yet reviewed by a human
- **License:** Apache-2.0

## Audit findings

*Summary: 2 discrepancies / counterexamples · 3 strengthenings · 1 routine case completed.*

- ❌ **The printed definition of an unstable assignment overlooks unassigned applicants** (First Definition of Section 2, p. 10; Theorem 2, p. 14 · *Counterexample*): The definition requires $\beta$ to be assigned to a college, but in Section 4 applicants can end up without one. The failing claim is that every applicant is at least as well off under the procedure as in any assignment that is not unstable in this sense. With the completed definition, Theorem 2 is correct. The proof of Theorem 2 has the same gap: a displaced $\beta_i$ may have no college at all. (`GS62.theorem2_as_printed_false`)
- 🔧 **The printed definition also overlooks free places** (First Definition of Section 2, p. 10 · *Discrepancy*): A college with a free place and an applicant who wants it can also upset an assignment. In the printed sense, admitting nobody at all is never unstable, so existence of a stable assignment would be trivial for college admissions. The Lean definition includes free places, and Section 4 is proved for it. If everybody is assigned and all quotas are filled, both definitions agree. (`GS62.AdmissionsProblem.not_isUnstableAsPrinted_none`)
- 📝 **The stability proof for college admissions** (Section 4, p. 14 · *Routine case*): The proof is written out in Lean. The main step is that a college that has rejected an applicant has a full quota of better applicants at every later stage. (`GS62.AdmissionsProblem.isStable_deferredAcceptance`)
- ✨ **Theorem 2 holds against a larger class of assignments** (Theorem 2, p. 14 · *Strengthening*): The proof never uses that the other assignment fills its free places. It is enough that no applicant prefers a college that admitted someone it likes less. (`GS62.AdmissionsProblem.deferredAcceptance_le_of_isFair`)
- ✨ **The bound on the number of stages depends only on the number of applicants** (Proof of Theorem 1, p. 12 · *Strengthening*): The same bound holds for $n$ applicants, any number of colleges and any positive quotas. At most $n-1$ colleges ever reject somebody, and each of them rejects at most $n-1$ applicants. (`GS62.AdmissionsProblem.rejections_stop`)
- ✨ **When the two procedures agree** (Section 3, p. 13 · *Strengthening*): The converse holds as well. (`GS62.MarriageProblem.procedures_agree_iff`)

## Modeling assumptions & verification scope

- **New structure:** GameTheoryLib has no matching model, so `AdmissionsProblem` and `MarriageProblem` are new. The library enters only through the application game. *(Theorems 1 and 2 rest on Mathlib alone.)*
- **Preferences:** Numerical ranks as in the ranking matrices, distinct on each list. A smaller rank is better. *(Only the order of the ranks matters.)*
- **Unassigned applicants:** Being unassigned is worse than every college on the list. *(Implicit in the paper.)*
- **Permitted applications:** The procedure uses only pairs that are on each other's lists. Assignments respect both lists. *(As in Section 4.)*
- **Finiteness:** Finitely many applicants. The set of colleges may be infinite, since each list is finite. Quotas may be zero, except in the bound on the stages. *(More general than the paper.)*
- **End of the procedure:** The procedure is over at the first stage without rejections. For equal numbers of men and women, every woman then has a proposal. *(Same final assignment.)*
- **Enough applicants:** The quotas add up to at most the number of applicants, and everybody is on every list. *(The second condition is added. Without it, a college with an empty list admits nobody.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/GS62/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/GS62/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Admissions problem** | ✅ Proved | [`GS62.AdmissionsProblem`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L51) | Applicants and colleges rank each other on lists without ties. College $A$ has quota $q_A$. |
| **Unstable assignment** | 🔧 Proved (fixed) | [`GS62.AdmissionsProblem.IsStable`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L104) | Stability, completed so that it covers unassigned applicants and free places. The printed version is `IsUnstableAsPrinted`. |
| **Optimal assignment** | ✅ Proved | [`GS62.AdmissionsProblem.IsOptimal`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L130) | A stable assignment that every applicant likes at least as much as any other stable one. |
| **Uniqueness of the optimum** | ✅ Proved | [`GS62.AdmissionsProblem.IsOptimal.unique`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L304) | There is at most one optimal assignment. |
| **Marriage problem** | ✅ Proved | [`GS62.MarriageProblem.IsStable`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L856) | Men and women rank each other. A set of marriages is stable if no man and woman prefer each other to their mates. |
| **Example 1** | ✅ Proved | [`GS62.example1_isStable_iff`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1063) | Exactly three of the six sets of marriages are stable. |
| **Example 2** | ✅ Proved | [`GS62.example2_isStable_iff`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1070) | The circled set of marriages is the only stable one. Nobody gets a first choice in it (`example2_no_first_choice`). |
| **Example 3 (roommates)** | ✅ Proved | [`GS62.example3_no_stable_pairing`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1088) | Four boys who have no stable division into pairs, whatever the preferences of $\delta$. |
| **Deferred acceptance** | ✅ Proved | [`GS62.AdmissionsProblem.deferredAcceptance`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L178) | The procedure in stages: applicants apply to the best college that has not rejected them, and colleges keep the best applicants up to the quota. |
| **Stability (Section 4)** | ✅ Proved | [`GS62.AdmissionsProblem.isStable_deferredAcceptance`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L627) | The procedure for college admissions gives a stable assignment. The paper leaves the proof to the reader. |
| **Number of stages** | ✅ Proved | [`GS62.MarriageProblem.exists_proposal`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L978) | With $n$ men and $n$ women, every woman has a proposal by stage $n^2-2n+2$. |
| **Ten iterations** | ✅ Proved | [`GS62.exampleTen_stages`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1131) | The procedure takes exactly ten stages in the example on p. 13, so the bound is attained for $n=4$. |
| **Theorem 1** | ✅ Proved | [`GS62.MarriageProblem.theorem1`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1021) | There is always a stable set of marriages. |
| **Unequal numbers** | ✅ Proved | [`GS62.MarriageProblem.exists_wife`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L926) | In a stable assignment, nobody on the smaller side stays single. The case of more men than women is `exists_husband`. |
| **Filled quotas** | 🔧 Proved (fixed) | [`GS62.AdmissionsProblem.IsStable.card_eq_quota`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L321) | With enough applicants, every college gets precisely its quota. The condition that everybody is on every list is added. |
| **Theorem 2** | ✅ Proved | [`GS62.AdmissionsProblem.theorem2`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L678) | The procedure gives the optimal assignment. For marriages, see `exists_isManOptimal`. |
| **Theorem 2, printed definition** | ❌ Counterexample | [`GS62.theorem2_as_printed_false`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1153) | With the printed definition of an unstable assignment, Theorem 2 fails if someone is unassigned. It holds if nobody is (`theorem2_as_printed`). |
| **The two procedures** | ✅ Proved | [`GS62.MarriageProblem.procedures_agree_iff`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L989) | Men proposing and women proposing give the same marriages exactly when only one stable set exists. |
| **Fair assignments** | ✅ Proved | [`GS62.AdmissionsProblem.deferredAcceptance_le_of_isFair`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L665) | Not in the paper: the procedure is at least as good for the applicants as any assignment without justified envy. |
| **Application game** | ✅ Proved | [`GS62.AdmissionsProblem.isStable_iff_exists_isNashEquilibrium`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L824) | Not in the paper: stable assignments are the Nash equilibrium outcomes when every applicant applies to one college. |
| **Worked example** | ✅ Proved | [`GS62.theorem2_sample`](https://github.com/GameTheoryLib/papers/blob/main/papers/GS62/GS62.lean#L1185) | Theorem 2 applied to four applicants and two colleges, with a second stable assignment that is worse. |
| **College-optimal assignment** | ⏭️ Out of scope | — | The remark on p. 14 that an inverted procedure is best for the colleges. |

## Verify locally

```sh
lake exe cache get          # download Mathlib binaries
lake build --wfail          # build with warnings as errors
lake env lean Check.lean   # print axioms of headline theorems
```

Regenerate the reports with fresh axiom evidence.

```sh
lake env lean --run \
  .lake/packages/GameTheoryLib/scripts/paper-report/InspectPaper.lean \
  GS62 GS62 inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
