# The Bargaining Problem (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **John F. Nash, Jr.**, *The Bargaining Problem*, Econometrica, 18(2), 155–162, (1950), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.2307/1907266) · [Interactive Audit Report](https://gametheorylib.org/papers/Nas50b/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/Nas50b/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 17/17 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **14** | **1** | **2** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published version, Econometrica 18(2), 155–162, April 1950 (scanned PDF) *(audited 2026-12-30)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** None yet. No human has reviewed this work.
- **Non-vacuity witness:** [`Nas50b.hypotheses_hold_together`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L1289) *(Verified: compiled · standard axioms · applies paper result)* — Some rule satisfies (6), (7) and (8), and by the main theorem it selects (12, 5) for Bill and Jack.
- **Errata / author status:** Found during formalization. Not reviewed by a human.
- **License:** Apache-2.0

## Audit findings

*Summary: 3 discrepancies / counterexamples · 1 routine case completed.*

- ❌ **Assumption (4) is misprinted and asks for nothing** (Assumption (4), p. 156 · *Counterexample*): Probability $0$ of $A$ always gives $C$ itself, so the assumption holds for every preference. The claim on p. 157 that (1)-(5) give a utility function then fails. (`Nas50b.printed_not_sufficient`)
- ❌ **Assumptions (1)-(5) do not give a utility function, even with (4) corrected** (Assumptions (1)-(5) and the claim on p. 157 · *Counterexample*): Assumption (5) covers only equally desirable anticipations, and (4) says nothing when there are only two levels of desirability. The main theorem takes utilities as given, so it is not affected. (`Nas50b.corrected_not_sufficient`)
- 🔧 **A utility function exists after both repairs** (Claim on p. 157 · *Discrepancy*): The claim holds once the misprint in (4) is corrected and the strict form of (5) is added. The two counterexamples show that neither change can be dropped. (`Nas50b.exists_isUtility`)
- 📝 **The paper does not check that a rule with (6), (7) and (8) exists** (Main theorem, p. 159 · *Routine case*): It does not show that the rule which maximizes the product satisfies (6), (7) and (8). It does, so the assumptions are consistent and describe exactly one rule. (`Nas50b.existsUnique_solution`)

## Modeling assumptions & verification scope

- **Gain for both:** Part of the definition of a bargaining problem (`Problem.gain`). *(Needed: on the segment from $(0,0)$ to $(1,0)$ every point maximizes $u_1 u_2$ (`isNashPoint_segment`).)*
- **Utility scales in (8):** Assumption (8) is stated for all pairs $a u_1, b u_2$ with $a, b > 0$ (`Symmetric`). *(For one fixed pair only, the theorem is false (`symmetricFixed_not_sufficient`). With covariance under scale changes added, the two versions agree.)*
- **Solution as a rule on sets:** A function from bargaining problems to points of the plane, with $c(S) \in S$ as an explicit condition (`Efficient.mem`). *(The rule must be defined on all bargaining problems, because the proof uses an auxiliary square.)*
- **Anticipations:** Points of a convex set in a real vector space. *(Covers lotteries over outcomes. Used only in the utility theory part.)*
- **Barter:** A two-person game (`barter`) where each player chooses the goods to give, with all lotteries over pairs of choices. *(Goods are not divisible except through lotteries.)*
- **Money:** $S$ is a compact set that agrees with the strip in the first quadrant. *(The strip is not compact. Such a set $S$ exists for every barter set (`exists_money_problem`). The remark that money must change hands is not formalized.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/Nas50b/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/Nas50b/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Assumptions (1)-(3), (5)** | ✅ Proved | [`Nas50b.PreferenceAssumptions`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L51) | One individual compares anticipations by a total and transitive relation that respects mixtures of equally desirable anticipations. |
| **Utility function (a), (b)** | ✅ Proved | [`Nas50b.IsUtility`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L81) | A function $u$ that represents the preference and is linear in probabilities. |
| **Assumption (4) as printed** | ❌ Counterexample | [`Nas50b.printed_not_sufficient`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L137) | With (4) as printed, a lexicographic preference satisfies (1)-(5) and has no utility function. The last word of its first sentence should be $B$, not $C$. |
| **Assumptions (1)-(5), (4) corrected** | ❌ Counterexample | [`Nas50b.corrected_not_sufficient`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L196) | Even with the misprint in (4) corrected, assumptions (1)-(5) do not give a utility function. |
| **Existence of utility (repaired)** | 🔧 Proved (fixed) | [`Nas50b.exists_isUtility`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L419) | With (4) corrected and the strict form of (5) added, a utility function exists. |
| **Utility up to scale** | ✅ Proved | [`Nas50b.IsUtility.exists_affine`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L477) | Two utility functions of the same preference satisfy $v = au + b$ with $a > 0$. If both vanish at the anticipation of no cooperation, then $b = 0$. |
| **Graph of a situation** | ✅ Proved | [`Nas50b.utilityGraph_rescale`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L595) | The graph of a situation is determined up to a change of the two utility scales, and it is convex. |
| **Bargaining problem** | ✅ Proved | [`Nas50b.Problem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L548) | A compact convex set of utility pairs that contains the origin and offers both individuals a gain. |
| **Assumptions (6)-(8)** | ✅ Proved | [`Nas50b.NashAssumptions`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L581) | Conditions on a rule $c$ that assigns to each bargaining problem $S$ a point $c(S) \in S$. |
| **Unique maximum of the product** | ✅ Proved | [`Nas50b.existsUnique_isNashPoint`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L742) | The product $u_1 u_2$ has exactly one maximizer in the first quadrant part of $S$. |
| **Supporting line** | ✅ Proved | [`Nas50b.IsNashPoint.add_le_two`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L748) | In the scales where the maximizer is $(1,1)$, all of $S$ satisfies $u_1 + u_2 \le 2$. |
| **The square of Figure 1** | ✅ Proved | [`Nas50b.NashAssumptions.square_eq`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L833) | On a square with one side on $u_1 + u_2 = 2$ and axis $u_1 = u_2$, assumptions (6) and (8) leave only $(1,1)$. |
| **Main theorem** | ✅ Proved | [`Nas50b.nash_solution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L865) | Under (6), (7) and (8), the solution is the point of the first quadrant where $u_1 u_2$ is largest. |
| **Exactly one rule** | ✅ Proved | [`Nas50b.existsUnique_solution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L920) | The rule that maximizes the product satisfies (6), (7) and (8), so exactly one rule does. |
| **Role of the utility scales** | ✅ Proved | [`Nas50b.symmetricFixed_not_sufficient`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L1013) | If (8) is read for one fixed pair of utility functions only, the theorem fails. |
| **Bill and Jack** | ✅ Proved | [`Nas50b.billAndJack_solution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L1168) | Bill gains 12 and Jack gains 5, at a vertex of the set and from one deal only. |
| **Bargaining with money** | ✅ Proved | [`Nas50b.money_solution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Nas50b/Nas50b.lean#L1239) | With money as utility, both bargainers get the same money profit. |
| **Continuity of the value (p. 157)** | ⏭️ Out of scope | — | The remark that the value of a game should depend continuously on its description is a viewpoint, stated without proof. |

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
  Nas50b Nas50b inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
