# An Iterative Method of Solving a Game (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **Julia Robinson**, *An Iterative Method of Solving a Game*, Annals of Mathematics, 54(2), 296–301, (1951), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.2307/1969530) · [Interactive Audit Report](https://gametheorylib.org/papers/Rob51/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/Rob51/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 14/14 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **13** | **0** | **1** | **0** |

## Audit provenance & disclosure

- **Paper version audited:** Published PDF (Annals of Mathematics 54(2), 296–301, 1951; JSTOR scan) *(audited 2026-12-29)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** One colleague of the contributor read this report. No human has checked the Lean statements against the paper.
- **Non-vacuity witness:** [`Rob51.main_theorem_pennies`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L1075) *(Verified: compiled · standard axioms · applies paper result)* — Applies the Theorem to an explicit vector system of period 8 in matching pennies.
- **Errata / author status:** Findings not yet checked against the paper by a human
- **License:** Apache-2.0

## Audit findings

*Summary: 1 discrepancy / counterexample · 1 strengthening · 2 routine cases completed.*

- ❌ **The last display prints min V(t) instead of min U(t)** (Last display, p. 301 · *Counterexample*): The failing claim is $\lim_{t\to\infty}\min V(t)/t=v$. The Theorem on p. 297 has $\min U(t)$, which is what the proof shows. This is a misprint. (`Rob51.last_display_min_V_false`)
- ✨ **The starting condition is not needed for the Theorem** (Definition 1, p. 296; Theorem, p. 297 · *Strengthening*): The limits hold from any starting vectors. Adding a constant to all entries of $U$ changes no choice, and the constant vanishes after division by $t$. Lemmas 3 and 4 do use the condition. (`Rob51.main_theorem_of_step`)
- 📝 **Small times in the explicit threshold of Lemma 4** (Proof of Lemma 4, pp. 300–301 · *Routine case*): The times $`0<t\le t^*`$ follow from the growth bound $2at$. At $t=0$ the announced bound fails for the zero matrix, where $a=0$ and it reads $0<0$. This was checked by hand, not in Lean. Lemma 4 as stated is not affected. (`Rob51.lemma4`)
- 📝 **Deleting a column, and the alternating rule** (Proof of Lemma 4, pp. 299–300; remark on p. 297 · *Routine case*): Both deletions are proved, and every lemma holds for both rules. The induction uses paths that follow the rule up to a finite time, so the restricted path need not be extended. (`Rob51.inequality_three_col`)

## Modeling assumptions & verification scope

- **Rows and columns:** Any finite index sets. Nonemptiness is not assumed separately, because every step picks a row and a column. *(No restriction compared with the paper.)*
- **Payoff sign:** The library writes zero-sum games as a cost for the minimizer, so the column player is the minimizer and the row player the maximizer (`matrixGame`). *(Only the order of the two players changes.)*
- **Value of the game:** `value` is the maximin over mixed strategies. Two lemmas show that every solution attains it, and the library proves that a solution exists. *(Same number as in the paper.)*
- **Two rules:** The rule is a parameter of every lemma (`Rule`). The alternating rule updates $U$ before $V$, as in the paper. *(Updating $V$ before $U$ is not stated separately.)*
- **Bound on the entries:** Any $a$ with $|a_{ij}|\le a$ for all $i,j$. *(More general than the paper.)*
- **Division by zero:** Lean sets $c/0=0$. Limits do not depend on the value at $t=0$, and the bounds from zero vectors assume $t>0$. *(No effect on the results.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/Rob51/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/Rob51/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Solution** | ✅ Proved | [`Rob51.IsSolution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L96) | A pair of mixed strategies for which inequality (1) is an equality; the common number is the value $v$. |
| **Definition 1** | ✅ Proved | [`Rob51.IsVectorSystem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L75) | Vector systems $(U,V)$, under the simultaneous rule or the alternating rule. |
| **Definition 2** | ✅ Proved | [`Rob51.RowEligible`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L107) | A row is eligible in an interval if it attains $\max V$ at some time in it. Columns are treated the same way with $\min U$ (`ColEligible`). |
| **Zero start** | ✅ Proved | [`Rob51.zero_start_bounds`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L886) | With $U(0)=0$ and $V(0)=0$, the averages bound the value from both sides. If the bounds agree, the frequencies solve the game (`zero_start_solution`). |
| **Lemma 1** | ✅ Proved | [`Rob51.lemma1`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L515) | The average gap has a nonnegative lower limit. |
| **Lemma 2** | ✅ Proved | [`Rob51.lemma2_U`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L546) | If every column is eligible in $(s,s+t)$, the entries of $U(s+t)$ lie within $2at$ of each other. The part for $V$ is `lemma2_V`. |
| **Lemma 3** | ✅ Proved | [`Rob51.lemma3`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L641) | If all rows and columns are eligible in $(s,s+t)$, the gap at time $s+t$ is at most $4at$. |
| **Inequality (3)** | ✅ Proved | [`Rob51.inequality_three_row`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L668) | If a row is not eligible, the gap grows no faster than for the matrix without this row. The case of a column is `inequality_three_col`. |
| **Lemma 4** | ✅ Proved | [`Rob51.lemma4`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L793) | The gap is eventually below $\varepsilon t$, with one threshold for all vector systems of $A$. |
| **Theorem** | ✅ Proved | [`Rob51.main_theorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L878) | Both averages converge to the value of the game, for both rules and any tie-breaking. |
| **Last display** | ❌ Counterexample | [`Rob51.last_display_min_V_false`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L1119) | The last display prints $\min V(t)/t$ instead of $\min U(t)/t$. As printed it is false; the Theorem is not affected. |
| **Any start** | ✅ Proved | [`Rob51.main_theorem_of_step`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L841) | Not in the paper: the condition $\min U(0)=\max V(0)$ can be dropped. |
| **Fictitious play** | ✅ Proved | [`Rob51.hasFictitiousPlayProperty`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L1046) | Not in the paper: every finite zero-sum game has the fictitious play property as defined in GameTheoryLib. |
| **Example** | ✅ Proved | [`Rob51.main_theorem_pennies`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rob51/Rob51.lean#L1075) | The Theorem applied to an explicit path of period 8 in matching pennies, whose value is $0$. |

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
  Rob51 Rob51 inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
