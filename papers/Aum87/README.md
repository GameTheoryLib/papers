# Correlated Equilibrium as an Expression of Bayesian Rationality (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **Robert J. Aumann**, *Correlated Equilibrium as an Expression of Bayesian Rationality*, Econometrica, 55(1), 1–18, (1987), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.2307/1911154) · [Interactive Audit Report](https://gametheorylib.org/papers/Aum87/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/Aum87/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 13/13 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **11** | **1** | **1** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published PDF from JSTOR (Econometrica 55(1), 1–18, 1987) *(audited 2026-12-29)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** One colleague of the contributor read this report. No human has checked the Lean statements against the paper.
- **Non-vacuity witness:** [`Aum87.chicken_mainTheorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L476) *(Verified: compiled · standard axioms · applies paper result)* — Applies the Main Theorem to a three-state information system for chicken (Figures 4 and 5).
- **Errata / author status:** Found by the AI formalizer and checked in Lean. Not checked against the paper by a human and not sent to the author or the journal.
- **License:** Apache-2.0

## Audit findings

*Summary: 1 discrepancy / counterexample · 1 strengthening · 1 routine case completed.*

- ❌ **Correlated equilibria of zero-sum games need not mix optimal pairs** (Footnote 14, p. 14 · *Counterexample*): The failing claim is $`\mu\in\mathrm{conv}\{x\otimes y: x,y\text{ optimal}\}`$. A correlated equilibrium only requires each conditional law of the opponent's action to be optimal, which is weaker. The Main Theorem does not use the footnote. The remark it is attached to (a unique pair of optimal strategies, both pure, is the only correlated equilibrium) follows by hand from the corrected statement. (`Aum87.footnote14_counterexample`)
- 📝 **States whose information cell has probability zero** (Section 3, p. 7 and Section 4(d), p. 11 · *Routine case*): The paper does not say what happens at cells of prior probability zero, where the conditional expectation is undefined. Condition (2.2) says nothing about suggestions of probability zero, so the converse needs a convention there. (`Aum87.converse`)
- ✨ **Only the support of the prior has to be finite** (Section 3, p. 6 and Section 4(c), p. 10 · *Strengthening*): The proof uses finiteness only to sum over cells of positive probability. (`Aum87.mainTheorem`)

## Modeling assumptions & verification scope

- **Probability spaces:** Laws are finitely supported (`StdSimplex ℝ Ω`) on an arbitrary set; the space in the definition of a correlated equilibrium distribution is `Fin n`. *(Contains the finite case. Priors that are not finitely supported are not covered.)*
- **Zero-probability cells:** `IsRationalAt` holds automatically at a state whose cell has prior probability zero. *(Weakest reading of the hypothesis in the Main Theorem. The converse is given with all states of positive probability.)*
- **Partitions and common knowledge:** Equivalence relations (`Setoid Ω`); the meet is the generated equivalence relation, and an event is common knowledge at a state when it contains the state's cell in the meet (Aumann 1976). *(Same objects. Lean orders partitions the other way, so the meet is written as a supremum.)*
- **Common knowledge theorem:** The prior is conditioned on that event, and the true state is assumed to have positive prior probability. *(The conclusion is about the conditional law of actions, not the law under the original prior.)*
- **Zero-sum sign convention:** GameTheoryLib's `ZeroSumGame` uses costs of the row player, so the matrix enters with a minus sign. *(Only a change of sign; optimal pairs are the saddle points of the mixed extension.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/Aum87/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/Aum87/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Def. 2.1** | ✅ Proved | [`Aum87.isCEDistribution_iff`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L87) | Correlated equilibrium distributions as laws of random action profiles, shown equivalent to GameTheoryLib's condition on the law. |
| **Prop. 2.3** | ✅ Proved | [`Aum87.proposition_2_3`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L98) | In finite two-person games they are the laws that satisfy the linear inequalities (2.4) and (2.5). |
| **Info. system** | ✅ Proved | [`Aum87.InformationSystem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L146) | States, a prior and an information partition for each player, and the actions chosen at each state. |
| **Rationality** | ✅ Proved | [`Aum87.InformationSystem.IsRationalAt`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L171) | The chosen action maximizes expected payoff given the player's information, if that has positive probability. |
| **Main Theorem** | ✅ Proved | [`Aum87.mainTheorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L317) | With a common prior, Bayes rationality at every state makes the action law a correlated equilibrium distribution. |
| **Converse** | ✅ Proved | [`Aum87.converse`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L349) | §4(d): every correlated equilibrium distribution arises this way, with all states of positive probability. |
| **§4(g)** | ✅ Proved | [`Aum87.isCEDistribution_iff_1974`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L381) | The 1974 definition, with extra private information, gives the same distributions. |
| **§4(h)** | ✅ Proved | [`Aum87.mainTheorem_commonKnowledge`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L397) | Common knowledge of rationality at one state suffices for the conditional action law. |
| **§5, priors** | ✅ Proved | [`Aum87.mainTheorem_subjective`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L305) | With distinct priors the same argument gives a subjective correlated equilibrium. |
| **Figs. 4–5** | ✅ Proved | [`Aum87.chicken_mainTheorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L476) | The Main Theorem applied to chicken. Each player expects $5$. |
| **Figs. 6–7** | ✅ Proved | [`Aum87.figure7_not_isCEDistribution`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L562) | With distinct priors, rational players of a zero-sum game both expect $3$, and neither law is a correlated equilibrium distribution. |
| **Footnote 14** | ❌ Counterexample | [`Aum87.footnote14_counterexample`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L661) | A $4\times4$ zero-sum game has a correlated equilibrium that is not a mixture of optimal pairs. |
| **Note 14 fixed** | 🔧 Proved (fixed) | [`Aum87.footnote14_corrected`](https://github.com/GameTheoryLib/papers/blob/main/papers/Aum87/Aum87.lean#L679) | Given any suggestion, the law of the opponent's action is an optimal strategy of the opponent. |
| **Not covered** | ⏭️ Out of scope | — | General priors (§4(c)) and side remarks of §§2, 4(f), 5 and 6 stated without a full proof. |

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
  Aum87 Aum87 inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
