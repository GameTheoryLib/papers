# A Difficulty in the Concept of Social Welfare (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **Kenneth J. Arrow**, *A Difficulty in the Concept of Social Welfare*, Journal of Political Economy, 58(4), 328–346, (1950), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.1086/256963) · [Interactive Audit Report](https://gametheorylib.org/papers/Arr50/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/Arr50/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 25/25 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **13** | **9** | **3** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published version, Journal of Political Economy 58(4), 328–346, August 1950 (scanned PDF) *(audited 2026-12-30)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** None yet. No human has reviewed this work.
- **Non-vacuity witness:** [`Arr50.serial_dictatorial`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1099) *(Verified: compiled · standard axioms · applies paper result)* — Applies the Possibility Theorem to the rule where individual 1 decides and individual 2 breaks ties, with three alternatives. All hypotheses hold together.
- **Errata / author status:** Found during formalization. That the printed theorem fails has been known since Blau (1957). The findings have not been reviewed by a human.
- **License:** Apache-2.0

## Audit findings

*Summary: 4 discrepancies / counterexamples · 1 strengthening · 1 routine case completed.*

- ❌ **Three free alternatives are not enough** (Possibility Theorem, p. 342; proof of Consequence 1, p. 340 · *Counterexample*): The proof treats the case of exactly three alternatives. With more alternatives, the admissible lists may be restricted on the others. Condition 2 compares two admissible lists that differ only in the position of one alternative, and there may be none. Then Consequence 1 fails. J. H. Blau gave a counterexample to the theorem in 1957 (Econometrica 25(2), 302–313). (`Arr50.printed_theorem_fails`)
- ❌ **The dictator rules only over the free alternatives** (Possibility Theorem, p. 342; Definition 5, p. 339; remark on more alternatives, p. 336 · *Counterexample*): Even when Condition 2 holds on every set of alternatives, the argument gives a dictator only on the alternatives that can be ordered freely. (`Arr50.split_not_dictatorial`)
- ❌ **Condition 2 is empty in the two-commodity example** (Part IV, Section 1, pp. 339–340; Part V, Section 2, p. 343 · *Counterexample*): Each distribution is tied with every other one that gives the individual the same bundle. So no distribution can rise alone, and Condition 2 over all distributions says nothing. Condition 4 over all distributions cannot hold either, because the individuals always agree on some pairs. The paper notes on p. 338 that Condition 4 is needed only on three alternatives. (`Arr50.mirrorEconomy_no_dictator`)
- 🔧 **With one commodity, Condition 4 fails** (Part V, Section 3, p. 344 · *Discrepancy*): There is only one admissible list, so the social ranking of each pair is fixed, and the function is imposed in the sense of Definition 4. The paper does call Conditions 2–4 irrelevant in this case. (`Arr50.imposed_of_single_list`)
- 📝 **Any finite number of individuals** (Part III, Section 1, p. 336; Possibility Theorem, p. 342 · *Routine case*): The step from two to any finite number is not proved in the paper. The Lean proof takes a coalition that prevails and splits it: either one member already prevails alone, or the rest prevails. The number of alternatives is any number from three on, possibly infinite. (`Arr50.possibility_theorem`)
- ✨ **Consequence 2 for coalitions** (Consequence 2, pp. 340–341 · *Strengthening*): The same argument works for any coalition in a society of any size, finite or not. It uses only Condition 2 on the free set. (`Arr50.consequence2`)

## Modeling assumptions & verification scope

- **Individuals:** Any finite set of individuals (`Finite N`). Consequence 3 keeps two individuals. *(Finiteness is used in the theorem. The file does not study infinite societies.)*
- **Alternatives:** Any set with at least three alternatives, possibly infinite. *(No finiteness is needed.)*
- **Condition 1:** The admissible lists form a set $D$, and $F$ is a function on $D$ (`SocialWelfareFunction`). *(The main theorem takes all lists. The theorem on a free set allows any $D$ that is free on $S$.)*
- **Condition 2:** The order of the other alternatives is unchanged, and $x$ keeps every weak and strict advantage (`RisesOn`). *(Read on a set $S$. The printed condition is the case where $S$ contains all alternatives.)*
- **Condition 3:** The choice is the set of all best alternatives, as in footnote 9. It may be empty for infinite sets. *(Proved equivalent to the pairwise form that the paper uses.)*
- **Library model:** No structure of the library fits, so `WeakOrdering` and `SocialWelfareFunction` are new. *(A small lemma relates the payoffs of a strategic game to orderings. The theorem does not use it.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/Arr50/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/Arr50/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Weak ordering** | ✅ Proved | [`Arr50.WeakOrdering`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L46) | A total and transitive relation $R$ on the alternatives (Axioms I and II). |
| **Lemma (a)–(f)** | ✅ Proved | [`Arr50.WeakOrdering.P.trans_le`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L85) | Elementary rules for $R$, $P$ and $I$. Part (f) is linked here, and the other parts stand next to it in the file. |
| **Social welfare function** | ✅ Proved | [`Arr50.SocialWelfareFunction`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L161) | Definition 3 with Condition 1: a social ordering for every admissible list of individual orderings. |
| **Free alternatives** | ✅ Proved | [`Arr50.FreeOn`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L167) | The individuals can order the alternatives of $S$ in any way. |
| **Condition 2** | 🔧 Proved (fixed) | [`Arr50.PositiveAssociationOn`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L178) | Positive association, read on a set $S$. The printed condition is the case of all alternatives. |
| **Condition 3** | ✅ Proved | [`Arr50.Independence`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L191) | Independence of irrelevant alternatives, stated with choice sets as in the paper. |
| **Pairwise independence** | ✅ Proved | [`Arr50.independence_iff_pairwise`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L343) | Condition 3 is equivalent to its version for pairs, which the paper uses in every proof. |
| **Imposed (Condition 4)** | ✅ Proved | [`Arr50.ImposedOn`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L200) | Definition 4, on a set $S$. Condition 4 is the negation. |
| **Dictator (Condition 5)** | ✅ Proved | [`Arr50.DictatorOn`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L212) | Definition 5, on a set $S$. Condition 5 says that there is no dictator. |
| **Consequence 1** | 🔧 Proved (fixed) | [`Arr50.consequence1`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L421) | Unanimous strict preference is followed. Condition 2 is read on the free set $S$. |
| **Consequence 2** | 🔧 Proved (fixed) | [`Arr50.consequence2`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L457) | If a coalition prevails against the opposition of all others, it always prevails. |
| **Steps (1)–(6)** | ✅ Proved | [`Arr50.Prevails.all_pairs`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L502) | A coalition that prevails for one pair prevails for every pair of $S$. |
| **Consequence 3** | 🔧 Proved (fixed) | [`Arr50.consequence3`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L572) | Two individuals with opposite preferences: society is indifferent, or someone is a dictator. |
| **Theorem on a free set** | 🔧 Proved (fixed) | [`Arr50.possibility_theorem_on`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L600) | Corrected form: Condition 2 is read on the free set, and so is the conclusion. |
| **Possibility Theorem** | 🔧 Proved (fixed) | [`Arr50.possibility_theorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L668) | Corrected form: every list of orderings is admissible. Any finite number of individuals. |
| **Conditions 1–5 conflict** | 🔧 Proved (fixed) | [`Arr50.no_social_welfare_function`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L677) | No social welfare function defined for all lists satisfies all the conditions. |
| **Theorem as printed** | ❌ Counterexample | [`Arr50.printed_theorem_fails`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L785) | False when only some of the alternatives can be ordered freely. |
| **No global dictator** | ❌ Counterexample | [`Arr50.split_not_dictatorial`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L883) | A dictator on the free alternatives need not be a dictator over all alternatives. |
| **Two-commodity example** | ✅ Proved | [`Arr50.individualisticLists_freeOn`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L912) | Under the individualistic assumptions, the three tabulated distributions can be ordered freely. |
| **Condition 2 in the example** | ❌ Counterexample | [`Arr50.mirrorEconomy_no_dictator`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1016) | With Condition 2 over all distributions, the argument does not reach the example. |
| **Theorem for the example** | 🔧 Proved (fixed) | [`Arr50.economy_possibility_theorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1116) | With Condition 2 on the table, the function is imposed or dictatorial on the table. |
| **One commodity** | 🔧 Proved (fixed) | [`Arr50.imposed_of_single_list`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1049) | With a single admissible list, every function is imposed in the sense of Definition 4. |
| **Serial rule** | ✅ Proved | [`Arr50.serial_dictatorial`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1099) | The theorem applied to a concrete rule: its hypotheses hold together. |
| **Split rule** | ✅ Proved | [`Arr50.split_dictator_exists`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L1105) | The theorem on a free set applied to a rule with a restricted domain. |
| **Orderings from a game** | ✅ Proved | [`Arr50.isNashEquilibrium_iff_gameOrderings`](https://github.com/GameTheoryLib/papers/blob/main/papers/Arr50/Arr50.lean#L241) | Link with the library: the players of a game order the action profiles by payoff. |
| **Parts I and V** | ⏭️ Out of scope | — | Voting paradox, rank-order voting, and the discussion of welfare economics. |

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
  Arr50 Arr50 inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
