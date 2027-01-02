# Perfect Equilibrium in a Bargaining Model (Lean 4)

![Axioms Verified](https://img.shields.io/badge/axioms-Verified-146c43) ![Lean v4.36.0](https://img.shields.io/badge/Lean-v4.36.0-4d227a) [![Built with GameTheoryLib](https://img.shields.io/badge/Built%20with-GameTheoryLib-4a237a)](https://gametheorylib.org/) ![Blind LaTeX Audit](https://img.shields.io/badge/blind%20audit-included-9c1963) ![License Apache-2.0](https://img.shields.io/badge/license-Apache--2.0-475569)

Lean 4 formalization of **Ariel Rubinstein**, *Perfect Equilibrium in a Bargaining Model*, Econometrica, 50(1), 97–109, (1982), built on [GameTheoryLib](https://github.com/GameTheoryLib/GameTheoryLib).

[DOI](https://doi.org/10.2307/1912531) · [Interactive Audit Report](https://gametheorylib.org/papers/Rub82/AUDIT_REPORT.html) · [Interactive Blueprint Graph](https://gametheorylib.org/papers/Rub82/dep_graph.html) · [Audit Report (PDF)](AUDIT_REPORT.pdf) · [LaTeX Source](AUDIT_REPORT.tex) · [Blind LaTeX Audit](BLIND_AUDIT.md)

## Formalization scorecard

**Lean axiom check** · Verified · 27/27 results checked · only standard axioms (InspectPaper.lean)

The report authors classify the paper results below. The axiom check covers the in-scope Lean declarations.

| Proved as stated | Proved (fixed / qualified) | Refuted (counterexample) | Out of scope |
|---:|---:|---:|---:|
| **17** | **9** | **1** | **1** |

## Audit provenance & disclosure

- **Paper version audited:** Published version, Econometrica 50(1), 97–109, January 1982 (scanned PDF) *(audited 2026-12-29)*
- **Formalization model / tooling:** Claude Opus 5.6
- **Blind audit model:** Claude Opus 5.6 (two separate sessions, neither given the paper)
- **Human semantic review:** One colleague of the contributor read this report. No human has checked the Lean statements against the paper.
- **Non-vacuity witness:** [`Rub82.main_theorem_half`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L2212) *(Verified: compiled · standard axioms · applies paper result)* — Applies the Theorem to discounting factors 1/2 and 1/2 and computes the unique equilibrium partition 2/3.
- **Errata / author status:** Found during formalization. Not reported to the author and not checked against the paper by a human.
- **License:** Apache-2.0

## Audit findings

*Summary: 3 discrepancies / counterexamples · 1 strengthening · 2 routine cases completed.*

- ❌ **Continuity (A-4) must hold in both directions** ((A-4), p. 101; Propositions 2–3 and Theorem, pp. 105–106 · *Counterexample*): The proofs treat $d_1$ and $d_2$ as continuous and assume that an exact indifference exists. That needs the reverse closure as well. With the printed form, $d_1$ can jump, (A-5) can hold vacuously, and $\Delta$ need not be connected. (`Rub82.printed_theorem_fails`)
- 🔧 **Conclusion 1 (1) needs a cost of at most 1** (Conclusion 1, p. 107 · *Discrepancy*): When $c_2>1$ the number $c_2$ is not a partition. The equation $`x=\min\{y+c_2,1\}`$ used in the proof gives $x=1$. In part (2) the lower end of the interval is $\min(c,1)$ for the same reason. (`Rub82.printed_conclusion1_fails`)
- 📝 **A discounting factor of 1 is outside the assumptions** (Family II, p. 101; Conclusion 2, p. 108 · *Routine case*): With $\delta_i=1$ player $i$ is indifferent to delay, so (A-2) fails and the Theorem does not apply. Conclusion 2 is still true. We prove it from a version of the Theorem in which only one player needs to be impatient. (`Rub82.discount_one_violates_time`)
- 📝 **Every perfect equilibrium must be shown to reach agreement** (Lemmas 1–4, pp. 103–104 · *Routine case*): A continuation could be perpetual disagreement, where neither exists. We rule this out using continuity and the impatience of one player. Continuity is also used for a player whose portion is zero, a case on which (A-2) is silent. We have not settled whether the lemmas can fail from (A-1) and (A-2) alone. (`Rub82.IsPerfect.exists_agree`)
- 🔧 **Reversed sign in the example of delayed agreement** (§6, p. 108 · *Discrepancy*): Player 2 rejects $s^1$ only if $1-\varepsilon(s^1)-c\ge 1-s^1$, which means $\varepsilon(s^1)\le s^1-c$. This agrees with the definition of $\varepsilon$ on p. 107. The last restriction concerns $\varepsilon(x_0)$. The partition that both players prefer to reach at once is $\varepsilon(x_0)$. (`Rub82.delayed_agreement`)
- ✨ **The Theorem holds under weaker assumptions** (Theorem, p. 106 · *Strengthening*): Only one player has to be impatient. Stationarity (A-3) is not used, because the definition of perfect equilibrium already restarts the clock after each rejection. This does not cover preferences over calendar time. As a consequence, Conclusion 2 does not need a strictly positive discounting factor, and Conclusion 1 allows a zero cost. (`Rub82.main_theorem_weak`)

## Modeling assumptions & verification scope

- **Strategies:** One type for both roles: a proposal and an answer after every list of rejected offers (`Strategy`). *(The coordinates of the wrong parity are never read, so outcomes and equilibria are the same.)*
- **Continuity (A-4):** `Axioms` asks for both. `PrintedAxioms` keeps the printed form and is used for Proposition 1, the §3 Proposition and the counterexample. *(Needed for the Theorem, as the counterexample shows.)*
- **Perpetual disagreement in families I and II:** Disagreement is never better than an agreement, and is worse than one with a positive portion (`IsFixedCost`, `IsDiscounting`). *(The rank against a zero portion is left open, so the results hold for every such completion.)*
- **Clock in subgames:** The same (`IsPerfect`). *(Stationarity is built into the definition of equilibrium.)*
- **Stationarity across several periods:** A separate hypothesis `ShiftInvariant`, used only for the subgame check and the delay example. *(Both families satisfy it. The Theorem does not use it.)*
- **Link with the library:** Each subgame is a `TwoPlayerGame` with ranked outcomes as payoffs, and Nash equilibrium is the library's. *(The library's extensive games are finite trees with real payoffs, so they do not apply.)*

## Dependency graph (classical Lean blueprint)

[![Blueprint dependency graph](dep_graph.svg)](https://gametheorylib.org/papers/Rub82/dep_graph.html)

*Click the graph (or open [the interactive blueprint](https://gametheorylib.org/papers/Rub82/dep_graph.html)) for full-screen pan/zoom, search, hover prerequisite/dependent highlighting, and clickable LaTeX statement popups.*

> **Legend:** Rectangles = definitions & structures · Ellipses = theorems & lemmas · Green = proved as stated · Amber = proved with corrected hypothesis/formula · Red = refuted by counterexample · Dashed = out of scope · Purple = `GameTheoryLib` foundation.

## Paper-to-Lean map

| Paper result | Status | Lean declaration | Notes |
|---|---|---|---|
| **Bargaining game** | ✅ Proved | [`Rub82.outcome`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L132) | Alternating offers in $[0,1]$; the outcome $P(f,g)$ is the first accepted offer and its period, or perpetual disagreement. |
| **Assumptions (A-1)–(A-5)** | 🔧 Proved (fixed) | [`Rub82.Axioms`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L217) | Ordinal preferences over (partition, period) pairs. Continuity (A-4) is required in both directions. |
| **Nash equilibrium** | ✅ Proved | [`Rub82.bargainingGame`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L323) | The bargaining game as a two-player strategic game of the library, with outcomes ranked by each player. |
| **Proposition (§3)** | ✅ Proved | [`Rub82.nash_proposition`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L998) | Every partition is the outcome of some Nash equilibrium. |
| **Perfect equilibrium** | ✅ Proved | [`Rub82.IsPerfect`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L141) | The six conditions (P-1)–(P-6), after every sequence of rejected offers. |
| **Subgame check** | ✅ Proved | [`Rub82.IsPerfect.nash_subgame`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1043) | A perfect equilibrium is a Nash equilibrium after every history. |
| **Agreement is reached** | ✅ Proved | [`Rub82.IsPerfect.exists_agree`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L717) | No perfect equilibrium leads to perpetual disagreement. The paper uses this without stating it. |
| **Lemma 1** | ✅ Proved | [`Rub82.lemma1`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L807) | A better demand $b>a$ is countered by some $c\in B$. |
| **Lemma 2** | ✅ Proved | [`Rub82.lemma2`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L815) | The mirror image of Lemma 1 for player 2. |
| **Lemma 3** | ✅ Proved | [`Rub82.lemma3`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L825) | Player 1 has a credible reason to reject any $b$ that player 2 prefers to $a$. |
| **Lemma 4** | ✅ Proved | [`Rub82.lemma4`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L834) | The mirror image of Lemma 3 for player 2. |
| **Candidate pairs** | ✅ Proved | [`Rub82.Delta`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L172) | Pairs $(x,y)$ in which each player is just willing to accept today rather than wait. |
| **Proposition 1** | ✅ Proved | [`Rub82.proposition1`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L973) | Points of $\Delta$ give stationary perfect equilibria. |
| **Proposition 2** | 🔧 Proved (fixed) | [`Rub82.proposition2`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1405) | $\Delta$ is not empty, with continuity in both directions. |
| **Proposition 3** | 🔧 Proved (fixed) | [`Rub82.proposition3`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1415) | $\Delta$ is a closed segment parallel to the diagonal, with continuity in both directions. |
| **Proposition 4** | 🔧 Proved (fixed) | [`Rub82.proposition4`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1423) | Every perfect equilibrium partition comes from $\Delta$. |
| **Theorem** | 🔧 Proved (fixed) | [`Rub82.main_theorem`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1494) | $A=\Delta_1$ and $B=\Delta_2$ are nonempty closed intervals, and $B=A-\varepsilon$. |
| **Theorem, weaker assumptions** | ✅ Proved | [`Rub82.main_theorem_weak`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1446) | The same conclusion when delay is costless for one of the players. |
| **Theorem as printed** | ❌ Counterexample | [`Rub82.printed_theorem_fails`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L2158) | With (A-4) read literally, $\Delta_1$ can be the two-point set $`\{2/5,13/20\}`$. |
| **Conclusion 1 (1)** | 🔧 Proved (fixed) | [`Rub82.conclusion1_gt`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1743) | If $c_1>c_2$, the only equilibrium partition is $\min(c_2,1)$. |
| **Conclusion 1 (2)** | 🔧 Proved (fixed) | [`Rub82.conclusion1_eq`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1767) | If $c_1=c_2=c$, the equilibrium partitions are $[\min(c,1),1]$. |
| **Conclusion 1 (3)** | ✅ Proved | [`Rub82.conclusion1_lt`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1798) | If $c_1<c_2$, player 1 gets the whole pie. |
| **Conclusion 2** | 🔧 Proved (fixed) | [`Rub82.conclusion2`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1820) | With discounting, the only equilibrium partition is $(1-\delta_2)/(1-\delta_1\delta_2)$. |
| **Immediate agreement** | ✅ Proved | [`Rub82.immediate_agreement`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L844) | If $A\cap B=\emptyset$, agreement comes in the first period. |
| **Delayed agreement (§6)** | 🔧 Proved (fixed) | [`Rub82.delayed_agreement`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L1915) | With equal costs, some perfect equilibria waste one period. |
| **Example: factors 1/2** | ✅ Proved | [`Rub82.main_theorem_half`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L2212) | The Theorem applied to a concrete game: player 1 gets two thirds. |
| **Example (§3)** | ✅ Proved | [`Rub82.half_not_perfect`](https://github.com/GameTheoryLib/papers/blob/main/papers/Rub82/Rub82.lean#L2235) | The equal split supported by a Nash equilibrium is not perfect when $c_1=0.1$ and $c_2=0.2$. |
| **Time-varying preferences** | ⏭️ Out of scope | — | Remarks on models whose preferences depend on the period. |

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
  Rub82 Rub82 inspect.json
node .lake/packages/GameTheoryLib/scripts/paper-report/generate.mjs \
  --manifest paper.json --inspect inspect.json --audit BLIND_AUDIT.md --out .
```
