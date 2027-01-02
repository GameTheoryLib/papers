# Notes on the formalization of Arrow (1950)

K. J. Arrow, *A Difficulty in the Concept of Social Welfare*, Journal of Political Economy
58(4), 328–346. These notes list what the paper leaves implicit, what had to be corrected, and
what the Lean file proves beyond the paper. No human has reviewed them yet.

## Corrections

1. **Three free alternatives are not enough.** The Possibility Theorem (p. 342) asks for "at
   least three alternatives" that can be ordered freely. Other alternatives may exist, on which
   the orderings are restricted. Read this way the theorem is false (`printed_theorem_fails`).
   The reason is Condition 2. It compares two lists of orderings that differ only in the
   position of one alternative, and a restricted domain may contain no such lists. The proof of
   Consequence 1 needs them, because it raises an alternative to the top.
   J. H. Blau published a counterexample to the theorem in 1957 (*The Existence of Social Welfare
   Functions*, Econometrica 25(2), 302–313). The mirror rule in the Lean file was built
   independently, and we have not compared it with Blau's example.
2. **The theorem holds in two corrected forms.**
   - `possibility_theorem`: every list of individual orderings is admissible.
   - `possibility_theorem_on`: only the alternatives of a set S are free, Condition 2 is read
     on S, and the conclusion is "imposed on S, or a dictator on S".
3. **The dictator rules only on S.** Even when Condition 2 holds on every set of alternatives,
   there may be no dictator over all alternatives (`split_not_dictatorial`). So the remark on
   p. 336, that impossibility for three alternatives gives it a fortiori for more, needs care
   when the other alternatives are not free.
4. **The two-commodity example has the same gap.** Under the individualistic assumptions of
   Part IV, a distribution is always tied with the others that give the same bundle. It can never
   rise alone, so Condition 2 over all distributions says nothing
   (`Individualistic.eq_of_risesOn`). Conditions 1–3, with a free social choice on the three
   tabulated distributions, then do not give a dictator there (`mirrorEconomy_no_dictator`).
   With Condition 2 read on the table, the theorem applies (`economy_possibility_theorem`).
5. **Condition 4 over all distributions cannot hold in that example.** The individuals agree on
   some pairs, so by Condition 3 society never changes its ranking of them (`economy_imposed`).
   The paper says on p. 338 that Condition 4 is only needed on three alternatives. Here that
   weaker form is necessary, not just convenient.
6. **One commodity (Part V, Section 3).** The paper says that a social ordering that differs from
   each individual ordering is compatible with all the conditions. With a single admissible list
   every function is imposed in the sense of Definition 4 (`imposed_of_single_list`). The paper
   does say that Conditions 2–4 become irrelevant there. Also, differing from the ordering of `i`
   is not enough for Condition 5: society may just break the ties of `i`, who is then still a
   dictator by Definition 5. This last remark is not formalized for the one-commodity world.

## Assumptions and cases that the paper leaves implicit

1. **Number of individuals.** The paper proves the case of two individuals and says that the
   result holds for any number. The Lean theorem covers any finite number, by a proof that the
   paper does not give. The paper always writes R₁, …, Rₙ, so finiteness is implicit there.
2. **Number of alternatives.** The paper's proof takes exactly three. The Lean theorem covers any
   number from three on, including infinitely many.
3. **Condition 2** is stated in words. The formal reading `RisesOn` is: the order of the other
   alternatives is unchanged, and x keeps every weak and every strict advantage.
4. **Condition 3** speaks of the social choice from a set. The choice is the set of all best
   alternatives, as in footnote 9. The paper then uses the pairwise form, which is proved
   equivalent (`independence_iff_pairwise`).
5. **Distinct alternatives.** Consequences 1–3 tacitly take x′ ≠ y′.
6. **Condition 1** has no separate statement. A social welfare function is a function on the set
   of admissible lists.

## Modeling choices

1. No structure of the library fits. Its games have payoffs and strategies, while the paper has
   orderings and no strategic behavior. The file defines `WeakOrdering` and
   `SocialWelfareFunction`. One small link is given: the players of a `StrategicGame` order the
   action profiles by payoff, and Nash equilibrium is a statement about these orderings
   (`isNashEquilibrium_iff_gameOrderings`). The theorem does not use it.
2. `R x y` means that x is at least as good as y. Utilities follow the payoff convention of the
   library: larger is better.
3. Conditions 2, 4 and 5 are defined relative to a set S. The printed conditions are the case
   where S contains all alternatives.
4. Individuals 1 and 2 of the paper are `0` and `1` in `Fin 2`.
5. Consequence 2 is stated for any coalition. The paper's version is the coalition {1}.
6. Consequence 3 is stated as "if society is not indifferent, someone is a dictator". The paper
   proves it under Conditions 1–5, which contradict each other, so the literal form would hold
   for trivial reasons.

## Not formalized

- The examples of Part I (majority voting, compensation) and the rank-order example of Part III.
- The informal discussion of Part V, except the point on one commodity listed above.
- Whether the theorem fails for infinitely many individuals.
