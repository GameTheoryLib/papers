# Blind LaTeX Audit: The Bargaining Problem

Sections 1-3 follow the reading of a separate session that saw only the Lean code, without comments and with neutral names, and not the paper. The formalizing agent edited that reading into the notation of the paper. Section 4 is a comparison with the paper, written by the formalizing agent. No human has checked this document. Short Lean names are given in parentheses for cross-reference.

## 1. Definitions

- **Anticipations and preference** (`PreferenceAssumptions`): Anticipations are the points of a set $K$ in a real vector space, and $pA + (1-p)B$ is the combination with probability $p$ of $A$. The preference "at least as desirable as" is total and transitive on $K$. If $A$ and $B$ are equally desirable and $0 \le p \le 1$, then $pA + (1-p)B$ is as desirable as $A$ and as $B$, and $pA + (1-p)C$ is as desirable as $pB + (1-p)C$.
- **Continuity, first version** (`ContinuityPrinted`): If $A$ is better than $B$ and $B$ better than $C$, some $pA + (1-p)C$ with $0 \le p \le 1$ is as desirable as $C$.
- **Continuity, second version** (`Continuity`): The same, with "as desirable as $B$".
- **Strict substitution** (`StrictSubstitution`): If $A$ is better than $B$ and $0 < p \le 1$, then $pA + (1-p)C$ is better than $pB + (1-p)C$.
- **Utility function** (`IsUtility`): $u(A) > u(B)$ if and only if $A$ is better than $B$, and $u(pA + (1-p)B) = p\,u(A) + (1-p)\,u(B)$ for $0 \le p \le 1$.
- **Bargaining problem** (`Problem`): A set $S \subset \mathbb{R}^2$ that is compact and convex, contains $(0,0)$, and contains a point with both coordinates positive.
- **Solution rule:** A function $c$ that assigns a point of the plane to each bargaining problem. Three conditions on $c$ are named.
- **First condition** (`Efficient`): $c(S) \in S$, and if $\alpha, \beta \in S$ with $\alpha_1 < \beta_1$ and $\alpha_2 < \beta_2$, then $\alpha \ne c(S)$.
- **Second condition** (`Independent`): If $S \subseteq T$ and $c(T) \in S$, then $c(T) = c(S)$.
- **Third condition** (`Symmetric`): For all $a, b > 0$, if the set of points $(a u_1, b u_2)$ with $(u_1,u_2) \in S$ is symmetric in the diagonal, then $a\,c_1(S) = b\,c_2(S)$.
- **Product maximizer** (`IsNashPoint`): A point $p \in S$ with $p_1, p_2 \ge 0$ such that $q_1 q_2 \le p_1 p_2$ for every $q \in S$ with $q_1, q_2 \ge 0$.
- **Bargaining over a game** (`Problem.ofGame`): For a finite two-person game and a pair of actions $d$ that stands for no cooperation, $S$ is the convex hull of the gains over $d$. Its points are exactly the expected gains of joint lotteries over pairs of actions.
- **Barter game** (`barter`): Bill owns goods worth (to Bill, to Jack): book $(2,4)$, whip $(2,2)$, ball $(2,1)$, bat $(2,2)$, box $(4,1)$. Jack owns pen $(10,1)$, toy $(4,1)$, knife $(6,2)$, hat $(2,2)$. Each chooses which of their goods to give away.
- **Money** (`withMoney`): From a set $K$ of barter gains, money gives all points $(b_1 + t, b_2 - t)$ with $b \in K$ and $t$ real.

## 2. Main Formalized Statements

- **Characterization** (`nash_solution`): If $c$ satisfies the three conditions, then for every bargaining problem $S$ the point $c(S)$ is the product maximizer. For all $q \in S$ with $q_1, q_2 \ge 0$:

```math
q_1 q_2 \le c_1(S)\, c_2(S), \qquad c(S) \in S, \quad c_1(S) \ge 0, \quad c_2(S) \ge 0.
```
- **Converse and uniqueness** (`nashAssumptions_iff`, `existsUnique_solution`): The rule that selects the product maximizer satisfies the three conditions, so exactly one rule does.
- **Unique maximizer** (`existsUnique_isNashPoint`): Every bargaining problem has exactly one product maximizer $p$. Both coordinates of $p$ are positive, and $q_1/p_1 + q_2/p_2 \le 2$ for every $q \in S$, including points with negative coordinates (`IsNashPoint.add_le_two`).
- **Scales** (`symmetricFixed_not_sufficient`, `nashAssumptions_iff_scaleCovariant`): If the third condition is required only for $a = b = 1$, some rule satisfies all three and does not maximize the product on the triangle with vertices $(0,0)$, $(8,0)$, $(0,2)$. The third condition for all $a, b > 0$ amounts to the one for $a = b = 1$ together with $c$ following every change of scale.
- **No utility, first case** (`printed_not_sufficient`): On lotteries over three outcomes, a lexicographic preference satisfies the preference assumptions, the first version of continuity and strict substitution, and has no utility function.
- **No utility, second case** (`corrected_not_sufficient`): On $[0,1]$, the preference that values only certainty satisfies the preference assumptions and the second version of continuity, and has no utility function.
- **Existence of utility** (`exists_isUtility`): On a convex set, the preference assumptions, the second version of continuity and strict substitution give a utility function.
- **Uniqueness of utility** (`IsUtility.exists_affine`): Two utility functions of one preference on a convex set satisfy $v = a u + b$ with $a > 0$. If both vanish at a common anticipation, $b = 0$.
- **Barter** (`billAndJack_solution`, `vertex_billAndJack`, `unique_deal`): Under the three conditions the solution is $(12, 5)$. It is a vertex of $S$, and the only lottery that reaches it is the certain deal of book, whip, ball and bat against pen, toy and knife.
- **Money** (`money_solution`): Let $K$ be convex with $(0,0) \in K$, and let $m > 0$ be the largest value of $b_1 + b_2$ on $K$, attained in $K$. If $S$ agrees in the first quadrant with the set that money gives from $K$, then $c(S) = (m/2, m/2)$, and every barter gain in $K$ from which money leads to $c(S)$ has total $m$.

## 3. Non-Vacuity and Soundness Checks

- Some rule satisfies the three conditions, and on the barter problem it selects $(12,5)$ (`hypotheses_hold_together`). A set $S$ as in the money statement exists for every $K$ allowed there (`exists_money_problem`).
- The blind session checked the barter numbers by hand and by listing all 512 deals. Bill gains $20 - 8 = 12$ and Jack gains $9 - 4 = 5$. Every deal satisfies $5 u_1 + 12 u_2 \le 120$, with equality for this deal only.
- Without a point that has both coordinates positive, uniqueness fails: on the segment from $(0,0)$ to $(1,0)$ every point maximizes the product (`isNashPoint_segment`).
- The blind session pointed out that the first version of continuity is trivial, since $p = 0$ always works, and asked whether the source has a misprint there.
- It also pointed out that the third condition contains the change of utility scales, that the positive gain is easy to miss inside the definition of $S$, and that compactness of $S$ is assumed, not derived from the preferences.
- It found no false, vacuous or contradictory theorem.
- The listed results depend only on the standard axioms of Lean (`propext`, `Classical.choice`, `Quot.sound`), as checked separately with `Check.lean`.

## 4. Comparison with the Paper

- The three conditions are assumptions (6), (7) and (8) of p. 159, and the characterization is the main theorem proved there. The proof follows the paper: rescale the maximizer to $(1,1)$, bound the set by $u_1 + u_2 = 2$, enclose it in a square, then apply (6) and (8) to the square and (7) to the original set.
- The third condition for all $a, b > 0$ renders the definition of a symmetric set on p. 159, where some pair of utility functions must display the symmetry.
- The first version of continuity is assumption (4) as printed on p. 156. The word $C$ at the end of its first sentence is a misprint for $B$, which gives the second version.
- Strict substitution is not in the paper. Without it, the claim on p. 157 that assumptions (1)-(5) give a utility function is false, even after the misprint is corrected.
- Compactness is an assumption in the paper as well (p. 158).
- The converse, that the product rule satisfies (6), (7) and (8), is not discussed in the paper.

## 5. Second blind reading

A second AI session read the file without comments and with neutral names, so nothing pointed to the source. Its definitions and statements agree with sections 1 to 3. It checked the examples by hand and compared all 512 deals of the barter example. It found no false or empty theorem. It added these remarks:

- The main theorem concerns rules defined on all bargaining problems, including sets with negative coordinates. Nothing is proved for rules on a smaller class of problems.
- The utility theory and the bargaining theorem are not joined. No theorem shows that the graph of a situation is compact or offers both individuals a gain. The paper assumes both.
- The barter construction asks for a single deal from which both individuals gain. A lottery between two deals would be a weaker condition.
- In the second counterexample to the utility assumptions, the corrected assumption (4) holds because no three anticipations are strictly ordered.
