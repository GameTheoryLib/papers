# Blind LaTeX audit (GS62)

A separate AI session translated the Lean code back into mathematics. It received a copy without comments and with
neutral names, and it was told not to open any other file of the project. It ran the same model that wrote the
formalization, and it recognized the subject from the content. The text below edits its report for length and restores the
names. The comparison in section 4 was then made by the formalizing session, which had the paper. No human has reviewed
either part yet.

## 1. Definitions

- **Admissions problem** (`AdmissionsProblem`): applicants $i$, colleges $A$, quotas $q_A \ge 0$, finite lists $L_i$ of colleges and $R_A$ of applicants. Applicant $i$ gives rank $\ell_i(A)$ to college $A$, and $A$ gives rank $r_A(i)$ to $i$. Smaller ranks are better. Ranks are distinct on each list and carry no meaning outside it.
- **Rank of an outcome** (`outcomeRank`): $\ell_i(A)$ if $i$ goes to a college $A \in L_i$. Being unassigned, or going to an unlisted college, has rank $\infty$.
- **Assignment** (`IsAssignment`): each applicant $i$ gets one college $\mu(i)$ or none. If $\mu(i) = A$, then $A \in L_i$ and $i \in R_A$. At most $q_A$ applicants go to $A$.
- **Blocking pair** (`Blocks`): applicant $i$ strictly prefers $A$ to $\mu(i)$, $i \in R_A$, and either $A$ has a free place or some $j$ with $\mu(j) = A$ has $r_A(i) < r_A(j)$.
- **Stable assignment** (`IsStable`): an assignment without a blocking pair.
- **Unstable in the narrow sense** (`IsUnstableAsPrinted`): there are $i, j, A, B$ with $\mu(i) = A$ and $\mu(j) = B$, $j$ strictly prefers $A$ to $B$, $j \in R_A$ and $r_A(j) < r_A(i)$. The applicant $j$ must be assigned.
- **Fair assignment** (`IsFair`): no applicant, assigned or not, prefers a college $A$ that would admit them and that has admitted someone it likes less. Free places are ignored.
- **Optimal assignment** (`IsOptimal`): stable, and every applicant ranks it at least as well as every stable assignment.
- **One stage** (`stage`): every applicant $i$ applies (`Applies`) to the best college $A \in L_i$ with $i \in R_A$ that has not rejected $i$. A college $A$ rejects (`Rejects`) an applicant if at least $q_A$ of its present applicants are better. All rejections happen at the same time.
- **Procedure** (`rejections`, `deferredAcceptance`): the stage is repeated, starting without rejections. After sufficiently many stages, everyone is assigned to the college to which they then apply, if any.
- **Application game** (`applicationGame`): every applicant applies to one college or none. A college admits an applicant if fewer than $q_A$ of its acceptable applicants are better. The payoff is the rank of the outcome in reversed order.
- **Marriage problem** (`MarriageProblem`): men $m$ and women $w$ rank all members of the other side without ties. A bijection $\sigma$ is stable if no $m$ and $w$ exist such that $m$ strictly prefers $w$ to $\sigma(m)$ and $w$ strictly prefers $m$ to $\sigma^{-1}(w)$.

## 2. Statements

The number of applicants is finite throughout. The set of colleges may be infinite unless stated otherwise.

- **Stability** (`isStable_deferredAcceptance`): the procedure gives a stable assignment.
- **Optimality** (`theorem2`): the procedure gives an optimal assignment.
- **Uniqueness** (`IsOptimal.unique`, `existsUnique_isOptimal`): there is exactly one optimal assignment.
- **Fair assignments** (`deferredAcceptance_le_of_isFair`): every applicant ranks the procedure at least as well as any fair assignment.
- **Narrow definition** (`theorem2_as_printed`): the same holds for every assignment that leaves nobody unassigned and is not unstable in the narrow sense.
- **Comparison of the definitions** (`isStable_iff_not_isUnstableAsPrinted`): if everybody is assigned and every quota is filled exactly, an assignment is stable if and only if it is not unstable in the narrow sense.
- **Failure of the narrow definition** (`theorem2_as_printed_false`): there is a problem with one place and two applicants, and an assignment that is not unstable in the narrow sense, in which one applicant is strictly better off than under the procedure.
- **Filled quotas** (`IsStable.card_eq_quota`): let the colleges be finite in number, everybody be on every list, and $\sum_A q_A$ be at most the number of applicants. Then every stable assignment fills every quota exactly.
- **Number of rejections** (`sum_card_rejections_le`, `rejections_stop`): let $q_A \ge 1$ for all $A$, and let there be $n$ applicants. There are at most $(n-1)^2$ rejections in total, and none at stage $(n-1)^2 + 1$.
- **Nash equilibria** (`isStable_iff_exists_isNashEquilibrium`): an assignment is stable if and only if it is the outcome of a pure Nash equilibrium of the application game.
- **Stable marriages** (`theorem1`): with equal finite numbers of men and women, a stable bijection exists.
- **Best for the men** (`exists_isManOptimal`): with equal numbers, the procedure with men proposing gives a stable bijection that every man ranks at least as well as every other stable bijection.
- **Proposals** (`exists_proposal`): with $n$ men and $n$ women, every woman has a proposal at stage $(n-1)^2 + 1$.
- **Unequal numbers** (`exists_wife`, `exists_husband`): in a stable assignment, every man is matched if there are at least as many women, and every woman is matched if there are at least as many men.
- **Two procedures** (`procedures_agree_iff`): with equal numbers, men proposing and women proposing give the same result if and only if there is exactly one stable bijection.

## 3. Non-vacuity and soundness checks

The auditor recomputed all examples with its own script.

- **Four applicants, two colleges** (`theorem2_sample`): the quotas are $2$ and $1$. The first college rejects the fourth applicant at the first stage, and nothing changes after that. There are exactly two stable assignments. The first applicant is strictly better off in the one given by the procedure.
- **Three men, three women** (`example1_isStable_iff`, `theorem1_example1`): exactly three stable bijections. The men get their first, second or third choices, and the women their third, second or first choices.
- **Four men, four women** (`example2_isStable_iff`, `example2_no_first_choice`): one stable bijection, in which nobody has a first choice.
- **Four roommates** (`example3_no_stable_pairing`): checked for all three pairings and all six rankings of the fourth boy.
- **Ten stages** (`exampleTen_stages`): there is one rejection at each of the first nine stages. The fourth woman gets her first proposal at stage ten:

```math
\begin{array}{c|cccc}
\text{stage} & \text{man 1} & \text{man 2} & \text{man 3} & \text{man 4} \\ \hline
1 & 1 & 1 & 2 & 3 \\
2 & 1 & 2 & 2 & 3 \\
3 & 1 & 2 & 3 & 3 \\
4 & 1 & 2 & 3 & 1 \\
5 & 2 & 2 & 3 & 1 \\
6 & 2 & 3 & 3 & 1 \\
7 & 2 & 3 & 1 & 1 \\
8 & 2 & 3 & 1 & 2 \\
9 & 3 & 3 & 1 & 2 \\
10 & 3 & 4 & 1 & 2
\end{array}
```

The auditor also tested the general theorems on 3000 small random problems and found no failure. It found no contradictory
hypotheses and no vacuous theorem. It noted these limits:

- Quotas of zero are harmless in the main theorems. The bound on the number of rejections needs positive quotas.
- The narrow definition misses unassigned applicants and free places. It must not be read as the negation of stability without the extra hypotheses.
- `theorem1` states existence only. The link to the procedure is in `exists_isManOptimal`.
- That the bound on the stages is attained is shown only for four men and four women.
- `theorem1_example1` adds nothing beyond `theorem1` and `example1_isStable_iff`.
- Nothing is said about optimality for colleges with quotas.

The auditor did not compile the code. The formalizing session did. Every theorem depends only on Lean's standard axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## 4. Comparison with the paper

- The narrow definition is the one printed on p. 10. `IsStable` completes it with unassigned applicants and free places. Theorem 2 is proved for the completed definition.
- The marriage problem, Theorem 1, Theorem 2, the bound $n^2 - 2n + 2 = (n-1)^2 + 1$, the uniqueness of the optimal assignment and all four examples match the paper. All claims about the examples are correct.
- The statement on filled quotas adds the condition that everybody is on every list.
- The paper states only one direction of the comparison of the two procedures.
- Fair assignments and the application game are not in the paper.
- The remark on a college-optimal assignment (p. 14) is not formalized.
- One small lemma was added after the blind reading: leaving everybody unassigned is never unstable in the narrow sense (`not_isUnstableAsPrinted_none`). The auditor did not see it.

## 5. Second blind reading

A second AI session read the file without comments and with neutral names, so nothing pointed to the source. Its definitions and statements agree with sections 1 to 3. It checked all examples by hand and again with its own simulation of the procedure, including the ten stages of the example on p. 13. It found no error. It added these remarks:

- Theorem 2 uses the completed definition of stability. The two definitions are proved equivalent only when every applicant is assigned and every quota is filled.
- The version of Theorem 2 for the printed definition says nothing about problems in which no assignment places every applicant.
- Applicants never apply to a college that does not list them. If they applied and were refused, the outcome should be the same, but the number of stages could differ.
- Nothing is claimed about whether applicants could gain by misreporting their preferences.
