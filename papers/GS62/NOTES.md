# Notes on assumptions and differences

Paper: D. Gale and L. S. Shapley, *College Admissions and the Stability of Marriage*, The American Mathematical Monthly
69(1) (1962), 9–15. The Lean file is `GS62.lean`.

## Choices made in the model

- **New structure.** GameTheoryLib has no matching model. Its coalitional games have transferable utility, which does not
  fit here. `AdmissionsProblem` and `MarriageProblem` are therefore new. The library's `StrategicGame` is used in the
  section on the application game.
- **Ranks.** Preferences are given by numbers, as in the ranking matrices of the paper. A smaller rank is better.
- **Lists.** Each applicant has a finite list of acceptable colleges, and each college a finite list of acceptable
  applicants. There are no ties on a list. Ranks outside the lists are not used.
- **Unassigned applicants.** Being unassigned is worse than any college on the list. This is implicit in the paper, where
  an applicant omits only the colleges that they would never accept.
- **Assignments.** An assignment respects both lists and the quotas.
- **Finiteness.** The set of applicants is finite. The set of colleges may be infinite, because every list is finite.
  Quotas may be zero unless stated otherwise.
- **Marriage.** Everybody is on every list and all quotas are one. A set of marriages is a bijection.

## Points left implicit in the paper

- **The definition of an unstable assignment (p. 10)** mentions only applicants who are assigned to a college. It is silent
  on unassigned applicants and on free places, although both can occur in Section 4.
  - Without unassigned applicants, Theorem 2 fails as stated. One college with one place prefers applicant 2 to
    applicant 1. Admitting applicant 1 and leaving out applicant 2 is not unstable in the printed sense, but applicant 1
    is then better off than under the procedure (`theorem2_as_printed_false`).
  - Leaving everybody out is never unstable in the printed sense (`not_isUnstableAsPrinted_none`).
  - The Lean definition `IsStable` covers both cases. It agrees with the printed one if everybody is assigned and all
    quotas are filled (`isStable_iff_not_isUnstableAsPrinted`). Theorem 2 also holds for the printed definition if the
    other assignment leaves nobody out (`theorem2_as_printed`).
- **"Assuming there are enough applicants" (p. 9).** Colleges get exactly their quota if the quotas add up to at most the
  number of applicants and everybody is on every list. The second condition is not in the paper. It is needed in general:
  a college with an empty list admits nobody.
- **Stability in Section 4** is left to the reader. The proof is written out in Lean.

## Beyond the paper

- The procedure is at least as good for every applicant as any fair assignment, meaning one without justified envy. Free
  places are allowed (`deferredAcceptance_le_of_isFair`).
- The bound $`n^2 - 2n + 2`$ on the number of stages depends only on the number $`n`$ of applicants. It holds for any number
  of colleges and any positive quotas (`rejections_stop`).
- The two procedures agree exactly when there is one stable set of marriages. The paper states one direction.
- Stable assignments are the Nash equilibrium outcomes of the game in which every applicant applies to one college
  (`isStable_iff_exists_isNashEquilibrium`).

## Not covered

- The remark on p. 14 that an inverted procedure gives the unique "college optimal" assignment. The paper gives no proof
  and does not say how a college compares two sets of applicants. For marriages, the statement follows from
  exchanging the roles of men and women.
- The closing remarks of Section 6 are not mathematical claims.

No human has reviewed this work yet.
