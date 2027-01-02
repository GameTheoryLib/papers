# Notes on assumptions: Nash, The Bargaining Problem (1950)

These notes record what the paper leaves implicit and how `Nas50b.lean` treats it. No human has
reviewed them yet.

## Main theorem (p. 159)

1. **Gain for both.** Page 158 restricts the theory to situations where both individuals could
   gain. Page 159 introduces the set S again without this condition. The formal definition of a
   bargaining problem (`Problem`) includes it, and it is needed: on the segment from (0,0) to
   (1,0) every point maximizes the product (`isNashPoint_segment`).
2. **The solution belongs to the set.** The paper says this in prose on p. 158, before (6). It is
   the field `Efficient.mem`.
3. **The solution depends only on the set.** A rule c assigns a point to each set of utility
   pairs. The paper justifies this by treating anticipations with equal utilities as equivalent.
4. **Assumption (8) covers every choice of utility scales.** The paper calls S symmetric when
   *some* pair of utility functions displays the symmetry, and (8) refers to that pair. Relative
   to fixed utilities u1, u2, this is a statement about every pair a u1, b u2 with a, b > 0
   (`Symmetric`). If (8) is read for one fixed pair only, the theorem is false
   (`symmetricFixed_not_sufficient`). Adding covariance under changes of scale to that weaker
   form gives back exactly the paper's assumptions (`nashAssumptions_iff_scaleCovariant`).
5. **Domain.** The rule is defined on all compact convex sets that contain the origin and offer
   both a gain. The proof applies (6), (7) and (8) to an auxiliary square, so the square must be
   in the domain.

## Utility theory (pp. 156-157)

6. **Misprint in assumption (4).** The last word of its first sentence is printed as C and should be B. As
   printed, probability 0 of A always satisfies it (`continuityPrinted_of_total`).
7. **Assumptions (1)-(5) are too weak even after that correction** (`corrected_not_sufficient`).
   The formal repair adds the strict form of (5) (`StrictSubstitution`, `exists_isUtility`).
   The main theorem takes the utilities as given and does not depend on this point.
8. **Anticipations** are points of a convex set in a real vector space, and `pA + (1-p)B` is the
   combination in that space. Lotteries over outcomes are the main case.
9. **Weak preference.** The relation used is "at least as desirable as", total and transitive.
   This contains (1), (2) and the last sentence of (5).

## Examples (pp. 160-162)

10. **Bill and Jack** is a two-person game in which each chooses the goods to give away. The
    available anticipations are the lotteries over pairs of such choices.
11. **Money.** Utility is taken equal to money, as in the caption of Figure 3. The unbounded strip
    of Figure 3 is not compact, so the set S is only required to agree with it in the first
    quadrant.
12. The caption of Figure 3 also says that money must change hands. That is not formalized. It
    fails in the special case where a barter deal already gives both the same gain and the largest
    total.

## Not formalized

13. The remark on p. 157 that the value of a game should depend continuously on its description is
    a viewpoint, not a claim with a proof.
