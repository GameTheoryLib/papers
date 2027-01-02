# Blind LaTeX Audit

Sections 1 to 6 come from a separate AI agent that saw the Lean code without comments and proofs, and was not given the paper. The formalizing agent edited the wording lightly. Section 7 was added afterwards by the formalizing agent, which had read the paper. No human has reviewed this audit.

## 1. Model

**Weak ordering.** A relation $R$ on the set $X$ of alternatives that is total ($xRy$ or $yRx$, for all $x,y$) and transitive. Read $xRy$ as "$x$ is at least as good as $y$". Reflexivity follows. (`WeakOrdering`)

**Strict preference.** $xPy$ means not $yRx$. (`P`)

**Indifference.** $xIy$ means $xRy$ and $yRx$. (`I`)

**Choice set.** The best elements of a set $A$. It can be empty when $A$ is empty or infinite. (`choice`)

```math
C(A)=\lbrace x\in A : xRy \text{ for all } y\in A\rbrace
```

**Ordering from a utility.** $xRy$ holds when $u(y)\le u(x)$, so higher is better. (`ofUtility`)

**Other orderings.**

- The opposite ordering turns an ordering upside down. (`reverse`)
- Raising $x$ puts it strictly on top and leaves the rest unchanged. (`raise`)
- Lowering $x$ puts it strictly at the bottom and leaves the rest unchanged. (`lower`)
- The ranking $x,y,z$ gives utilities $3,2,1$ to $x,y,z$ and $0$ to everything else. (`ranked`)

**List of orderings.** One weak ordering $R_i$ for each individual $i\in N$. (`Profile`)

**Social welfare function.** A map $F$ from a set $D$ of admissible lists to weak orderings of $X$. It is defined only on $D$. That the social $R$ is total and transitive is part of the definition. (`SocialWelfareFunction`)

## 2. Assumptions

**Free on a set.** $D$ is free on $S\subseteq X$ when for every list $q$ some $p\in D$ has the same comparisons as $q$ for every individual and all $x,y\in S$. Nothing is said about pairs outside $S$. Taking $q$ on $S$ only is equivalent. (`FreeOn`, `freeOn_iff_subtype`)

**An alternative rises on a set.** Going from $R_i$ to $R_i'$, the alternative $x$ rises or does not fall on $S$ when three things hold. (`RisesOn`)

- Comparisons between members of $S$ other than $x$ do not change.
- For $y\in S$, $xR_iy$ implies $xR_i'y$.
- For $y\in S$, $xP_iy$ implies $xP_i'y$.

**Positive association on a set.** Take $p,p'\in D$ and $x\in S$. Suppose $x$ rises or does not fall on $S$ for every individual. Then for $y\in S$, a social $xPy$ at $p$ implies a social $xPy$ at $p'$. Only strict social preference is preserved. The plain version takes $S=X$. (`PositiveAssociationOn`, `PositiveAssociation`)

**Independence.** For every $A\subseteq X$, if all individuals compare the members of $A$ in the same way in $p$ and $p'$, then the social choice $C(A)$ is the same. This is equivalent to a pairwise form: the social $xRy$ depends only on the individual comparisons of $x$ with $y$. (`Independence`, `independence_iff_pairwise`)

**Imposed on a set.** There are distinct $x,y\in S$ with a social $xRy$ at every $p\in D$. So society never has $yPx$. The plain version takes $S=X$. (`ImposedOn`, `Imposed`)

**Dictator on a set.** Individual $i$ is a dictator on $S$ when $xP_iy$ implies a social $xPy$, for all $x,y\in S$ and $p\in D$. Nothing is required when $i$ is indifferent. The function is dictatorial when some $i$ is a dictator on $X$. (`DictatorOn`, `Dictatorial`)

**A coalition prevails.** The coalition $V$ prevails for $x$ against $y$ when society has $xPy$ each time everyone in $V$ has $xP_iy$ and everyone outside $V$ has $yP_ix$. (`Prevails`)

## 3. Main statements

- **Consequence 1.** Let $D$ be free on $S$, with positive association on $S$, independence, and $F$ not imposed on $S$. If $x\ne y$ are in $S$ and every individual has $xP_iy$, then society has $xPy$. (`consequence1`)
- **Consequence 2.** Let $D$ be free on $S$, with positive association on $S$. If $V$ prevails for $x$ against $y$, with $x\ne y$ in $S$, then society has $xPy$ whenever all of $V$ has $xP_iy$, whatever the others think. Independence is not assumed. (`consequence2`)
- **From one pair to all pairs.** Add independence, non-imposition on $S$ and $|S|\ge 3$. A coalition that prevails for one pair of distinct members of $S$ prevails for all of them. If the coalition is a single individual, that individual is a dictator on $S$. (`Prevails.all_pairs`, `Prevails.dictatorOn`)
- **Consequence 3.** There are two individuals, and the assumptions of the previous item hold. If at some $p\in D$ individual 1 has $xP_1y$, individual 2 has $yP_2x$, and society is not indifferent, then someone is a dictator on $S$. (`consequence3`)
- **Theorem on a free set.** Let $N$ be finite and $|S|\ge 3$, where $S$ may be infinite. Let $D$ be free on $S$, with positive association on $S$ and independence. Then $F$ is imposed on $S$, or some individual is a dictator on $S$. (`possibility_theorem_on`)
- **Theorem with all lists.** Let $N$ be finite, $|X|\ge 3$, and let $D$ contain all lists. Positive association and independence imply that $F$ is imposed or dictatorial. The same fact is also stated as the non-existence of a function with all the properties. (`possibility_theorem`, `no_social_welfare_function`)
- **A stronger statement is false.** The statement says: for finite $N$, any $D$ and $F$, and any $S$ with $|S|\ge 3$ and $D$ free on $S$, positive association on $X$ and independence imply that $F$ is imposed or dictatorial on $X$. The file proves its negation. (`PrintedTheorem`, `printed_theorem_fails`)

## 4. Counterexamples

**The mirror rule.** There are two copies of three items, so six alternatives. Individual $i$ chooses an ordering $r_i$ of the three items and a favourite copy. Both copies are ordered by $r_i$, and the favourite copy lies strictly above the other. Society takes the opposite of the list of individual 1. The set $S$ is the first copy. (`mirror`, `mirrorLists`, `firstCopy`)

- *Free on* $S$: yes, because $r_i$ is arbitrary.
- *Positive association on* $X$: holds only trivially. If $x$ alone rises, the other copy fixes $r_i$, and another item, seen in both copies, fixes the favourite copy. So the list does not change. (`twin_eq_of_risesOn`)
- *Independence:* yes, because each social comparison reads one comparison of individual 1.
- *Not imposed, even on* $X$: any strict comparison of two alternatives can be obtained from $r_1$ or the favourite copy.
- *No dictator, even on* $S$: if both individuals have $xP_iy$, society has $yPx$. (`mirror_against_all`)

What fails is positive association on $S$. If $x$ moves from below $y$ to above $y$ for individual 1, society moves from $xPy$ to $yPx$.

**The split rule.** There are three regular alternatives and an extra one. Each individual orders the regular ones freely and puts the extra one strictly above or strictly below all of them. Individual 1 orders the regular alternatives for society, and individual 2 places the extra one. (`split`, `splitLists`, `regular`)

Each pair is decided by one fixed individual, so positive association holds on every set, and independence holds. The rule is not imposed. Individual 1 is a dictator on the regular alternatives, but nobody is a dictator on $X$. So "dictator on $S$" cannot be improved to "dictator on $X$". This example alone also refutes the stronger statement.

**The mirror economy.** The rule is again the opposite of the list of individual 1, now on the economic domain of Section 5. Positive association on all distributions holds trivially, because another distribution with the same own bundle fixes the position of $x$. Independence holds. The rule is not imposed on the three rows of the table and has no dictator there. (`mirrorEconomy`, `Individualistic.eq_of_risesOn`)

**A single list.** If $D$ has at most one list and $X$ has two distinct alternatives, every $F$ is imposed. (`imposed_of_single_list`)

## 5. Concrete instances

**The serial rule.** There are two individuals, three alternatives, and all lists are admissible. Society follows the strict preference of individual 1 and uses individual 2 to break ties. The rule satisfies positive association and independence, is not imposed, and is dictatorial. It sometimes differs from the ordering of individual 1. (`serial`, `serial_dictatorial`, `serial_ne_first`)

**An economy.** A distribution gives each of two individuals a bundle in $\mathbb{N}^2$. Each individual is indifferent when the own bundle is the same, and strictly prefers a bundle that is larger in the componentwise order. The table contains three distributions. (`individualisticLists`, `table`)

- First row: $(5,1)$ for individual 1 and $(5,9)$ for individual 2.
- Second row: $(4,2)$ and $(6,8)$.
- Third row: $(3,3)$ and $(7,7)$.

Each row sums to $(10,10)$. No bundle in the table dominates another, for either individual, and the domain is free on the table. So positive association on the table and independence imply that $F$ is imposed on the table or has a dictator there. (`economy_possibility_theorem`)

**Games.** Order the action profiles of a game by the payoff of each player. A profile $s$ is a Nash equilibrium exactly when every player has $sR_is'$ for each own unilateral deviation $s'$. This restates the definition and is not linked to the other theorems. (`isNashEquilibrium_iff_gameOrderings`)

## 6. Remarks of the blind reader

- No error was found in the definitions or statements.
- The key point is $S$ versus $X$. Positive association on $S$ applies to more pairs of lists than the version on $X$, which does not imply it. On the mirror and economic domains every $F$ satisfies the version on $X$, so the condition has no content there.
- The mirror economy does not refute the stronger statement, because it is imposed on the set of all distributions. The code claims non-imposition only on the table, which is correct.
- A pair that is always socially tied counts as imposed, and a dictator does not control ties. Both make the conclusion easier to satisfy than stricter definitions would.
- An empty $N$ is allowed. There is then one list, and the function is imposed.
- Freeness forces $D$ to be nonempty, so the main theorems are not vacuous through an empty $D$.
- Independence also covers infinite sets $A$, where $C(A)$ may be empty. By the pairwise equivalence this adds nothing.
- The file does not show that finiteness of $N$ or $|S|\ge 3$ is necessary.
- The file cannot show that the refuted statement matches the wording of the paper. The referee should compare them.

After this reading, one statement was added to the file in reply to the third remark: on the economic domain, independence alone makes every function imposed on the set of all distributions (`economy_imposed`). The blind reader derived this fact for the mirror rule but has not read the added statement.

## 7. Comparison with the paper (not blind)

- **Orderings.** Axioms I and II, Definitions 1 and 2 and the Lemma agree with Part II of the paper.
- **Conditions.** With $S=X$, positive association, independence, "imposed" and "dictatorial" match Conditions 2 and 3 and Definitions 4 and 5. Condition 1 is built into the domain $D$. Condition 2 is given in words in the paper, and the three items above are our reading of it.
- **Consequences 1 and 2.** The statements agree when there are two individuals and three alternatives. The paper takes the coalition $\lbrace 1\rbrace$ in Consequence 2.
- **Consequence 3.** The paper concludes that society is indifferent, under all five conditions. The code says that otherwise someone is a dictator, which is what the paper's proof shows.
- **Possibility Theorem.** The refuted statement is our reading of the sentence on p. 342: at least three alternatives can be ordered freely, and Conditions 2 and 3 and the words "imposed" and "dictatorial" refer to all alternatives. The theorem with all lists is the case where every alternative is free. It covers what the paper proves and extends it to any finite number of individuals.
- **Table.** The numbers agree with the table on p. 340.

## 8. Second blind reading

A second AI session read the file without comments and with neutral names, so nothing pointed to the source. Its definitions and statements agree with sections 1 to 5. It checked every concrete example by hand and found no error. It added these remarks:

- The positive theorem reads Condition 2 on the free set $S$, and the refuted theorem reads it on all alternatives. This difference decides the result, so a human should compare it with the paper first.
- On the lists used for the counterexample, a rise of one alternative without any other change is impossible unless nothing changes. Condition 2 then holds for every function, which is why the counterexample works.
- The rule for two commodities is imposed on the set of all distributions. It is not a second counterexample to the printed theorem.
- The theorems also allow an empty set of individuals. The function is then imposed.
