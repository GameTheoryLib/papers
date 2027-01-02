module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic

/-!
# A difficulty in the concept of social welfare

A formalization of the Possibility Theorem of Kenneth J. Arrow, *A Difficulty in the Concept
of Social Welfare*, Journal of Political Economy 58(4) (1950), 328–346.

A society ranks a set of alternatives. Each individual has an ordering of the alternatives,
and a social welfare function turns every admissible list of individual orderings into one
social ordering.

The file has seven parts.

1. The model: orderings with their Lemma, social welfare functions, and Conditions 1–5.
2. Small concrete instances, stated before the main results.
3. The pairwise form of Condition 3, and tools to build orderings.
4. Consequences 1–3.
5. The Possibility Theorem, for any finite number of individuals.
6. Counterexamples to the theorem as printed, where only some of the alternatives can be
   ordered freely.
7. The theorem applied to concrete social welfare functions.

Conditions 2, 4 and 5 are stated relative to a set `S` of alternatives. The conditions of the
paper are the case where `S` contains every alternative.
The file `NOTES.md` lists every place where the formal statement differs from the paper.
-/

namespace Arr50

@[expose] public section

open GameTheoryLib Set

/-! ## 1. The model -/

/-- A weak ordering of the alternatives: a relation that satisfies Axioms I and II.
`R x y` says that `x` is preferred or indifferent to `y`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part II, Axioms I–II. -/
@[ext]
structure WeakOrdering (X : Type*) where
  /-- `R x y`: the alternative `x` is preferred or indifferent to `y`. -/
  R : X → X → Prop
  /-- Axiom I: any two alternatives are comparable. -/
  total : ∀ x y, R x y ∨ R y x
  /-- Axiom II: the relation is transitive. -/
  trans : ∀ x y z, R x y → R y z → R x z

namespace WeakOrdering

variable {X : Type*}

/-- Strict preference: `x` is preferred to `y` when `y R x` fails.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 1. -/
def P (r : WeakOrdering X) (x y : X) : Prop := ¬ r.R y x

/-- Indifference: both `x R y` and `y R x`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 2. -/
def I (r : WeakOrdering X) (x y : X) : Prop := r.R x y ∧ r.R y x

variable (r : WeakOrdering X) {x y z : X}

/-- Every alternative is at least as good as itself.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (a). -/
theorem refl (x : X) : r.R x x := (r.total x x).elim id id

variable {r}

/-- Strict preference implies weak preference.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (b). -/
theorem P.le (h : r.P x y) : r.R x y := (r.total x y).resolve_right h

/-- If `x P y` and `y R z`, then `x P z`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (f). -/
theorem P.trans_le (hxy : r.P x y) (hyz : r.R y z) : r.P x z :=
  fun hzx => hxy (r.trans y z x hyz hzx)

/-- Strict preference is transitive.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (c). -/
theorem P.trans (hxy : r.P x y) (hyz : r.P y z) : r.P x z := hxy.trans_le hyz.le

/-- If `x R y` and `y P z`, then `x P z`. -/
theorem P.le_trans (hxy : r.R x y) (hyz : r.P y z) : r.P x z :=
  fun hzx => hyz (r.trans z x y hzx hxy)

/-- Indifference is transitive.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (d). -/
theorem I.trans (hxy : r.I x y) (hyz : r.I y z) : r.I x z :=
  ⟨r.trans x y z hxy.1 hyz.1, r.trans z y x hyz.2 hxy.2⟩

variable (r) in
/-- Either `x R y` or `y P x`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Lemma (e). -/
theorem le_or_P (x y : X) : r.R x y ∨ r.P y x := em _

/-- Strictly ranked alternatives are distinct. -/
theorem P.ne (h : r.P x y) : x ≠ y := fun e => h (e ▸ r.refl _)

/-- Strict preference is never mutual. -/
theorem P.asymm (h : r.P x y) : ¬ r.P y x := fun h' => h' h.le

/-- The choice made from a set `A`: the alternatives of `A` that are at least as good as every
alternative of `A`. It can contain several alternatives, or none when `A` is infinite.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part II, footnote 9. -/
def choice (r : WeakOrdering X) (A : Set X) : Set X := {x ∈ A | ∀ y ∈ A, r.R x y}

/-- The ordering given by a utility: a larger value is better. -/
def ofUtility {α : Type*} [LinearOrder α] (u : X → α) : WeakOrdering X where
  R x y := u y ≤ u x
  total x y := le_total (u y) (u x)
  trans _ _ _ hxy hyz := hyz.trans hxy

/-- The opposite ordering. -/
def reverse (r : WeakOrdering X) : WeakOrdering X where
  R x y := r.R y x
  total x y := r.total y x
  trans x y z hxy hyz := r.trans z y x hyz hxy

/-- The alternative `x` rises or does not fall from `r` to `r'`, and nothing else changes, as
far as the alternatives of `S` are concerned. The order of the alternatives other than `x` is
the same, and `x` keeps every weak or strict advantage it had.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Condition 2. -/
structure RisesOn (S : Set X) (x : X) (r r' : WeakOrdering X) : Prop where
  /-- The order of the other alternatives does not change. -/
  others : ∀ y ∈ S, ∀ z ∈ S, y ≠ x → z ≠ x → (r.R y z ↔ r'.R y z)
  /-- If `x` was at least as good as `y`, it still is. -/
  weak : ∀ y ∈ S, r.R x y → r'.R x y
  /-- If `x` was better than `y`, it still is. -/
  strict : ∀ y ∈ S, r.P x y → r'.P x y

end WeakOrdering

open WeakOrdering

variable {N X : Type*}

/-- One ordering of the alternatives for each individual. -/
abbrev Profile (N X : Type*) := N → WeakOrdering X

/-- A social welfare function: a rule that gives a social ordering for each admissible list of
individual orderings. The set `D` contains the admissible lists. Condition 1 of the paper, that
the function is defined for every admissible list, is part of the type.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 3 and
Condition 1. -/
abbrev SocialWelfareFunction (D : Set (Profile N X)) := D → WeakOrdering X

/-- The individuals are free to order the alternatives of `S` in any way: for every list of
orderings, some admissible list agrees with it on `S`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Possibility Theorem. -/
def FreeOn (D : Set (Profile N X)) (S : Set X) : Prop :=
  ∀ q : Profile N X, ∃ p ∈ D, ∀ i, ∀ x ∈ S, ∀ y ∈ S, (p i).R x y ↔ (q i).R x y

section Conditions

variable {D : Set (Profile N X)} (F : SocialWelfareFunction D)

/-- Positive association on `S`: if `x` rises or does not fall for every individual, looking only
at the alternatives of `S`, and `x` was socially preferred to `y`, then it still is.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Condition 2. -/
def PositiveAssociationOn (S : Set X) : Prop :=
  ∀ p p' : D, ∀ x ∈ S, (∀ i, RisesOn S x (p.1 i) (p'.1 i)) →
    ∀ y ∈ S, (F p).P x y → (F p').P x y

/-- Condition 2 of the paper: positive association, looking at all alternatives.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Condition 2. -/
def PositiveAssociation : Prop := PositiveAssociationOn F univ

/-- Condition 3 of the paper, independence of irrelevant alternatives: if two lists of individual
orderings agree on a set `A`, then society makes the same choice from `A`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Condition 3. -/
def Independence : Prop :=
  ∀ (A : Set X) (p p' : D),
    (∀ i, ∀ x ∈ A, ∀ y ∈ A, (p.1 i).R x y ↔ (p'.1 i).R x y) →
      (F p).choice A = (F p').choice A

/-- The function is imposed on `S`: for some pair of distinct alternatives of `S`, society always
ranks `x` at least as high as `y`, whatever the individuals think.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 4. -/
def ImposedOn (S : Set X) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ∀ p : D, (F p).R x y

/-- The function is imposed. Condition 4 of the paper is the negation.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 4. -/
def Imposed : Prop := ImposedOn F univ

/-- Individual `i` is a dictator on `S`: society follows each strict preference of `i` between
alternatives of `S`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 5. -/
def DictatorOn (S : Set X) (i : N) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ p : D, (p.1 i).P x y → (F p).P x y

/-- The function is dictatorial. Condition 5 of the paper is the negation.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 5. -/
def Dictatorial : Prop := ∃ i, DictatorOn F univ i

end Conditions

/-- The Possibility Theorem as printed. At least three alternatives can be ordered freely, but
there may be other alternatives, and the admissible lists may be restricted on those.
Part 6 proves that this statement is false.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Possibility Theorem. -/
def PrintedTheorem : Prop :=
  ∀ (N X : Type) [Finite N] (D : Set (Profile N X)) (F : SocialWelfareFunction D) (S : Set X),
    3 ≤ S.encard → FreeOn D S → PositiveAssociation F → Independence F →
      Imposed F ∨ Dictatorial F

/-! ### Link with the strategic games of the library -/

/-- In a strategic game, each player orders the action profiles by payoff. A larger payoff is
better, as everywhere in the library. -/
def gameOrderings {U : Type*} [LinearOrder U] (G : StrategicGame N U) : Profile N G.Profile :=
  fun i => ofUtility fun s => G.payoff s i

/-- A profile of actions is a Nash equilibrium exactly when each player ranks it at least as high
as every profile reached by a unilateral deviation. -/
theorem isNashEquilibrium_iff_gameOrderings {U : Type*} [LinearOrder U] [DecidableEq N]
    (G : StrategicGame N U) (s : G.Profile) :
    G.IsNashEquilibrium s ↔
      ∀ i a, (gameOrderings G i).R s (StrategicGame.deviate s i a) :=
  Iff.rfl

/-! ## 2. Concrete instances -/

/-- The serial rule for two individuals: society follows individual 1, and individual 2 decides
when individual 1 is indifferent. -/
def serial : SocialWelfareFunction (univ : Set (Profile (Fin 2) (Fin 3))) := fun p =>
  { R := fun x y => (p.1 0).P x y ∨ ((p.1 0).I x y ∧ (p.1 1).R x y)
    total := by
      intro x y
      have h0 := (p.1 0).total x y
      have h1 := (p.1 1).total x y
      simp only [P, I]
      tauto
    trans := by
      rintro x y z (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
      · exact Or.inl (h.trans k)
      · exact Or.inl (h.trans_le k.1)
      · exact Or.inl (P.le_trans h.1 k)
      · exact Or.inr ⟨h.trans k, (p.1 1).trans x y z h' k'⟩ }

/-- Individual 1 ranks `0` first, individual 2 ranks `2` first: society ranks `0` above `2`. -/
example : (serial ⟨![ofUtility ![(2 : ℕ), 1, 0], ofUtility ![(0 : ℕ), 1, 2]], trivial⟩).P 0 2 := by
  simp [serial, P, I, ofUtility]

/-- Individual 1 is indifferent, so society follows individual 2. -/
example : (serial ⟨![ofUtility ![(0 : ℕ), 0, 0], ofUtility ![(0 : ℕ), 1, 2]], trivial⟩).P 2 0 := by
  simp [serial, P, I, ofUtility]

/-- A distribution of two commodities between two individuals: `a i` is the bundle of `i`. -/
abbrev Distribution := Fin 2 → ℕ × ℕ

/-- The individualistic assumptions: individual `i` is indifferent between two distributions that
give the same bundle to `i`, and prefers a larger bundle.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part IV, Section 1. -/
structure Individualistic (i : Fin 2) (r : WeakOrdering Distribution) : Prop where
  /-- Only the own bundle matters. -/
  own : ∀ a b, a i = b i → r.I a b
  /-- More of one commodity and no less of the other is better. -/
  more : ∀ a b, b i < a i → r.P a b

/-- The admissible lists of orderings in the two-commodity example. -/
def individualisticLists : Set (Profile (Fin 2) Distribution) :=
  {p | ∀ i, Individualistic i (p i)}

/-- The three distributions tabulated in the paper.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part IV, Section 1. -/
def table : Fin 3 → Distribution :=
  ![![(5, 1), (5, 9)], ![(4, 2), (6, 8)], ![(3, 3), (7, 7)]]

/-- No distribution of the table gives an individual at least as much of both commodities as
another one. -/
example : ∀ i j k, j ≠ k → ¬ table j i ≤ table k i := by decide

/-! ## 3. Tools, and the pairwise form of Condition 3 -/

namespace WeakOrdering

variable {X : Type*} {x y z : X}

/-- Move `x` to the top and keep the order of the other alternatives. -/
def raise (r : WeakOrdering X) (x : X) : WeakOrdering X where
  R a b := a = x ∨ (b ≠ x ∧ r.R a b)
  total a b := by
    have := r.total a b
    tauto
  trans a b c := by
    have := r.trans a b c
    tauto

/-- Move `x` to the bottom and keep the order of the other alternatives. -/
def lower (r : WeakOrdering X) (x : X) : WeakOrdering X where
  R a b := b = x ∨ (a ≠ x ∧ r.R a b)
  total a b := by
    have := r.total a b
    tauto
  trans a b c := by
    have := r.trans a b c
    tauto

open Classical in
/-- The ordering with `x` first, `y` second, `z` third, and everything else at the bottom. -/
noncomputable def ranked (x y z : X) : WeakOrdering X :=
  ofUtility fun a => if a = x then (3 : ℕ) else if a = y then 2 else if a = z then 1 else 0

/-- The strict preferences of the ordering with `x` first, `y` second and `z` third. -/
theorem ranked_P (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (ranked x y z).P x y ∧ (ranked x y z).P y z ∧ (ranked x y z).P x z := by
  simp [ranked, P, ofUtility, hxy.symm, hxz.symm, hyz.symm]

end WeakOrdering

/-- Condition 3 is equivalent to its version for pairs: the social ranking of `x` and `y` depends
only on how each individual ranks `x` and `y`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part III, Section 3. -/
theorem independence_iff_pairwise {D : Set (Profile N X)} {F : SocialWelfareFunction D} :
    Independence F ↔ ∀ (x y : X) (p p' : D),
      (∀ i, ((p.1 i).R x y ↔ (p'.1 i).R x y) ∧ ((p.1 i).R y x ↔ (p'.1 i).R y x)) →
        ((F p).R x y ↔ (F p').R x y) := by
  constructor
  · intro h x y p p' hp
    have key : ∀ q : D, x ∈ (F q).choice {x, y} ↔ (F q).R x y := by
      intro q
      simp [choice, (F q).refl x]
    rw [← key p, ← key p', h {x, y} p p']
    intro i a ha b hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · simp [WeakOrdering.refl]
    · exact (hp i).1
    · exact (hp i).2
    · simp [WeakOrdering.refl]
  · intro h A p p' hp
    ext x
    simp only [choice, mem_ofPred_eq]
    refine and_congr_right fun hx => forall₂_congr fun y hy => ?_
    exact h x y p p' fun i => ⟨hp i x hx y hy, hp i y hy x hx⟩

/-- The set `S` can be ordered freely exactly when every list of orderings of `S` itself comes
from an admissible list. -/
theorem freeOn_iff_subtype {D : Set (Profile N X)} {S : Set X} :
    FreeOn D S ↔ ∀ q : Profile N S, ∃ p ∈ D, ∀ i, ∀ x y : S, (p i).R x y ↔ (q i).R x y := by
  constructor
  · intro h q
    obtain ⟨p, hp, hq⟩ := h fun i =>
      { R := fun x y => ∀ hy : y ∈ S, ∃ hx : x ∈ S, (q i).R ⟨x, hx⟩ ⟨y, hy⟩
        total := by
          intro x y
          by_cases hx : x ∈ S
          · by_cases hy : y ∈ S
            · exact ((q i).total ⟨x, hx⟩ ⟨y, hy⟩).imp (fun h _ => ⟨hx, h⟩) fun h _ => ⟨hy, h⟩
            · exact Or.inl fun h => absurd h hy
          · exact Or.inr fun h => absurd h hx
        trans := by
          intro x y z hxy hyz hz
          obtain ⟨hy, h2⟩ := hyz hz
          obtain ⟨hx, h1⟩ := hxy hy
          exact ⟨hx, (q i).trans _ _ _ h1 h2⟩ }
    refine ⟨p, hp, fun i x y => (hq i x x.2 y y.2).trans ?_⟩
    exact ⟨fun h => (h y.2).2, fun h _ => ⟨x.2, h⟩⟩
  · intro h q
    obtain ⟨p, hp, hq⟩ := h fun i =>
      { R := fun x y => (q i).R x y
        total := fun x y => (q i).total x y
        trans := fun x y z => (q i).trans x y z }
    exact ⟨p, hp, fun i x hx y hy => hq i ⟨x, hx⟩ ⟨y, hy⟩⟩

/-! ## 4. Consequences 1–3 -/

section Consequences

variable {D : Set (Profile N X)} {F : SocialWelfareFunction D} {S : Set X} {x y z : X}

/-- If every individual has the same strict preference between `x` and `y` in two lists, a social
preference for `x` over `y` carries over. -/
theorem Independence.transfer (h3 : Independence F) {p p' : D}
    (h : ∀ i, ((p.1 i).P x y ∧ (p'.1 i).P x y) ∨ ((p.1 i).P y x ∧ (p'.1 i).P y x))
    (hp : (F p).P x y) : (F p').P x y := by
  have key := independence_iff_pairwise.1 h3 y x p p' fun i => by
    rcases h i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨iff_of_false h1 h2, iff_of_true h1.le h2.le⟩
    · exact ⟨iff_of_true h1.le h2.le, iff_of_false h1 h2⟩
  exact fun hn => hp (key.2 hn)

/-- An admissible list with prescribed strict preferences on `S`. -/
theorem FreeOn.exists_list (hD : FreeOn D S) (q : Profile N X) :
    ∃ p : D, (∀ i, ∀ x ∈ S, ∀ y ∈ S, (p.1 i).R x y ↔ (q i).R x y) ∧
      ∀ i, ∀ x ∈ S, ∀ y ∈ S, (q i).P x y → (p.1 i).P x y := by
  obtain ⟨p, hp, hq⟩ := hD q
  exact ⟨⟨p, hp⟩, hq, fun i x hx y hy h hn => h ((hq i y hy x hx).1 hn)⟩

/-- **Consequence 1.** If every individual prefers `x` to `y`, then so does society.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Consequence 1. -/
theorem consequence1 (hD : FreeOn D S) (h2 : PositiveAssociationOn F S) (h3 : Independence F)
    (h4 : ¬ ImposedOn F S) (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (p : D)
    (hp : ∀ i, (p.1 i).P x y) : (F p).P x y := by
  -- some list gives a social preference for `x` over `y`
  obtain ⟨p₁, hp₁⟩ : ∃ p₁ : D, (F p₁).P x y := by
    by_contra hn
    push Not at hn
    exact h4 ⟨y, hy, x, hx, hne.symm, fun q => not_not.1 (hn q)⟩
  -- raise `x` to the top for everyone
  obtain ⟨p₂, hp₂, hP₂⟩ := hD.exists_list fun i => (p₁.1 i).raise x
  have h12 : (F p₂).P x y := by
    refine h2 p₁ p₂ x hx (fun i => ⟨?_, ?_, ?_⟩) y hy hp₁
    · intro a ha b hb hax hbx
      rw [hp₂ i a ha b hb]
      simp [raise, hax, hbx]
    · intro b hb _
      rw [hp₂ i x hx b hb]
      exact Or.inl rfl
    · intro b hb hxb
      refine hP₂ i x hx b hb ?_
      simp only [P, raise]
      rintro (e | ⟨h, -⟩)
      · exact hxb.ne e.symm
      · exact h rfl
  -- only the ranking of `x` and `y` matters
  refine h3.transfer (fun i => Or.inl ⟨hP₂ i x hx y hy ?_, hp i⟩) h12
  simp [P, raise, hne.symm]

/-- The coalition `V` prevails for `x` against `y` when everyone else is opposed. -/
def Prevails (F : SocialWelfareFunction D) (V : Set N) (x y : X) : Prop :=
  ∀ p : D, (∀ i ∈ V, (p.1 i).P x y) → (∀ i ∉ V, (p.1 i).P y x) → (F p).P x y

/-- **Consequence 2.** If a coalition prevails for `x` against `y` when everyone else is opposed,
then it prevails whatever the others think. In the paper the coalition is one of two individuals.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Consequence 2. -/
theorem consequence2 (hD : FreeOn D S) (h2 : PositiveAssociationOn F S) (hx : x ∈ S) (hy : y ∈ S)
    (hne : x ≠ y) {V : Set N} (hV : Prevails F V x y) (p : D) (hp : ∀ i ∈ V, (p.1 i).P x y) :
    (F p).P x y := by
  classical
  -- lower `x` to the bottom for everyone outside `V`
  obtain ⟨p₁, hp₁, hP₁⟩ :=
    hD.exists_list fun i => if i ∈ V then p.1 i else (p.1 i).lower x
  have h1 : (F p₁).P x y := by
    refine hV p₁ (fun i hi => hP₁ i x hx y hy ?_) fun i hi => hP₁ i y hy x hx ?_
    · simpa [hi] using hp i hi
    · simp [hi, P, lower, hne.symm]
  refine h2 p₁ p x hx (fun i => ?_) y hy h1
  by_cases hi : i ∈ V
  · have e : ∀ a ∈ S, ∀ b ∈ S, (p₁.1 i).R a b ↔ (p.1 i).R a b := by
      intro a ha b hb
      simpa [hi] using hp₁ i a ha b hb
    exact ⟨fun a ha b hb _ _ => e a ha b hb, fun b hb => (e x hx b hb).1,
      fun b hb h hn => h ((e b hb x hx).2 hn)⟩
  · have e : ∀ a ∈ S, ∀ b ∈ S, (p₁.1 i).R a b ↔ b = x ∨ (a ≠ x ∧ (p.1 i).R a b) := by
      intro a ha b hb
      simpa [hi, lower] using hp₁ i a ha b hb
    refine ⟨fun a ha b hb hax hbx => ?_, fun b hb h => ?_, fun b hb h => ?_⟩
    · simp [e a ha b hb, hax, hbx]
    · rcases (e x hx b hb).1 h with rfl | ⟨h, -⟩
      · exact (p.1 i).refl _
      · exact absurd rfl h
    · exact absurd ((e b hb x hx).2 (Or.inl rfl)) h

/-- A set with at least three alternatives has one that differs from two given ones. -/
theorem exists_third (hS : 3 ≤ S.encard) (x y : X) : ∃ z ∈ S, z ≠ x ∧ z ≠ y := by
  by_contra! h
  have hsub : S ⊆ {x, y} := fun z hz => by
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr (h z hz hzx)
  have h1 := encard_insert_le ({y} : Set X) x
  rw [encard_singleton] at h1
  have := (hS.trans (encard_le_encard hsub)).trans h1
  norm_num at this

/-- Steps (1)–(6) in the proof of Consequence 3. If a coalition prevails for one pair of distinct
alternatives of `S`, then it prevails for every such pair.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), proof of
Consequence 3. -/
theorem Prevails.all_pairs (hS : 3 ≤ S.encard) (hD : FreeOn D S)
    (h2 : PositiveAssociationOn F S) (h3 : Independence F) (h4 : ¬ ImposedOn F S)
    {V : Set N} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hV : Prevails F V x y)
    {a b : X} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) : Prevails F V a b := by
  classical
  -- replace the worse alternative
  have right : ∀ {x y z : X}, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
      Prevails F V x y → Prevails F V x z := by
    intro x y z hx hy hz hxy hxz hyz hV p hp hp'
    obtain ⟨q, -, hq⟩ :=
      hD.exists_list fun i => if i ∈ V then ranked x y z else ranked y z x
    obtain ⟨a1, a2, a3⟩ := ranked_P hxy hxz hyz
    obtain ⟨b1, b2, b3⟩ := ranked_P hyz hxy.symm hxz.symm
    have s1 : (F q).P x y := hV q (fun i hi => hq i x hx y hy (by simpa [hi] using a1))
      fun i hi => hq i y hy x hx (by simpa [hi] using b3)
    have s2 : (F q).P y z := consequence1 hD h2 h3 h4 hy hz hyz q fun i =>
      hq i y hy z hz (by by_cases hi : i ∈ V <;> simp [hi, a2, b1])
    refine h3.transfer (fun i => ?_) (s1.trans s2)
    by_cases hi : i ∈ V
    · exact Or.inl ⟨hq i x hx z hz (by simpa [hi] using a3), hp i hi⟩
    · exact Or.inr ⟨hq i z hz x hx (by simpa [hi] using b2), hp' i hi⟩
  -- replace the better alternative
  have left : ∀ {x y z : X}, x ∈ S → y ∈ S → z ∈ S → x ≠ y → x ≠ z → y ≠ z →
      Prevails F V x y → Prevails F V z y := by
    intro x y z hx hy hz hxy hxz hyz hV p hp hp'
    obtain ⟨q, -, hq⟩ :=
      hD.exists_list fun i => if i ∈ V then ranked z x y else ranked y z x
    obtain ⟨a1, a2, a3⟩ := ranked_P hxz.symm hyz.symm hxy
    obtain ⟨b1, b2, b3⟩ := ranked_P hyz hxy.symm hxz.symm
    have s1 : (F q).P x y := hV q (fun i hi => hq i x hx y hy (by simpa [hi] using a2))
      fun i hi => hq i y hy x hx (by simpa [hi] using b3)
    have s2 : (F q).P z x := consequence1 hD h2 h3 h4 hz hx hxz.symm q fun i =>
      hq i z hz x hx (by by_cases hi : i ∈ V <;> simp [hi, a1, b2])
    refine h3.transfer (fun i => ?_) (s2.trans s1)
    by_cases hi : i ∈ V
    · exact Or.inl ⟨hq i z hz y hy (by simpa [hi] using a3), hp i hi⟩
    · exact Or.inr ⟨hq i y hy z hz (by simpa [hi] using b1), hp' i hi⟩
  -- every pair can be reached
  have fromLeft : ∀ {c : X}, c ∈ S → x ≠ c → Prevails F V x c := by
    intro c hc hxc
    by_cases hcy : y = c
    · exact hcy ▸ hV
    · exact right hx hy hc hne hxc hcy hV
  by_cases hax : a = x
  · subst hax
    exact fromLeft hb hab
  by_cases hbx : b = x
  · subst hbx
    obtain ⟨z, hz, hzb, hza⟩ := exists_third hS b a
    exact right ha hz hb hza.symm hab hzb
      (left hx hz ha hzb.symm hab.symm hza (fromLeft hz hzb.symm))
  · exact left hx hb ha (Ne.symm hbx) (Ne.symm hax) hab.symm (fromLeft hb (Ne.symm hbx))

/-- An individual who prevails alone for one pair of distinct alternatives of `S` is a dictator
on `S`. -/
theorem Prevails.dictatorOn (hS : 3 ≤ S.encard) (hD : FreeOn D S)
    (h2 : PositiveAssociationOn F S) (h3 : Independence F) (h4 : ¬ ImposedOn F S)
    {i : N} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) (hi : Prevails F {i} x y) :
    DictatorOn F S i := by
  intro a ha b hb p hp
  exact consequence2 hD h2 ha hb hp.ne (hi.all_pairs hS hD h2 h3 h4 hx hy hne ha hb hp.ne) p
    fun j hj => hj ▸ hp

end Consequences

/-- **Consequence 3**, for two individuals. If they have opposite strict preferences on some pair
and society is not indifferent, then one of them is a dictator. So without a dictator, opposite
strict preferences always give social indifference.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Consequence 3. -/
theorem consequence3 {D : Set (Profile (Fin 2) X)} {F : SocialWelfareFunction D} {S : Set X}
    {x y : X} (hS : 3 ≤ S.encard) (hD : FreeOn D S) (h2 : PositiveAssociationOn F S)
    (h3 : Independence F) (h4 : ¬ ImposedOn F S) (hx : x ∈ S) (hy : y ∈ S) (p : D)
    (hp0 : (p.1 0).P x y) (hp1 : (p.1 1).P y x) (hI : ¬ (F p).I x y) :
    ∃ i, DictatorOn F S i := by
  have hcase : (F p).P x y ∨ (F p).P y x := by
    simp only [I, P] at hI ⊢
    tauto
  rcases hcase with h | h
  · refine ⟨0, Prevails.dictatorOn hS hD h2 h3 h4 hx hy hp0.ne fun q hq hq' => ?_⟩
    refine h3.transfer (fun i => ?_) h
    fin_cases i
    · exact Or.inl ⟨hp0, hq 0 rfl⟩
    · exact Or.inr ⟨hp1, hq' 1 (by simp)⟩
  · refine ⟨1, Prevails.dictatorOn hS hD h2 h3 h4 hy hx hp1.ne fun q hq hq' => ?_⟩
    refine h3.transfer (fun i => ?_) h
    fin_cases i
    · exact Or.inr ⟨hp0, hq' 0 (by simp)⟩
    · exact Or.inl ⟨hp1, hq 1 rfl⟩

/-! ## 5. The Possibility Theorem -/

/-- **Possibility Theorem on a free set.** Let `S` contain at least three alternatives that the
individuals can order freely, whatever happens with the other alternatives. If positive
association holds on `S` and irrelevant alternatives do not matter, then the function is imposed
on `S` or some individual is a dictator on `S`.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Possibility Theorem. -/
theorem possibility_theorem_on [Finite N] {D : Set (Profile N X)} (F : SocialWelfareFunction D)
    {S : Set X} (hS : 3 ≤ S.encard) (hD : FreeOn D S) (h2 : PositiveAssociationOn F S)
    (h3 : Independence F) : ImposedOn F S ∨ ∃ i, DictatorOn F S i := by
  classical
  refine or_iff_not_imp_left.2 fun h4 => ?_
  -- by induction on its size, a coalition that prevails somewhere contains a dictator
  have main : ∀ (n : ℕ) (V : Set N), V.ncard = n → ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
      Prevails F V x y → ∃ i, DictatorOn F S i := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro V hVn x hx y hy hxy hV
    obtain ⟨z, hz, hzx, hzy⟩ := exists_third hS x y
    obtain ⟨i, hi⟩ : V.Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty] at hne
      subst hne
      obtain ⟨q, -, hq⟩ := hD.exists_list fun _ : N => ranked y x z
      have hyx : ∀ j, (q.1 j).P y x := fun j =>
        hq j y hy x hx (ranked_P hxy.symm hzy.symm hzx.symm).1
      exact (consequence1 hD h2 h3 h4 hy hx hxy.symm q hyx).asymm
        (hV q (fun j hj => absurd hj (notMem_empty j)) fun j _ => hyx j)
    -- individual `i`: x y z; the rest of `V`: z x y; the others: y z x
    obtain ⟨q, -, hq⟩ := hD.exists_list fun j =>
      if j = i then ranked x y z else if j ∈ V then ranked z x y else ranked y z x
    obtain ⟨a1, a2, a3⟩ := ranked_P hxy hzx.symm hzy.symm
    obtain ⟨b1, b2, b3⟩ := ranked_P hzx hzy hxy
    obtain ⟨c1, c2, c3⟩ := ranked_P hzy.symm hxy.symm hzx
    have hxyF : (F q).P x y := by
      refine hV q (fun j hj => hq j x hx y hy ?_) fun j hj => hq j y hy x hx ?_
      · by_cases hji : j = i <;> simp [hji, hj, a1, b2]
      · have hji : j ≠ i := fun e => hj (e ▸ hi)
        simp [hji, hj, c3]
    by_cases hxz : (F q).P x z
    · -- individual `i` prevails alone for `x` against `z`
      refine ⟨i, Prevails.dictatorOn hS hD h2 h3 h4 hx hz hzx.symm fun p hp hp' => ?_⟩
      refine h3.transfer (fun j => ?_) hxz
      by_cases hji : j = i
      · exact Or.inl ⟨hq j x hx z hz (by simpa [hji] using a3), hp j hji⟩
      · refine Or.inr ⟨hq j z hz x hx ?_, hp' j hji⟩
        by_cases hj : j ∈ V <;> simp [hji, hj, b1, c2]
    · -- the rest of `V` prevails for `z` against `y`
      have hzyF : (F q).P z y := P.le_trans (not_not.1 hxz) hxyF
      refine ih (V \ {i}).ncard ?_ (V \ {i}) rfl z hz y hy hzy fun p hp hp' => ?_
      · rw [← hVn]
        exact ncard_sdiff_singleton_lt_of_mem hi (toFinite V)
      · refine h3.transfer (fun j => ?_) hzyF
        by_cases hji : j = i
        · exact Or.inr ⟨hq j y hy z hz (by simpa [hji] using a2), hp' j (by simp [hji])⟩
        by_cases hj : j ∈ V
        · exact Or.inl ⟨hq j z hz y hy (by simpa [hji, hj] using b3), hp j ⟨hj, hji⟩⟩
        · exact Or.inr ⟨hq j y hy z hz (by simpa [hji, hj] using c1), hp' j fun h => hj h.1⟩
  obtain ⟨x, hx, -⟩ := (nonempty_of_encard_ne_zero (s := S) (by
    rintro h
    simp [h] at hS)).imp fun x hx => And.intro hx trivial
  obtain ⟨y, hy, hyx, -⟩ := exists_third hS x x
  exact main _ univ rfl x hx y hy hyx.symm fun p hp _ =>
    consequence1 hD h2 h3 h4 hx hy hyx.symm p fun i => hp i (mem_univ i)

/-- When every list of orderings is admissible, every set of alternatives can be ordered freely. -/
theorem freeOn_univ (S : Set X) : FreeOn (univ : Set (Profile N X)) S :=
  fun q => ⟨q, trivial, fun _ _ _ _ _ => Iff.rfl⟩

/-- **Possibility Theorem.** Let there be at least three alternatives and finitely many
individuals, and let every list of individual orderings be admissible. Then a social welfare
function that satisfies Conditions 2 and 3 is imposed or dictatorial.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Possibility Theorem. -/
theorem possibility_theorem [Finite N] (F : SocialWelfareFunction (univ : Set (Profile N X)))
    (hX : 3 ≤ ENat.card X) (h2 : PositiveAssociation F) (h3 : Independence F) :
    Imposed F ∨ Dictatorial F :=
  possibility_theorem_on F (by rwa [encard_univ]) (freeOn_univ univ) h2 h3

/-- Conditions 1–5 contradict each other. The paper proves the case of two individuals and three
alternatives.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part IV, Section 2. -/
theorem no_social_welfare_function [Finite N] (hX : 3 ≤ ENat.card X) :
    ¬ ∃ F : SocialWelfareFunction (univ : Set (Profile N X)),
      PositiveAssociation F ∧ Independence F ∧ ¬ Imposed F ∧ ¬ Dictatorial F := by
  rintro ⟨F, h2, h3, h4, h5⟩
  exact (possibility_theorem F hX h2 h3).elim h4 h5

/-! ## 6. The printed theorem fails when only some alternatives are free -/

section Counterexamples

variable {Y : Type*}

/-- Two copies of the ordering `r`, one entirely above the other. The copy `b` is on top. -/
def twin (r : WeakOrdering Y) (b : Bool) : WeakOrdering (Y × Bool) where
  R u v := (u.2 = v.2 ∧ r.R u.1 v.1) ∨ (u.2 = b ∧ v.2 ≠ b)
  total := by
    rintro ⟨u, c⟩ ⟨v, d⟩
    have := r.total u v
    cases b <;> cases c <;> cases d <;> simp_all
  trans := by
    rintro ⟨u, c⟩ ⟨v, d⟩ ⟨w, e⟩
    have := r.trans u v w
    cases b <;> cases c <;> cases d <;> cases e <;> simp_all

/-- The admissible lists of the mirror rule: each individual orders three alternatives freely,
repeats that ordering on a second copy, and puts one copy entirely above the other. -/
def mirrorLists : Set (Profile (Fin 2) (Fin 3 × Bool)) :=
  {p | ∀ i, ∃ r b, p i = twin r b}

/-- The mirror rule: society takes the opposite of the ordering of individual 1. -/
def mirror : SocialWelfareFunction mirrorLists := fun p => (p.1 0).reverse

/-- The first copy of the three alternatives. -/
def firstCopy : Set (Fin 3 × Bool) := range fun s => (s, false)

/-- The first copy contains three alternatives. -/
theorem encard_firstCopy : firstCopy.encard = 3 := by
  rw [firstCopy, ← image_univ, Function.Injective.encard_image (fun a b h => by simpa using h)]
  simp

/-- The first copy can be ordered freely. -/
theorem mirrorLists_freeOn : FreeOn mirrorLists firstCopy := by
  intro q
  refine ⟨fun i => twin
    { R := fun s t => (q i).R (s, false) (t, false)
      total := fun s t => (q i).total _ _
      trans := fun s t u => (q i).trans _ _ _ } false, fun i => ⟨_, _, rfl⟩, ?_⟩
  rintro i _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  simp [twin]

/-- Among the admissible orderings of the mirror rule, no alternative can rise alone. -/
theorem twin_eq_of_risesOn {r r' : WeakOrdering (Fin 3)} {b b' : Bool} {x : Fin 3 × Bool}
    (h : RisesOn univ x (twin r b) (twin r' b')) : twin r b = twin r' b' := by
  obtain ⟨s, c⟩ := x
  have hr : r = r' := by
    ext u v
    have := h.others (u, !c) trivial (v, !c) trivial (by simp) (by simp)
    cases b <;> cases b' <;> cases c <;> simpa [twin] using this
  obtain ⟨t, ht⟩ : ∃ t : Fin 3, t ≠ s := exists_ne s
  have hb : b = b' := by
    have := h.others (t, c) trivial (t, !c) trivial (by simp [ht]) (by simp)
    revert this
    cases b <;> cases b' <;> cases c <;> simp [twin]
  rw [hr, hb]

/-- The mirror rule satisfies Condition 2, because no alternative can rise alone. -/
theorem mirror_positiveAssociation : PositiveAssociation mirror := by
  intro p p' x _ h y _ hxy
  obtain ⟨r, b, e⟩ := p.2 0
  obtain ⟨r', b', e'⟩ := p'.2 0
  have h0 := h 0
  rw [e, e'] at h0
  have : p.1 0 = p'.1 0 := by rw [e, e', twin_eq_of_risesOn h0]
  simpa only [mirror, this] using hxy

/-- The mirror rule satisfies Condition 3. -/
theorem mirror_independence : Independence mirror :=
  independence_iff_pairwise.2 fun _ _ _ _ h => (h 0).2

/-- The mirror rule satisfies Condition 4, for every pair of the six alternatives. -/
theorem mirror_not_imposed : ¬ Imposed mirror := by
  rintro ⟨⟨s, c⟩, -, ⟨t, d⟩, -, hne, h⟩
  by_cases hcd : c = d
  · subst hcd
    have hst : s ≠ t := fun e => hne (by rw [e])
    have := h ⟨fun _ => twin (ofUtility fun u => if u = s then (1 : ℕ) else 0) true,
      fun _ => ⟨_, _, rfl⟩⟩
    simp [mirror, reverse, twin, ofUtility, hst.symm] at this
  · have := h ⟨fun _ => twin (ofUtility fun _ => (0 : ℕ)) c, fun _ => ⟨_, _, rfl⟩⟩
    simp [mirror, reverse, twin, Ne.symm hcd] at this

/-- In the mirror rule, both individuals can prefer `x` to `y` while society prefers `y` to `x`.
The two alternatives belong to the first copy. -/
theorem mirror_against_all :
    ∃ x ∈ firstCopy, ∃ y ∈ firstCopy, ∃ p : mirrorLists,
      (∀ i, (p.1 i).P x y) ∧ (mirror p).P y x := by
  refine ⟨(0, false), ⟨0, rfl⟩, (1, false), ⟨1, rfl⟩,
    ⟨fun _ => twin (ofUtility ![(2 : ℕ), 1, 0]) true, fun _ => ⟨_, _, rfl⟩⟩, ?_, ?_⟩ <;>
  simp [mirror, reverse, twin, P, ofUtility]

/-- In the mirror rule nobody is a dictator, not even on the free alternatives. -/
theorem mirror_no_dictator : ¬ ∃ i, DictatorOn mirror firstCopy i := by
  rintro ⟨i, hi⟩
  obtain ⟨x, hx, y, hy, p, hp, hyx⟩ := mirror_against_all
  exact hyx.asymm (hi x hx y hy p (hp i))

/-- **The Possibility Theorem is false as printed.** The mirror rule has three alternatives that
can be ordered freely and satisfies Conditions 1–4. It is neither imposed nor dictatorial. -/
theorem printed_theorem_fails : ¬ PrintedTheorem := by
  intro h
  rcases h (Fin 2) (Fin 3 × Bool) mirrorLists mirror firstCopy encard_firstCopy.ge
    mirrorLists_freeOn mirror_positiveAssociation mirror_independence with h | ⟨i, hi⟩
  · exact mirror_not_imposed h
  · exact mirror_no_dictator ⟨i, fun x _ y _ => hi x trivial y trivial⟩

/-- The ordering `r` with one extra alternative `none`, placed at the top or at the bottom. -/
def withExtra (r : WeakOrdering Y) (top : Prop) : WeakOrdering (Option Y) where
  R
    | some u, some v => r.R u v
    | none, some _ => top
    | some _, none => ¬ top
    | none, none => True
  total := by
    rintro (_ | u) (_ | v)
    · exact Or.inl trivial
    · exact em top
    · exact (em top).symm
    · exact r.total u v
  trans := by
    rintro (_ | u) (_ | v) (_ | w) h k
    · trivial
    · exact k
    · trivial
    · exact h
    · exact h
    · exact absurd k h
    · exact k
    · exact r.trans u v w h k

/-- The admissible lists of the split rule: each individual orders three alternatives freely and
puts a fourth one above or below all of them. -/
def splitLists : Set (Profile (Fin 2) (Option (Fin 3))) :=
  {p | ∀ i, ∃ r top, p i = withExtra r top}

/-- The split rule: individual 1 ranks the three alternatives, and individual 2 places the
fourth one. -/
def split : SocialWelfareFunction splitLists := fun p =>
  withExtra
    { R := fun u v => (p.1 0).R (some u) (some v)
      total := fun _ _ => (p.1 0).total _ _
      trans := fun _ _ _ => (p.1 0).trans _ _ _ }
    ((p.1 1).R none (some 0))

/-- The three alternatives that can be ordered freely in the split rule. -/
def regular : Set (Option (Fin 3)) := range some

/-- The split rule has three free alternatives. -/
theorem encard_regular : regular.encard = 3 := by
  rw [regular, ← image_univ, Function.Injective.encard_image (Option.some_injective _)]
  simp

/-- The three alternatives can be ordered freely in the split rule. -/
theorem splitLists_freeOn : FreeOn splitLists regular := by
  intro q
  refine ⟨fun i => withExtra
    { R := fun u v => (q i).R (some u) (some v)
      total := fun _ _ => (q i).total _ _
      trans := fun _ _ _ => (q i).trans _ _ _ } True, fun i => ⟨_, _, rfl⟩, ?_⟩
  rintro i _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  rfl

/-- The social ranking of two alternatives in the split rule is the ranking of one individual. -/
theorem split_R (p : splitLists) (x y : Option (Fin 3)) :
    (split p).R x y ↔ (p.1 (if x.isSome ∧ y.isSome then 0 else 1)).R x y := by
  obtain ⟨r, top, e⟩ := p.2 1
  rcases x with _ | u <;> rcases y with _ | v <;> simp [split, withExtra, e]

/-- The split rule satisfies positive association on every set of alternatives. -/
theorem split_positiveAssociationOn (S : Set (Option (Fin 3))) :
    PositiveAssociationOn split S := by
  intro p p' x _ h y hy hxy
  simp only [P, split_R] at hxy ⊢
  exact (h _).strict y hy hxy

/-- The split rule satisfies Condition 3. -/
theorem split_independence : Independence split :=
  independence_iff_pairwise.2 fun x y p p' h => by
    rw [split_R, split_R]
    exact (h _).1

/-- The split rule satisfies Condition 4, for every pair of the four alternatives. -/
theorem split_not_imposed : ¬ Imposed split := by
  rintro ⟨x, -, y, -, hne, h⟩
  rcases x with _ | u <;> rcases y with _ | v
  · exact hne rfl
  · have := h ⟨fun _ => withExtra (ofUtility fun _ => (0 : ℕ)) False, fun _ => ⟨_, _, rfl⟩⟩
    simp [split, withExtra] at this
  · have := h ⟨fun _ => withExtra (ofUtility fun _ => (0 : ℕ)) True, fun _ => ⟨_, _, rfl⟩⟩
    simp [split, withExtra] at this
  · have huv : u ≠ v := fun e => hne (by rw [e])
    have := h ⟨fun _ => withExtra (ofUtility fun w => if w = v then (1 : ℕ) else 0) True,
      fun _ => ⟨_, _, rfl⟩⟩
    simp [split, withExtra, ofUtility, huv] at this

/-- The split rule is not dictatorial, although positive association holds on every set. So the
dictator of the theorem rules only over the alternatives that can be ordered freely. -/
theorem split_not_dictatorial : ¬ Dictatorial split := by
  rintro ⟨i, hi⟩
  -- individual 1 ranks `0` first and the fourth alternative last; individual 2 does the opposite
  let p : splitLists := ⟨![withExtra (ofUtility ![(2 : ℕ), 1, 0]) False,
      withExtra (ofUtility ![(0 : ℕ), 1, 2]) True], fun j => by
    fin_cases j <;> exact ⟨_, _, rfl⟩⟩
  fin_cases i
  · have := hi (some 0) trivial none trivial p (by simp [p, P, withExtra])
    simp [p, P, split, withExtra] at this
  · have := hi (some 2) trivial (some 0) trivial p (by simp [p, P, withExtra, ofUtility])
    simp [p, P, split, withExtra, ofUtility] at this

/-- Individual 1 is a dictator on the three free alternatives of the split rule. -/
theorem split_dictatorOn : DictatorOn split regular 0 := by
  rintro _ ⟨u, rfl⟩ _ ⟨v, rfl⟩ p hp
  simpa [P, split_R] using hp

/-! ### The two-commodity example of the paper -/

/-- The table contains three distinct distributions. -/
theorem encard_range_table : (range table).encard = 3 := by
  have hinj : Function.Injective table := by decide
  rw [← image_univ, hinj.encard_image]
  simp

/-- Under the individualistic assumptions, the three distributions of the table can be ordered
freely.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part IV, Section 1. -/
theorem individualisticLists_freeOn : FreeOn individualisticLists (range table) := by
  classical
  intro q
  -- a utility for the three alternatives: the number of alternatives they beat or equal
  let rank : Fin 2 → Fin 3 → ℕ := fun i j =>
    (Finset.univ.filter fun k => (q i).R (table j) (table k)).card
  have hrank : ∀ i j k, rank i k ≤ rank i j ↔ (q i).R (table j) (table k) := by
    intro i j k
    constructor
    · intro h
      by_contra hn
      refine absurd h (not_le.2 (Finset.card_lt_card ?_))
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun l hl => ?_, fun e => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
        exact (P.trans_le hn hl).le
      · have : k ∈ Finset.univ.filter fun l => (q i).R (table j) (table l) := by
          rw [e]
          simp [(q i).refl]
        exact hn (by simpa using this)
    · intro h
      refine Finset.card_le_card fun l hl => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
      exact (q i).trans _ _ _ h hl
  have hle : ∀ i j, rank i j ≤ 3 := fun i j => (Finset.card_le_univ _).trans (by simp)
  -- a bonus for the three bundles of the table, smaller than the value of one unit
  let bonus : Fin 2 → ℕ × ℕ → ℕ := fun i b =>
    if b = table 0 i then rank i 0 else if b = table 1 i then rank i 1
    else if b = table 2 i then rank i 2 else 0
  have hbonus : ∀ i b, bonus i b ≤ 3 := by
    intro i b
    simp only [bonus]
    split_ifs <;> simp [hle]
  refine ⟨fun i => ofUtility fun a => 4 * ((a i).1 + (a i).2) + bonus i (a i), ?_, ?_⟩
  · intro i
    refine ⟨fun a b hab => by simp [I, ofUtility, hab], fun a b hab => ?_⟩
    have h1 := hbonus i (b i)
    have h2 : (b i).1 + (b i).2 < (a i).1 + (a i).2 := by
      rcases Prod.lt_iff.1 hab with h | h <;> omega
    simp only [P, ofUtility]
    omega
  · rintro i _ ⟨j, rfl⟩ _ ⟨k, rfl⟩
    rw [← hrank]
    have hb : ∀ l, 4 * ((table l i).1 + (table l i).2) + bonus i (table l i) =
        4 * ((table 0 i).1 + (table 0 i).2) + rank i l := by
      intro l
      fin_cases i <;> fin_cases l <;> simp [bonus, table]
    simp only [ofUtility, hb]
    omega

/-- Under the individualistic assumptions, no distribution can rise alone: it stays tied with
every other distribution that gives the same bundle. So Condition 2, read over all
distributions, says nothing. -/
theorem Individualistic.eq_of_risesOn {i : Fin 2} {r r' : WeakOrdering Distribution}
    (hr : Individualistic i r) (hr' : Individualistic i r') {x : Distribution}
    (h : RisesOn univ x r r') : r = r' := by
  classical
  obtain ⟨j, hj⟩ : ∃ j : Fin 2, j ≠ i := exists_ne i
  -- the same bundle for `i`, and one more unit for the other individual
  let y : Distribution := Function.update x j ((x j).1 + 1, (x j).2)
  have hyi : x i = y i := by simp [y, hj.symm]
  have hyx : y ≠ x := fun e => by
    have := congrArg Prod.fst (congrFun e j)
    simp [y] at this
  let σ : Distribution → Distribution := fun a => if a = x then y else a
  have hσ : ∀ a, σ a ≠ x := by
    intro a
    by_cases ha : a = x <;> simp [σ, ha, hyx]
  have hI : ∀ s : WeakOrdering Distribution, Individualistic i s → ∀ a, s.I a (σ a) := by
    intro s hs a
    by_cases ha : a = x
    · simpa [σ, ha] using hs.own x y hyi
    · simpa [σ, ha] using hs.own a a rfl
  have key : ∀ s : WeakOrdering Distribution, Individualistic i s →
      ∀ a b, s.R a b ↔ s.R (σ a) (σ b) := fun s hs a b =>
    ⟨fun hab => s.trans _ _ _ (s.trans _ _ _ (hI s hs a).2 hab) (hI s hs b).1,
      fun hab => s.trans _ _ _ (s.trans _ _ _ (hI s hs a).1 hab) (hI s hs b).2⟩
  ext a b
  rw [key r hr, key r' hr']
  exact h.others _ trivial _ trivial (hσ a) (hσ b)

/-- Society takes the opposite of the ordering of individual 1, in the two-commodity example. -/
def mirrorEconomy : SocialWelfareFunction individualisticLists := fun p => (p.1 0).reverse

/-- Condition 2, read over all distributions, holds for the opposite of individual 1's ordering. -/
theorem mirrorEconomy_positiveAssociation : PositiveAssociation mirrorEconomy := by
  intro p p' x _ h y _ hxy
  have : p.1 0 = p'.1 0 := (p.2 0).eq_of_risesOn (p'.2 0) (h 0)
  simpa only [mirrorEconomy, this] using hxy

/-- Condition 3 holds for the opposite of individual 1's ordering. -/
theorem mirrorEconomy_independence : Independence mirrorEconomy :=
  independence_iff_pairwise.2 fun _ _ _ _ h => (h 0).2

/-- No pair of distributions of the table has a social ranking fixed in advance. -/
theorem mirrorEconomy_not_imposedOn : ¬ ImposedOn mirrorEconomy (range table) := by
  rintro ⟨x, hx, y, hy, hne, h⟩
  classical
  obtain ⟨p, -, hp⟩ := individualisticLists_freeOn.exists_list
    fun _ => ofUtility fun a => if a = x then (1 : ℕ) else 0
  exact hp 0 x hx y hy (by simp [P, ofUtility, hne.symm]) (h p)

/-- In the two-commodity example, Conditions 1–3 and non-imposition on the three distributions of
the table do not give a dictator on these distributions, when Condition 2 is read over all
distributions. -/
theorem mirrorEconomy_no_dictator : ¬ ∃ i, DictatorOn mirrorEconomy (range table) i := by
  rintro ⟨i, hi⟩
  obtain ⟨p, -, hp⟩ := individualisticLists_freeOn.exists_list
    fun _ => ofUtility fun a => if a = table 0 then (1 : ℕ) else 0
  have hne : table 1 ≠ table 0 := by decide
  have h : ∀ j, (p.1 j).P (table 0) (table 1) := fun j =>
    hp j _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ (by simp [P, ofUtility, hne])
  exact hi _ ⟨0, rfl⟩ _ ⟨1, rfl⟩ p (h i) (h 0).le

/-- In the two-commodity example, Condition 3 alone makes every function imposed in the sense of
Definition 4, because the two individuals always agree on some pairs of distributions. This is
why Condition 4 is read on the three distributions of the table.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Definition 4 and
Condition 4. -/
theorem economy_imposed (F : SocialWelfareFunction individualisticLists) (h3 : Independence F) :
    Imposed F := by
  -- nobody receives anything in `x`, and everybody receives one unit in `y`
  let x : Distribution := fun _ => (0, 0)
  let y : Distribution := fun _ => (1, 0)
  have hne : x ≠ y := by decide
  have hP : ∀ (p : individualisticLists) i, (p.1 i).P y x := fun p i =>
    (p.2 i).more y x (Prod.lt_iff.2 (Or.inl ⟨Nat.zero_lt_one, le_rfl⟩))
  by_cases h : ∃ p, (F p).P y x
  · obtain ⟨p, hp⟩ := h
    exact ⟨y, trivial, x, trivial, hne.symm, fun q =>
      (h3.transfer (fun i => Or.inl ⟨hP p i, hP q i⟩) hp).le⟩
  · exact ⟨x, trivial, y, trivial, hne, fun q => not_not.1 fun hq => h ⟨q, hq⟩⟩

/-- If only one list of orderings is admissible, as in the one-commodity world of the paper, then
the function is imposed in the sense of Definition 4.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part V, Section 3. -/
theorem imposed_of_single_list {D : Set (Profile N X)} [Subsingleton D]
    (F : SocialWelfareFunction D) {x y : X} (hne : x ≠ y) : Imposed F := by
  by_cases h : ∀ p, (F p).R x y
  · exact ⟨x, trivial, y, trivial, hne, h⟩
  · push Not at h
    obtain ⟨p, hp⟩ := h
    refine ⟨y, trivial, x, trivial, hne.symm, fun q => ?_⟩
    rw [Subsingleton.elim q p]
    exact ((F p).total x y).resolve_left hp

end Counterexamples

/-! ## 7. The theorem applied to concrete social welfare functions -/

/-- The serial rule satisfies Condition 2. -/
theorem serial_positiveAssociation : PositiveAssociation serial := by
  intro p p' x _ h y _ hxy
  have w0 := (h 0).weak y trivial
  have s0 := (h 0).strict y trivial
  have s1 := (h 1).strict y trivial
  rintro (hn | ⟨hn, hn1⟩)
  · exact hxy (Or.inl fun h0 => hn (w0 h0))
  · have h0 : (p.1 0).R y x := not_not.1 fun e => s0 e hn.1
    have h1 : (p.1 1).R y x := not_not.1 fun e => s1 e hn1
    by_cases hR : (p.1 0).R x y
    · exact hxy (Or.inr ⟨⟨h0, hR⟩, h1⟩)
    · exact hxy (Or.inl hR)

/-- The serial rule satisfies Condition 3. -/
theorem serial_independence : Independence serial :=
  independence_iff_pairwise.2 fun x y p p' h => by
    have h0 := h 0
    have h1 := h 1
    simp only [serial, P, I]
    tauto

/-- The serial rule satisfies Condition 4. -/
theorem serial_not_imposed : ¬ Imposed serial := by
  rintro ⟨x, -, y, -, hne, h⟩
  have := h ⟨fun _ => ofUtility fun a => if a = y then (1 : ℕ) else 0, trivial⟩
  simp [serial, P, I, ofUtility, hne] at this

/-- Individual 2 matters in the serial rule: the social ordering is not always the ordering of
individual 1. -/
theorem serial_ne_first : ∃ p, serial p ≠ p.1 0 := by
  refine ⟨⟨![ofUtility ![(0 : ℕ), 0, 0], ofUtility ![(0 : ℕ), 1, 2]], trivial⟩, fun e => ?_⟩
  have := congrArg (fun r => r.R 0 2) e
  simp [serial, P, I, ofUtility] at this

/-- The Possibility Theorem applies to the serial rule: its hypotheses hold together. -/
theorem serial_dictatorial : Dictatorial serial :=
  (possibility_theorem serial (by simp) serial_positiveAssociation
    serial_independence).resolve_left serial_not_imposed

/-- The theorem on a free set applies to the split rule, where the list of admissible orderings is
restricted. -/
theorem split_dictator_exists : ∃ i, DictatorOn split regular i :=
  (possibility_theorem_on split encard_regular.ge splitLists_freeOn
    (split_positiveAssociationOn regular) split_independence).resolve_left
    fun ⟨x, _, y, _, h⟩ => split_not_imposed ⟨x, trivial, y, trivial, h⟩

/-- The theorem on a free set, for the two-commodity example of the paper. Under the
individualistic assumptions, positive association on the three tabulated distributions and
independence give a function that is imposed or dictatorial on these distributions.

Reference: Arrow, *A Difficulty in the Concept of Social Welfare* (1950), Part IV and Part V,
Section 2. -/
theorem economy_possibility_theorem (F : SocialWelfareFunction individualisticLists)
    (h2 : PositiveAssociationOn F (range table)) (h3 : Independence F) :
    ImposedOn F (range table) ∨ ∃ i, DictatorOn F (range table) i :=
  possibility_theorem_on F encard_range_table.ge individualisticLists_freeOn h2 h3

end

end Arr50
