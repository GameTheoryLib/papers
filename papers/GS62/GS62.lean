module

public import GameTheoryLib.NormalForm.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Cast.WithTop
public import Mathlib.Order.WithBot
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic

/-!
# Gale and Shapley: college admissions and the stability of marriage

Applicants are assigned to colleges with quotas. Every applicant ranks the colleges on a list, and
every college ranks the applicants on a list. The deferred acceptance procedure runs in stages:
each applicant applies to the best college that has not rejected them yet, and each college
keeps the best applicants up to its quota and rejects the others. The final assignment is stable
(Theorem 1 and Section 4), and every applicant does at least as well in it as in any other stable
assignment (Theorem 2).

Ranks are natural numbers, and a smaller rank is better, as in the ranking matrices of the paper.

GameTheoryLib has no matching model, so the admissions problem is a new structure. The section on
the application game links it to `GameTheoryLib.StrategicGame`: stable assignments are the Nash
equilibrium outcomes of the game in which every applicant applies to one college.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage*, The American
Mathematical Monthly 69(1) (1962), 9–15.
-/

namespace GS62

@[expose] public section

open Finset

variable {I C : Type*}

/-! ### The model -/

/-- An admissions problem with applicants `I` and colleges `C`. Everyone ranks the members of the
other side on their own list. Smaller ranks are better and there are no ties on a list. Ranks
outside the lists carry no meaning.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 2. -/
structure AdmissionsProblem (I C : Type*) where
  /-- The largest number of applicants that each college can admit. -/
  quota : C → ℕ
  /-- The colleges that an applicant would accept. -/
  applicantList : I → Finset C
  /-- The applicants that a college would admit. -/
  collegeList : C → Finset I
  /-- The rank that an applicant gives to a college. Lower is better. -/
  applicantRank : I → C → ℕ
  /-- The rank that a college gives to an applicant. Lower is better. -/
  collegeRank : C → I → ℕ
  /-- An applicant ranks no two listed colleges equally. -/
  applicantRank_injOn : ∀ i, Set.InjOn (applicantRank i) (applicantList i)
  /-- A college ranks no two listed applicants equally. -/
  collegeRank_injOn : ∀ A, Set.InjOn (collegeRank A) (collegeList A)

namespace AdmissionsProblem

section Definitions

variable [DecidableEq C] (P : AdmissionsProblem I C)

/-- The rank that applicant `i` gives to an outcome. Staying unassigned, or going to a college that
is not on the list, has the worst rank `⊤`. -/
def outcomeRank (i : I) : Option C → WithTop ℕ
  | none => ⊤
  | some A => if A ∈ P.applicantList i then (P.applicantRank i A : WithTop ℕ) else ⊤

/-- An assignment sends every applicant to at most one college. It respects both lists and the
quotas.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 2. -/
structure IsAssignment [Fintype I] (μ : I → Option C) : Prop where
  /-- Applicants go only to colleges on their list. -/
  mem_applicantList : ∀ i A, μ i = some A → A ∈ P.applicantList i
  /-- Colleges admit only applicants on their list. -/
  mem_collegeList : ∀ i A, μ i = some A → i ∈ P.collegeList A
  /-- No college exceeds its quota. -/
  card_le_quota : ∀ A, #{i | μ i = some A} ≤ P.quota A

/-- Applicant `i` and college `A` can upset `μ`: the applicant prefers `A` to the present outcome,
the college would admit the applicant, and it has a free place or prefers the applicant to someone
it has admitted. -/
def Blocks [Fintype I] (μ : I → Option C) (i : I) (A : C) : Prop :=
  P.outcomeRank i (some A) < P.outcomeRank i (μ i) ∧ i ∈ P.collegeList A ∧
    (#{j | μ j = some A} < P.quota A ∨
      ∃ j, μ j = some A ∧ P.collegeRank A i < P.collegeRank A j)

/-- An assignment is stable if no applicant and college can upset it. Unassigned applicants and
free places count, which the printed definition leaves open.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
first Definition of Section 2, completed. -/
structure IsStable [Fintype I] (μ : I → Option C) : Prop extends P.IsAssignment μ where
  /-- No applicant and college can upset the assignment. -/
  not_blocks : ∀ i A, ¬ P.Blocks μ i A

/-- The printed definition of an unstable assignment: applicants `i` and `j` are assigned to `A` and
`B`, although `j` prefers `A` to `B` and `A` prefers `j` to `i`.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
first Definition of Section 2. -/
def IsUnstableAsPrinted (μ : I → Option C) : Prop :=
  ∃ i j A B, μ i = some A ∧ μ j = some B ∧
    P.outcomeRank j (some A) < P.outcomeRank j (some B) ∧
    j ∈ P.collegeList A ∧ P.collegeRank A j < P.collegeRank A i

/-- An assignment is fair if no applicant prefers a college that admitted someone it likes less.
The envious applicant may be unassigned. Free places are ignored. -/
structure IsFair [Fintype I] (μ : I → Option C) : Prop extends P.IsAssignment μ where
  /-- Nobody is passed over for a less preferred applicant. -/
  no_envy : ∀ i j A, μ i = some A → P.outcomeRank j (some A) < P.outcomeRank j (μ j) →
    j ∈ P.collegeList A → ¬ P.collegeRank A j < P.collegeRank A i

/-- A stable assignment is optimal if every applicant is at least as well off as in any other stable
assignment.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
second Definition of Section 2. -/
structure IsOptimal [Fintype I] (μ : I → Option C) : Prop extends P.IsStable μ where
  /-- Every applicant weakly prefers `μ` to every stable assignment. -/
  rank_le : ∀ ν, P.IsStable ν → ∀ i, P.outcomeRank i (μ i) ≤ P.outcomeRank i (ν i)

/-! ### The deferred acceptance procedure -/

variable [DecidableEq I]

/-- The colleges to which applicant `i` is willing and permitted to apply. -/
def permitted (i : I) : Finset C := {A ∈ P.applicantList i | i ∈ P.collegeList A}

/-- When `R i` is the set of colleges that have rejected `i` so far, applicant `i` applies to the
best permitted college outside `R i`. -/
def Applies (R : I → Finset C) (i : I) (A : C) : Prop :=
  A ∈ P.permitted i \ R i ∧ ∀ B ∈ P.permitted i \ R i, P.applicantRank i A ≤ P.applicantRank i B

/-- Whether an applicant applies to a college can be decided. -/
instance (R : I → Finset C) (i : I) (A : C) : Decidable (P.Applies R i A) :=
  inferInstanceAs (Decidable (_ ∧ _))

variable [Fintype I]

/-- College `A` rejects applicant `i` if `i` applies to it and at least `quota A` of the present
applicants are better. So the college keeps the best applicants up to its quota. -/
def Rejects (R : I → Finset C) (i : I) (A : C) : Prop :=
  P.Applies R i A ∧
    P.quota A ≤ #{j | P.Applies R j A ∧ P.collegeRank A j < P.collegeRank A i}

/-- Whether a college rejects an applicant can be decided. -/
instance (R : I → Finset C) (i : I) (A : C) : Decidable (P.Rejects R i A) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- One stage of the procedure: the new rejections are added to the old ones.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 4. -/
def stage (R : I → Finset C) (i : I) : Finset C :=
  R i ∪ {A ∈ P.permitted i | P.Rejects R i A}

/-- The colleges that have rejected each applicant after `k` stages. The applications of stage
`k + 1` are given by `P.Applies (P.rejections k)`. -/
def rejections (k : ℕ) : I → Finset C := P.stage^[k] fun _ => ∅

open Classical in
/-- The assignment given by the deferred acceptance procedure. The number of stages is large enough
for rejections to stop, see `rejections_eq_of_card_le`. Every applicant goes to the college to
which they then apply, if any.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 4. -/
noncomputable def deferredAcceptance (i : I) : Option C :=
  if h : ∃ A, P.Applies (P.rejections (∑ j, #(P.permitted j))) i A then some h.choose else none

end Definitions

end AdmissionsProblem

/-! ### A concrete admissions problem -/

/-- Four applicants and two colleges with quotas `2` and `1`. Applicants `0` and `1` list both
colleges, and applicants `2` and `3` list only college `0`. College `0` ranks the applicants
`2, 1, 0, 3`. College `1` lists only `0` and `1`, in this order. -/
def sample : AdmissionsProblem (Fin 4) (Fin 2) where
  quota := ![2, 1]
  applicantList := ![{0, 1}, {0, 1}, {0}, {0}]
  collegeList := ![{0, 1, 2, 3}, {0, 1}]
  applicantRank := ![![1, 2], ![2, 1], ![1, 2], ![1, 2]]
  collegeRank := ![![3, 2, 1, 4], ![1, 2, 3, 4]]
  applicantRank_injOn := by unfold Set.InjOn; decide
  collegeRank_injOn := by unfold Set.InjOn; decide

/-- The assignment of the procedure in `sample`. Applicant `3` stays unassigned. -/
def sampleBest : Fin 4 → Option (Fin 2) := ![some 0, some 1, some 0, none]

/-- A second stable assignment in `sample`. Applicants `0` and `1` are worse off. -/
def sampleOther : Fin 4 → Option (Fin 2) := ![some 1, some 0, some 0, none]

/-- Both assignments of `sample` are stable, so the definitions can be satisfied. -/
example : sample.IsStable sampleBest ∧ sample.IsStable sampleOther :=
  ⟨⟨⟨by decide, by decide, by decide⟩, by unfold AdmissionsProblem.Blocks; decide⟩,
    ⟨⟨by decide, by decide, by decide⟩, by unfold AdmissionsProblem.Blocks; decide⟩⟩

/-! ### Choosing the best few -/

/-- If `T` has at least `q` elements, then at least `q` of them have fewer than `q` better elements
in `T`. -/
theorem le_card_top (T : Finset I) (f : I → ℕ) {q : ℕ} (h : q ≤ #T) :
    q ≤ #{j ∈ T | #{l ∈ T | f l < f j} < q} := by
  classical
  by_contra! hlt
  have hne : (T \ {j ∈ T | #{l ∈ T | f l < f j} < q}).Nonempty := by
    rw [← card_pos, card_sdiff_of_subset (filter_subset _ _)]
    omega
  obtain ⟨j, hj, hmin⟩ := exists_min_image _ f hne
  rw [mem_sdiff, mem_filter, not_and] at hj
  refine hj.2 hj.1 (lt_of_le_of_lt (card_le_card fun l hl => ?_) hlt)
  rw [mem_filter] at hl
  by_contra hl'
  exact (hmin l (mem_sdiff.2 ⟨hl.1, hl'⟩)).not_gt hl.2

/-- Without ties, at most `q` elements of `T` have fewer than `q` better elements in `T`. -/
theorem card_top_le (T : Finset I) {f : I → ℕ} (hf : Set.InjOn f T) (q : ℕ) :
    #{j ∈ T | #{l ∈ T | f l < f j} < q} ≤ q := by
  classical
  rcases ({j ∈ T | #{l ∈ T | f l < f j} < q}).eq_empty_or_nonempty with h | h
  · simp [h]
  obtain ⟨j, hj, hmax⟩ := exists_max_image _ f h
  have hsub : ({j ∈ T | #{l ∈ T | f l < f j} < q}).erase j ⊆ {l ∈ T | f l < f j} := by
    intro l hl
    rw [mem_erase] at hl
    have hlT := (mem_filter.1 hl.2).1
    refine mem_filter.2 ⟨hlT, lt_of_le_of_ne (hmax l hl.2) fun he => hl.1 ?_⟩
    exact hf hlT (mem_filter.1 hj).1 he
  have h1 := card_le_card hsub
  rw [card_erase_of_mem hj] at h1
  have h2 := (mem_filter.1 hj).2
  omega

namespace AdmissionsProblem

/-! ### Elementary facts about stability and optimality -/

section Stability

variable [DecidableEq C] (P : AdmissionsProblem I C)

/-- The rank of a college on the applicant's list. -/
theorem outcomeRank_some {i : I} {A : C} (h : A ∈ P.applicantList i) :
    P.outcomeRank i (some A) = P.applicantRank i A := by simp [outcomeRank, h]

/-- A college that improves on some outcome is on the applicant's list. -/
theorem mem_of_outcomeRank_lt {i : I} {A : C} {x : Option C}
    (h : P.outcomeRank i (some A) < P.outcomeRank i x) : A ∈ P.applicantList i := by
  by_contra hA
  simp [outcomeRank, hA] at h

variable {P} [Fintype I]

/-- A stable assignment is fair. -/
theorem IsStable.isFair {μ : I → Option C} (h : P.IsStable μ) : P.IsFair μ where
  toIsAssignment := h.toIsAssignment
  no_envy i j A hi hj hA hr := h.not_blocks j A ⟨hj, hA, Or.inr ⟨i, hi, hr⟩⟩

/-- A fair assignment is not unstable in the printed sense. -/
theorem IsFair.not_isUnstableAsPrinted {μ : I → Option C} (h : P.IsFair μ) :
    ¬ P.IsUnstableAsPrinted μ := by
  rintro ⟨i, j, A, B, hi, hj, hr, hA, hc⟩
  exact h.no_envy i j A hi (hj ▸ hr) hA hc

omit [Fintype I] in
/-- Leaving everybody unassigned is never unstable in the printed sense, whatever the quotas. -/
theorem not_isUnstableAsPrinted_none : ¬ P.IsUnstableAsPrinted fun _ => none := by
  rintro ⟨i, j, A, B, hi, -⟩
  exact Option.some_ne_none A hi.symm

/-- If everyone is assigned, an assignment is fair when it is not unstable in the printed sense. -/
theorem isFair_of_not_isUnstableAsPrinted {μ : I → Option C} (h : P.IsAssignment μ)
    (hall : ∀ i, μ i ≠ none) (hμ : ¬ P.IsUnstableAsPrinted μ) : P.IsFair μ where
  toIsAssignment := h
  no_envy i j A hi hj hA hc := by
    obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 (hall j)
    exact hμ ⟨i, j, A, B, hi, hB, hB ▸ hj, hA, hc⟩

/-- The printed definition is equivalent to the completed one if every applicant is assigned and
every quota is filled. -/
theorem isStable_iff_not_isUnstableAsPrinted {μ : I → Option C} (h : P.IsAssignment μ)
    (hall : ∀ i, μ i ≠ none) (hfull : ∀ A, #{i | μ i = some A} = P.quota A) :
    P.IsStable μ ↔ ¬ P.IsUnstableAsPrinted μ := by
  refine ⟨fun hs => hs.isFair.not_isUnstableAsPrinted, fun hu => ⟨h, ?_⟩⟩
  rintro i A ⟨hr, hA, hlt | ⟨j, hj, hc⟩⟩
  · exact hlt.ne (hfull A)
  · exact (isFair_of_not_isUnstableAsPrinted h hall hu).no_envy j i A hj hr hA hc

/-- There is at most one optimal assignment.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 11. -/
theorem IsOptimal.unique {μ ν : I → Option C} (hμ : P.IsOptimal μ) (hν : P.IsOptimal ν) :
    μ = ν := by
  funext i
  have h := le_antisymm (hμ.rank_le ν hν.toIsStable i) (hν.rank_le μ hμ.toIsStable i)
  rcases hA : μ i with _ | A <;> rcases hB : ν i with _ | B
  · rfl
  · simp [hA, hB, outcomeRank, hν.mem_applicantList i B hB] at h
  · simp [hA, hB, outcomeRank, hμ.mem_applicantList i A hA] at h
  · have hA' := hμ.mem_applicantList i A hA
    have hB' := hν.mem_applicantList i B hB
    rw [hA, hB, P.outcomeRank_some hA', P.outcomeRank_some hB', Nat.cast_inj] at h
    rw [P.applicantRank_injOn i hA' hB' h]

/-- With enough applicants, all of them acceptable to everybody and accepting everybody, every
stable assignment gives each college precisely its quota.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 9. -/
theorem IsStable.card_eq_quota [Fintype C] {μ : I → Option C} (h : P.IsStable μ)
    (hI : ∀ i A, A ∈ P.applicantList i) (hC : ∀ A i, i ∈ P.collegeList A)
    (hn : ∑ A, P.quota A ≤ Fintype.card I) (A : C) : #{i | μ i = some A} = P.quota A := by
  classical
  refine (h.card_le_quota A).antisymm (not_lt.1 fun hlt => ?_)
  have hall : ∀ i, μ i ≠ none := fun i hi =>
    h.not_blocks i A ⟨by simp [hi, outcomeRank, hI i A], hC A i, Or.inl hlt⟩
  have hsum : Fintype.card I = ∑ B, #{i | μ i = some B} := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := μ) (t := univ.map .some)]
    · simp
    · intro i _
      obtain ⟨B, hB⟩ := Option.ne_none_iff_exists'.1 (hall i)
      simp [hB]
  have := sum_lt_sum (fun B _ => h.card_le_quota B) ⟨A, mem_univ A, hlt⟩
  omega

end Stability

/-! ### Analysis of the procedure -/

section Procedure

variable [DecidableEq C] [DecidableEq I] {P : AdmissionsProblem I C}

omit [DecidableEq C] in
/-- A college is permitted if it is on the applicant's list and the applicant is on its list. -/
theorem mem_permitted {i : I} {A : C} :
    A ∈ P.permitted i ↔ A ∈ P.applicantList i ∧ i ∈ P.collegeList A := by simp [permitted]

theorem Applies.permitted {R : I → Finset C} {i : I} {A : C} (h : P.Applies R i A) :
    A ∈ P.permitted i := (mem_sdiff.1 h.1).1

/-- Every applicant applies to at most one college at a time. -/
theorem Applies.unique {R : I → Finset C} {i : I} {A B : C} (hA : P.Applies R i A)
    (hB : P.Applies R i B) : A = B :=
  P.applicantRank_injOn i (mem_permitted.1 hA.permitted).1 (mem_permitted.1 hB.permitted).1
    ((hA.2 B hB.1).antisymm (hB.2 A hA.1))

/-- An applicant who has not been rejected by a permitted college `A` applies to a college that is
at least as good as `A`. -/
theorem exists_applies {R : I → Finset C} {i : I} {A : C} (hA : A ∈ P.permitted i)
    (hR : A ∉ R i) : ∃ B, P.Applies R i B ∧ P.applicantRank i B ≤ P.applicantRank i A := by
  have hmem : A ∈ P.permitted i \ R i := mem_sdiff.2 ⟨hA, hR⟩
  obtain ⟨B, hB, hmin⟩ := exists_min_image _ (P.applicantRank i) ⟨A, hmem⟩
  exact ⟨B, ⟨hB, hmin⟩, hmin A hmem⟩

variable [Fintype I]

/-- A college has rejected `i` after one more stage if it did so before or does so now. -/
theorem mem_stage {R : I → Finset C} {i : I} {A : C} :
    A ∈ P.stage R i ↔ A ∈ R i ∨ P.Rejects R i A := by
  simp only [stage, mem_union, mem_filter]
  exact or_congr_right ⟨fun h => h.2, fun h => ⟨h.1.permitted, h⟩⟩

/-- Stage `k + 1` acts on the rejections of the first `k` stages. -/
theorem rejections_succ (k : ℕ) : P.rejections (k + 1) = P.stage (P.rejections k) :=
  Function.iterate_succ_apply' _ _ _

/-- An applicant who is kept applies to the same college at the next stage. -/
theorem Applies.stage {R : I → Finset C} {i : I} {A : C} (h : P.Applies R i A)
    (hr : ¬ P.Rejects R i A) : P.Applies (P.stage R) i A := by
  have : P.stage R i = R i := by
    ext B
    rw [mem_stage, or_iff_left]
    intro hB
    exact hr (h.unique hB.1 ▸ hB)
  unfold Applies
  rw [this]
  exact h

/-- Once a college has a full quota of applicants better than `i`, this remains so. -/
theorem quota_le_stage {R : I → Finset C} {i : I} {A : C}
    (h : P.quota A ≤ #{j | P.Applies R j A ∧ P.collegeRank A j < P.collegeRank A i}) :
    P.quota A ≤ #{j | P.Applies (P.stage R) j A ∧ P.collegeRank A j < P.collegeRank A i} := by
  refine (le_card_top _ (P.collegeRank A) h).trans (card_le_card fun j hj => ?_)
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  refine ⟨hj.1.1.stage fun hr => hj.2.not_ge (hr.2.trans (card_le_card fun l hl => ?_)), hj.1.2⟩
  simp only [mem_filter, mem_univ, true_and] at hl ⊢
  exact ⟨⟨hl.1, hl.2.trans hj.1.2⟩, hl.2⟩

/-- A college that has rejected `i` has a full quota of better applicants at every later stage.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
proof of Theorem 1. -/
theorem quota_le_of_mem_rejections {k : ℕ} {i : I} {A : C} (h : A ∈ P.rejections k i) :
    P.quota A ≤
      #{j | P.Applies (P.rejections k) j A ∧ P.collegeRank A j < P.collegeRank A i} := by
  induction k with
  | zero => simp [rejections] at h
  | succ k ih =>
    rw [rejections_succ] at h ⊢
    exact quota_le_stage ((mem_stage.1 h).elim ih fun hr => hr.2)

/-- No applicant is ever rejected by a college to which some fair assignment sends them.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
proof of Theorem 2. -/
theorem notMem_rejections_of_isFair {ν : I → Option C} (hν : P.IsFair ν) (k : ℕ) :
    ∀ i A, ν i = some A → A ∉ P.rejections k i := by
  induction k with
  | zero => simp [rejections]
  | succ k ih =>
    intro i A hi hA
    rw [rejections_succ, mem_stage] at hA
    refine hA.elim (ih i A hi) fun hr => ?_
    obtain ⟨j, hj, hjA⟩ : ∃ j, (P.Applies (P.rejections k) j A ∧
        P.collegeRank A j < P.collegeRank A i) ∧ ν j ≠ some A := by
      by_contra! hall
      have hsub : insert i ({j | P.Applies (P.rejections k) j A ∧
          P.collegeRank A j < P.collegeRank A i} : Finset I) ⊆
          ({j | ν j = some A} : Finset I) := by
        intro j hj
        rcases mem_insert.1 hj with rfl | hj
        · simpa using hi
        · simpa using hall j (by simpa using hj)
      have h1 := card_le_card hsub
      rw [card_insert_of_notMem (by simp)] at h1
      have h2 := hν.card_le_quota A
      have h3 := hr.2
      omega
    have hAj := mem_permitted.1 hj.1.permitted
    refine hν.no_envy i j A hi ?_ hAj.2 hj.2
    rw [P.outcomeRank_some hAj.1]
    rcases hB : ν j with _ | B
    · exact WithTop.coe_lt_top (P.applicantRank j A)
    · have hBj := hν.mem_applicantList j B hB
      rw [P.outcomeRank_some hBj, Nat.cast_lt]
      refine lt_of_le_of_ne (hj.1.2 B (mem_sdiff.2
        ⟨mem_permitted.2 ⟨hBj, hν.mem_collegeList j B hB⟩, ih j B hB⟩)) fun he => hjA ?_
      rw [hB, P.applicantRank_injOn j hAj.1 hBj he]

/-! ### Termination -/

/-- Only permitted colleges reject an applicant. -/
theorem rejections_subset_permitted (k : ℕ) (i : I) : P.rejections k i ⊆ P.permitted i := by
  induction k with
  | zero => simp [rejections]
  | succ k ih =>
    rw [rejections_succ]
    exact union_subset ih (filter_subset _ _)

/-- As long as there are rejections, every stage adds at least one. -/
theorem rejections_eq_or_le (k : ℕ) :
    P.rejections (k + 1) = P.rejections k ∨ k + 1 ≤ ∑ i, #(P.rejections (k + 1) i) := by
  induction k with
  | zero =>
    by_cases h : P.rejections (0 + 1) = P.rejections 0
    · exact Or.inl h
    · right
      by_contra! h0
      have h1 : ∑ i, #(P.rejections (0 + 1) i) = 0 := by omega
      refine h (funext fun i => ?_)
      have := (sum_eq_zero_iff.1 h1) i (mem_univ i)
      simpa [rejections] using this
  | succ k ih =>
    by_cases h : P.rejections (k + 1 + 1) = P.rejections (k + 1)
    · exact Or.inl h
    · right
      have hk : k + 1 ≤ ∑ i, #(P.rejections (k + 1) i) := ih.resolve_left fun h' => h (by
        rw [rejections_succ (k + 1), h', ← rejections_succ, h'])
      have hsub : ∀ i, P.rejections (k + 1) i ⊆ P.rejections (k + 1 + 1) i := fun i => by
        rw [rejections_succ (k + 1)]
        exact subset_union_left
      obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      have := sum_lt_sum (s := univ) (fun i _ => card_le_card (hsub i))
        ⟨i, mem_univ i, card_lt_card ((hsub i).ssubset_of_ne (Ne.symm hi))⟩
      omega

/-- If there are never more than `m` rejections in total, there is none after stage `m`. -/
theorem rejections_eq_of_card_le {m : ℕ} (h : ∀ k, ∑ i, #(P.rejections k i) ≤ m) {k : ℕ}
    (hk : m ≤ k) : P.rejections k = P.rejections m := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    have := (rejections_eq_or_le (P := P) k).resolve_right fun h' => by
      have := h (k + 1)
      omega
    rw [this, ih]

/-- After a stage without rejections the procedure does not change any more. -/
theorem rejections_eq_of_succ_eq {m : ℕ} (h : P.rejections (m + 1) = P.rejections m) {k : ℕ}
    (hk : m ≤ k) : P.rejections k = P.rejections m := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k _ ih => rw [rejections_succ, ih, ← rejections_succ, h]

/-- The number of stages in the definition of `deferredAcceptance` is large enough. -/
theorem rejections_final :
    P.rejections (∑ j, #(P.permitted j) + 1) = P.rejections (∑ j, #(P.permitted j)) :=
  rejections_eq_of_card_le
    (fun k => sum_le_sum fun i _ => card_le_card (rejections_subset_permitted k i)) (Nat.le_succ _)

/-- The assignment of the procedure can be read off after any stage without rejections: every
applicant goes to the college to which they apply. -/
theorem deferredAcceptance_eq_some_iff {m : ℕ} (h : P.rejections (m + 1) = P.rejections m)
    {i : I} {A : C} : P.deferredAcceptance i = some A ↔ P.Applies (P.rejections m) i A := by
  have hm : P.rejections (∑ j, #(P.permitted j)) = P.rejections m := by
    rcases le_total m (∑ j, #(P.permitted j)) with hle | hle
    · exact rejections_eq_of_succ_eq h hle
    · exact (rejections_eq_of_succ_eq rejections_final hle).symm
  unfold deferredAcceptance
  rw [hm]
  split_ifs with hex
  · rw [Option.some_inj]
    exact ⟨fun he => he ▸ hex.choose_spec, fun hA => hex.choose_spec.unique hA⟩
  · simpa using fun hA => hex ⟨A, hA⟩

/-- An applicant left unassigned by the procedure has been rejected by every permitted college, and
one who is assigned to a worse outcome than a permitted college `A` has been rejected by `A`. -/
theorem mem_rejections_of_lt {m : ℕ} (h : P.rejections (m + 1) = P.rejections m) {i : I} {A : C}
    (hA : A ∈ P.permitted i)
    (hr : P.outcomeRank i (some A) < P.outcomeRank i (P.deferredAcceptance i)) :
    A ∈ P.rejections m i := by
  by_contra hR
  obtain ⟨B, hB, hle⟩ := exists_applies hA hR
  rw [(deferredAcceptance_eq_some_iff h).2 hB, P.outcomeRank_some (mem_permitted.1 hA).1,
    P.outcomeRank_some (mem_permitted.1 hB.permitted).1, Nat.cast_lt] at hr
  omega

/-- An applicant ends up unassigned exactly when they have no college left to apply to. -/
theorem deferredAcceptance_eq_none_iff {m : ℕ} (h : P.rejections (m + 1) = P.rejections m)
    {i : I} : P.deferredAcceptance i = none ↔ ∀ A, ¬ P.Applies (P.rejections m) i A := by
  simp_rw [← deferredAcceptance_eq_some_iff h, Option.eq_none_iff_forall_ne_some]

/-- If every college has a place to offer, then `n` applicants collect at most `(n - 1) ^ 2`
rejections in total, whatever the number of colleges. At most `n - 1` colleges ever reject somebody,
and each of them keeps somebody, so it rejects at most `n - 1` applicants. -/
theorem sum_card_rejections_le (hq : ∀ A, 0 < P.quota A) (k : ℕ) :
    ∑ i, #(P.rejections k i) ≤ (Fintype.card I - 1) ^ 2 := by
  set W : ℕ → Finset C := fun k => univ.biUnion (P.rejections k) with hW
  have hmem : ∀ {k A}, A ∈ W k ↔ ∃ i, A ∈ P.rejections k i := by simp [hW]
  -- a college with a full quota of applicants keeps one of them
  have keep : ∀ {k A i}, P.quota A ≤ #{j | P.Applies (P.rejections k) j A ∧
      P.collegeRank A j < P.collegeRank A i} →
      ∃ j, P.Applies (P.rejections k) j A ∧ ¬ P.Rejects (P.rejections k) j A := by
    intro k A i h
    obtain ⟨j, hj⟩ := card_pos.1 ((hq A).trans_le (le_card_top _ (P.collegeRank A) h))
    simp only [mem_filter, mem_univ, true_and] at hj
    refine ⟨j, hj.1.1, fun hr => hj.2.not_ge (hr.2.trans (card_le_card fun l hl => ?_))⟩
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact ⟨⟨hl.1, hl.2.trans hj.1.2⟩, hl.2⟩
  have hcard : ∀ k, #(W k) ≤ Fintype.card I - 1 := by
    intro k
    induction k with
    | zero =>
      have : W 0 = ∅ := by
        ext A
        simp [hmem, rejections]
      simp [this]
    | succ k ih =>
      by_cases h : P.rejections (k + 1) = P.rejections k
      · simpa [hW, h] using ih
      obtain ⟨i₀, A₀, hr₀⟩ : ∃ i A, P.Rejects (P.rejections k) i A := by
        by_contra! hno
        refine h (funext fun i => ?_)
        ext A
        rw [rejections_succ, mem_stage]
        exact or_iff_left (hno i A)
      have hkeep : ∀ A ∈ W (k + 1), ∃ j, P.Applies (P.rejections k) j A ∧
          ¬ P.Rejects (P.rejections k) j A := by
        intro A hA
        obtain ⟨i, hi⟩ := hmem.1 hA
        rw [rejections_succ, mem_stage] at hi
        exact keep (hi.elim quota_le_of_mem_rejections fun hr => hr.2)
      have : Nonempty I := ⟨i₀⟩
      choose! g hg using hkeep
      rw [← card_univ, ← card_erase_of_mem (mem_univ i₀)]
      refine card_le_card_of_injOn g (fun A hA => ?_) fun A hA B hB hAB => ?_
      · refine mem_coe.2 (mem_erase.2 ⟨fun he => (hg A hA).2 ?_, mem_univ _⟩)
        have := (hg A hA).1
        rw [he] at this ⊢
        exact this.unique hr₀.1 ▸ hr₀
      · have := (hg A hA).1
        rw [hAB] at this
        exact this.unique (hg B hB).1
  have hdouble : ∑ i, #(P.rejections k i) = ∑ A ∈ W k, #{i | A ∈ P.rejections k i} := by
    refine Eq.trans ?_ (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := univ) (t := W k)
      fun i A => A ∈ P.rejections k i)
    refine sum_congr rfl fun i _ => congrArg card ?_
    ext A
    simp only [bipartiteAbove, mem_filter]
    exact ⟨fun h => ⟨hmem.2 ⟨i, h⟩, h⟩, fun h => h.2⟩
  rw [hdouble, sq]
  refine (sum_le_card_nsmul _ _ (Fintype.card I - 1) fun A hA => ?_).trans
    (Nat.mul_le_mul_right _ (hcard k))
  obtain ⟨i, hi⟩ := hmem.1 hA
  obtain ⟨j, hj, -⟩ := keep (quota_le_of_mem_rejections hi)
  rw [← card_univ, ← card_erase_of_mem (mem_univ j)]
  refine card_le_card fun l hl => mem_erase.2 ⟨?_, mem_univ _⟩
  rintro rfl
  exact (mem_sdiff.1 hj.1).2 (by simpa using hl)

/-- If every college has a place to offer, then for `n` applicants no rejection takes place at stage
`(n - 1) ^ 2 + 1 = n ^ 2 - 2 * n + 2`, so the procedure is over.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
proof of Theorem 1. -/
theorem rejections_stop (hq : ∀ A, 0 < P.quota A) :
    P.rejections ((Fintype.card I - 1) ^ 2 + 1) = P.rejections ((Fintype.card I - 1) ^ 2) :=
  rejections_eq_of_card_le (sum_card_rejections_le hq) (Nat.le_succ _)

/-! ### Stability and optimality of the procedure -/

/-- The deferred acceptance procedure gives a stable assignment.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 4. -/
theorem isStable_deferredAcceptance (P : AdmissionsProblem I C) :
    P.IsStable P.deferredAcceptance := by
  have hfin := P.rejections_final
  have hiff := fun i A => deferredAcceptance_eq_some_iff hfin (i := i) (A := A)
  have hassign : P.IsAssignment P.deferredAcceptance := by
    refine ⟨fun i A hi => (mem_permitted.1 ((hiff i A).1 hi).permitted).1,
      fun i A hi => (mem_permitted.1 ((hiff i A).1 hi).permitted).2, fun A => ?_⟩
    have hinj : Set.InjOn (P.collegeRank A)
        ({j | P.Applies (P.rejections (∑ j, #(P.permitted j))) j A} : Finset I) :=
      (P.collegeRank_injOn A).mono fun j hj =>
        (mem_permitted.1 (Applies.permitted (by simpa using hj))).2
    refine (card_le_card fun i hi => ?_).trans (card_top_le _ hinj (P.quota A))
    have hi' := (hiff i A).1 (by simpa using hi)
    refine mem_filter.2 ⟨by simpa using hi', ?_⟩
    rw [filter_filter]
    by_contra! hq
    have : A ∈ P.rejections (∑ j, #(P.permitted j) + 1) i := by
      rw [rejections_succ]
      exact mem_stage.2 (Or.inr ⟨hi', hq⟩)
    rw [hfin] at this
    exact (mem_sdiff.1 hi'.1).2 this
  refine ⟨hassign, fun i A ⟨hr, hA, hb⟩ => ?_⟩
  have hrej := mem_rejections_of_lt hfin (mem_permitted.2 ⟨P.mem_of_outcomeRank_lt hr, hA⟩) hr
  have hq := quota_le_of_mem_rejections hrej
  have hsub : ({j | P.Applies (P.rejections (∑ j, #(P.permitted j))) j A ∧
      P.collegeRank A j < P.collegeRank A i} : Finset I) ⊆
      ({j | P.deferredAcceptance j = some A} : Finset I) := fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact (hiff j A).2 hj.1
  rcases hb with hlt | ⟨j, hj, hc⟩
  · exact absurd (hq.trans (card_le_card hsub)) hlt.not_ge
  · have heq := eq_of_subset_of_card_le hsub ((hassign.card_le_quota A).trans hq)
    have : j ∈ ({j | P.deferredAcceptance j = some A} : Finset I) := by simpa using hj
    rw [← heq, mem_filter] at this
    exact this.2.2.not_gt hc

/-- Every applicant is at least as well off under the deferred acceptance procedure as in any fair
assignment. Such an assignment may leave places free that applicants would like to have. -/
theorem deferredAcceptance_le_of_isFair {ν : I → Option C} (hν : P.IsFair ν) (i : I) :
    P.outcomeRank i (P.deferredAcceptance i) ≤ P.outcomeRank i (ν i) := by
  rcases hB : ν i with _ | B
  · exact le_top
  · refine not_lt.1 fun hlt => ?_
    exact notMem_rejections_of_isFair hν _ i B hB (mem_rejections_of_lt P.rejections_final
      (mem_permitted.2 ⟨hν.mem_applicantList i B hB, hν.mem_collegeList i B hB⟩) hlt)

/-- **Theorem 2.** The deferred acceptance procedure gives an optimal assignment: it is stable, and
every applicant is at least as well off as in any other stable assignment.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
Theorem 2. -/
theorem theorem2 (P : AdmissionsProblem I C) : P.IsOptimal P.deferredAcceptance where
  toIsStable := P.isStable_deferredAcceptance
  rank_le _ hν := deferredAcceptance_le_of_isFair hν.isFair

/-- Theorem 2 for the printed definition of instability, when the other assignment leaves nobody
unassigned. -/
theorem theorem2_as_printed {ν : I → Option C} (hν : P.IsAssignment ν) (hall : ∀ i, ν i ≠ none)
    (h : ¬ P.IsUnstableAsPrinted ν) (i : I) :
    P.outcomeRank i (P.deferredAcceptance i) ≤ P.outcomeRank i (ν i) :=
  deferredAcceptance_le_of_isFair (isFair_of_not_isUnstableAsPrinted hν hall h) i

end Procedure

/-- Every admissions problem with finitely many applicants has exactly one optimal assignment. -/
theorem existsUnique_isOptimal [DecidableEq C] [Fintype I] (P : AdmissionsProblem I C) :
    ∃! μ, P.IsOptimal μ := by
  classical
  exact ⟨_, P.theorem2, fun _ h => h.unique P.theorem2⟩

end AdmissionsProblem

/-! ### The application game

This section is not in the paper. It links stable assignments to `GameTheoryLib.StrategicGame`. -/

namespace AdmissionsProblem

section ApplicationGame

variable [DecidableEq C] [DecidableEq I] [Fintype I] (P : AdmissionsProblem I C)

/-- Every applicant applies to at most one college, and each college admits the best permitted
applicants up to its quota. The others stay unassigned. -/
def applicationOutcome (s : I → Option C) (i : I) : Option C :=
  (s i).filter fun A => A ∈ P.permitted i ∧
    #{j | (s j = some A ∧ A ∈ P.permitted j) ∧ P.collegeRank A j < P.collegeRank A i} < P.quota A

/-- The strategic game in which every applicant applies to one college or to none. The payoff is the
rank of the outcome in the reversed order, so that higher is better. -/
def applicationGame : GameTheoryLib.StrategicGame I (WithTop ℕ)ᵒᵈ where
  strategy _ := Option C
  payoff s i := OrderDual.toDual (P.outcomeRank i (P.applicationOutcome s i))

variable {P}

/-- College `A` admits `i` if `i` applies to it, is permitted to, and has fewer than `quota A`
better competitors. -/
theorem applicationOutcome_eq_some_iff {s : I → Option C} {i : I} {A : C} :
    P.applicationOutcome s i = some A ↔ s i = some A ∧ A ∈ P.permitted i ∧
      #{j | (s j = some A ∧ A ∈ P.permitted j) ∧ P.collegeRank A j < P.collegeRank A i} <
        P.quota A := by
  simp [applicationOutcome, Option.filter_eq_some_iff]

/-- In a stable assignment, every applicant who applies to their own college is admitted. -/
theorem IsStable.applicationOutcome_eq {μ : I → Option C} (h : P.IsStable μ) :
    P.applicationOutcome μ = μ := by
  funext i
  rcases hi : μ i with _ | A
  · simp [applicationOutcome, hi]
  refine applicationOutcome_eq_some_iff.2 ⟨hi,
    mem_permitted.2 ⟨h.mem_applicantList i A hi, h.mem_collegeList i A hi⟩,
    (card_lt_card ?_).trans_le (h.card_le_quota A)⟩
  refine (ssubset_iff_of_subset fun j hj => ?_).2 ⟨i, by simpa using hi, by simp⟩
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.1.1

/-- A stable assignment, read as a profile of applications, is a Nash equilibrium. -/
theorem IsStable.isNashEquilibrium {μ : I → Option C} (h : P.IsStable μ) :
    P.applicationGame.IsNashEquilibrium μ := by
  intro i a
  change P.outcomeRank i (P.applicationOutcome μ i) ≤
    P.outcomeRank i (P.applicationOutcome (Function.update μ i a) i)
  rw [h.applicationOutcome_eq]
  rcases hA : P.applicationOutcome (Function.update μ i a) i with _ | A
  · exact le_top
  obtain ⟨-, hperm, hq⟩ := applicationOutcome_eq_some_iff.1 hA
  refine not_lt.1 fun hlt => h.not_blocks i A ⟨hlt, (mem_permitted.1 hperm).2, ?_⟩
  by_contra! hno
  refine hq.not_ge (hno.1.trans (card_le_card fun j hj => ?_))
  have hj' : μ j = some A := by simpa using hj
  have hji : j ≠ i := by
    rintro rfl
    exact hlt.ne (by rw [hj'])
  have hjA := h.mem_collegeList j A hj'
  have hc : P.collegeRank A j < P.collegeRank A i := lt_of_le_of_ne (hno.2 j hj') fun he =>
    hji (P.collegeRank_injOn A hjA (mem_permitted.1 hperm).2 he)
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨⟨(Function.update_of_ne hji _ _).trans hj',
    mem_permitted.2 ⟨h.mem_applicantList j A hj', hjA⟩⟩, hc⟩

/-- The outcome of a Nash equilibrium of the application game is stable. -/
theorem isStable_of_isNashEquilibrium {s : I → Option C}
    (h : P.applicationGame.IsNashEquilibrium s) : P.IsStable (P.applicationOutcome s) := by
  have hassign : P.IsAssignment (P.applicationOutcome s) := by
    refine ⟨fun i A hi => (mem_permitted.1 (applicationOutcome_eq_some_iff.1 hi).2.1).1,
      fun i A hi => (mem_permitted.1 (applicationOutcome_eq_some_iff.1 hi).2.1).2, fun A => ?_⟩
    refine (card_le_card fun i hi => ?_).trans (card_top_le {j | s j = some A ∧ A ∈ P.permitted j}
      (f := P.collegeRank A) ((P.collegeRank_injOn A).mono fun j hj => ?_) (P.quota A))
    · obtain ⟨h1, h2, h3⟩ := applicationOutcome_eq_some_iff.1 (by simpa using hi)
      exact mem_filter.2 ⟨by simp [h1, h2], by rwa [filter_filter]⟩
    · exact (mem_permitted.1 (by simpa using hj : s j = some A ∧ A ∈ P.permitted j).2).2
  refine ⟨hassign, fun i A ⟨hr, hA, hb⟩ => ?_⟩
  have hperm : A ∈ P.permitted i := mem_permitted.2 ⟨P.mem_of_outcomeRank_lt hr, hA⟩
  -- the deviation to `A` fails, so `A` has a full quota of better applicants
  have hfull : P.quota A ≤ #{j | (s j = some A ∧ A ∈ P.permitted j) ∧
      P.collegeRank A j < P.collegeRank A i} := by
    by_contra! hlt
    have hdev : P.applicationOutcome (Function.update s i (some A)) i = some A := by
      refine applicationOutcome_eq_some_iff.2 ⟨by simp, hperm, lt_of_le_of_lt
        (card_le_card fun j hj => ?_) hlt⟩
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      have hji : j ≠ i := by
        rintro rfl
        exact lt_irrefl _ hj.2
      rwa [Function.update_of_ne hji] at hj
    have : P.outcomeRank i (P.applicationOutcome s i) ≤
        P.outcomeRank i (P.applicationOutcome (Function.update s i (some A)) i) := h i (some A)
    rw [hdev] at this
    exact this.not_gt hr
  have hsub : ({j ∈ ({j | (s j = some A ∧ A ∈ P.permitted j) ∧
      P.collegeRank A j < P.collegeRank A i} : Finset I) |
      #{l ∈ ({j | (s j = some A ∧ A ∈ P.permitted j) ∧
        P.collegeRank A j < P.collegeRank A i} : Finset I) |
        P.collegeRank A l < P.collegeRank A j} < P.quota A} : Finset I) ⊆
      ({j | P.applicationOutcome s j = some A ∧
        P.collegeRank A j < P.collegeRank A i} : Finset I) := by
    intro j hj
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    refine ⟨applicationOutcome_eq_some_iff.2 ⟨hj.1.1.1, hj.1.1.2, lt_of_le_of_lt
      (card_le_card fun l hl => ?_) hj.2⟩, hj.1.2⟩
    simp only [mem_filter, mem_univ, true_and] at hl ⊢
    exact ⟨⟨hl.1, hl.2.trans hj.1.2⟩, hl.2⟩
  have hq := (le_card_top _ (P.collegeRank A) hfull).trans (card_le_card hsub)
  have hsub' : ({j | P.applicationOutcome s j = some A ∧
      P.collegeRank A j < P.collegeRank A i} : Finset I) ⊆
      ({j | P.applicationOutcome s j = some A} : Finset I) :=
    fun j hj => by simp only [mem_filter, mem_univ, true_and] at hj ⊢; exact hj.1
  rcases hb with hlt | ⟨j, hj, hc⟩
  · exact (hq.trans (card_le_card hsub')).not_gt hlt
  · have heq := eq_of_subset_of_card_le hsub' ((hassign.card_le_quota A).trans hq)
    have hj' : j ∈ ({j | P.applicationOutcome s j = some A} : Finset I) := by simpa using hj
    rw [← heq, mem_filter] at hj'
    exact hj'.2.2.not_gt hc

/-- Stable assignments are exactly the Nash equilibrium outcomes of the application game. This is
not in the paper. -/
theorem isStable_iff_exists_isNashEquilibrium {μ : I → Option C} :
    P.IsStable μ ↔ ∃ s, P.applicationGame.IsNashEquilibrium s ∧ P.applicationOutcome s = μ :=
  ⟨fun h => ⟨μ, h.isNashEquilibrium, h.applicationOutcome_eq⟩,
    fun ⟨_, hs, he⟩ => he ▸ isStable_of_isNashEquilibrium hs⟩

end ApplicationGame

end AdmissionsProblem

/-! ### The marriage problem -/

/-- Men `M` and women `W`, each of whom ranks all members of the other side without ties. Smaller
ranks are better.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 3. -/
structure MarriageProblem (M W : Type*) where
  /-- The rank that a man gives to a woman. Lower is better. -/
  manRank : M → W → ℕ
  /-- The rank that a woman gives to a man. Lower is better. -/
  womanRank : W → M → ℕ
  /-- A man ranks no two women equally. -/
  manRank_injective : ∀ m, Function.Injective (manRank m)
  /-- A woman ranks no two men equally. -/
  womanRank_injective : ∀ w, Function.Injective (womanRank w)

namespace MarriageProblem

variable {M W : Type*}

/-- A set of marriages `σ` is stable if no man and woman prefer each other to their mates.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 3. -/
def IsStable (P : MarriageProblem M W) (σ : M ≃ W) : Prop :=
  ∀ m w, ¬ (P.manRank m w < P.manRank m (σ m) ∧ P.womanRank w m < P.womanRank w (σ.symm w))

/-- A stable set of marriages is optimal for the men if every man is at least as well off as in any
other stable set of marriages. -/
structure IsManOptimal (P : MarriageProblem M W) (σ : M ≃ W) : Prop where
  /-- The set of marriages is stable. -/
  isStable : P.IsStable σ
  /-- Every man weakly prefers it to every stable set of marriages. -/
  rank_le : ∀ τ, P.IsStable τ → ∀ m, P.manRank m (σ m) ≤ P.manRank m (τ m)

/-- The same community with the roles of men and women exchanged. -/
def swap (P : MarriageProblem M W) : MarriageProblem W M where
  manRank := P.womanRank
  womanRank := P.manRank
  manRank_injective := P.womanRank_injective
  womanRank_injective := P.manRank_injective

/-- Marriage as an admissions problem: men apply to women, all quotas are `1`, and everyone is on
every list. -/
def toAdmissions [Fintype M] [Fintype W] (P : MarriageProblem M W) : AdmissionsProblem M W where
  quota _ := 1
  applicantList _ := univ
  collegeList _ := univ
  applicantRank := P.manRank
  collegeRank := P.womanRank
  applicantRank_injOn m := (P.manRank_injective m).injOn
  collegeRank_injOn w := (P.womanRank_injective w).injOn

/-- Exchanging the roles does not change which sets of marriages are stable. -/
theorem isStable_swap (P : MarriageProblem M W) {σ : M ≃ W} :
    P.swap.IsStable σ.symm ↔ P.IsStable σ :=
  ⟨fun h m w hmw => h w m ⟨hmw.2, hmw.1⟩, fun h w m hwm => h m w ⟨hwm.2, hwm.1⟩⟩

section Finite

variable [Fintype M] [Fintype W] [DecidableEq W] (P : MarriageProblem M W)

/-- For a set of marriages, the definitions of stability in Sections 2 and 3 agree. -/
theorem isStable_toAdmissions {σ : M ≃ W} :
    P.toAdmissions.IsStable (fun m => some (σ m)) ↔ P.IsStable σ := by
  classical
  have hcard : ∀ w, #{m | some (σ m) = some w} = 1 := fun w =>
    card_eq_one.2 ⟨σ.symm w, by ext m; simp [Equiv.eq_symm_apply]⟩
  constructor
  · intro h m w hmw
    refine h.not_blocks m w ⟨?_, mem_univ _, Or.inr ⟨σ.symm w, by simp, hmw.2⟩⟩
    simpa [AdmissionsProblem.outcomeRank, toAdmissions] using hmw.1
  · refine fun h => ⟨⟨fun _ _ _ => mem_univ _, fun _ _ _ => mem_univ _,
      fun w => (hcard w).le⟩, ?_⟩
    rintro m w ⟨hr, -, hlt | ⟨m', hm', hc⟩⟩
    · exact hlt.ne (hcard w)
    · refine h m w ⟨by simpa [AdmissionsProblem.outcomeRank, toAdmissions] using hr, ?_⟩
      have : σ.symm w = m' := (Equiv.symm_apply_eq σ).2 (Option.some_injective _ hm').symm
      rw [this]
      exact hc

/-- If there are at least as many men as women, a stable assignment marries every woman.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 13. -/
theorem exists_husband (h : Fintype.card W ≤ Fintype.card M) {μ : M → Option W}
    (hμ : P.toAdmissions.IsStable μ) (w : W) : ∃ m, μ m = some w := by
  have hone : #{m | μ m = some w} = 1 :=
    hμ.card_eq_quota (fun _ _ => mem_univ _) (fun _ _ => mem_univ _) (by simpa [toAdmissions]) w
  obtain ⟨m, hm⟩ := card_pos.1 (hone.symm ▸ Nat.one_pos)
  exact ⟨m, by simpa using hm⟩

/-- If there are at least as many women as men, a stable assignment marries every man.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 13. -/
theorem exists_wife (h : Fintype.card M ≤ Fintype.card W) {μ : M → Option W}
    (hμ : P.toAdmissions.IsStable μ) (m : M) : ∃ w, μ m = some w := by
  classical
  by_contra! hm
  have hnone : μ m = none := Option.eq_none_iff_forall_ne_some.2 hm
  have hex : ∀ w, ∃ m', μ m' = some w := fun w => by
    by_contra! hw
    refine hμ.not_blocks m w ⟨?_, mem_univ _, Or.inl ?_⟩
    · simp [hnone, AdmissionsProblem.outcomeRank, toAdmissions]
    · simp [hw, toAdmissions]
  choose g hg using hex
  have hinj : Set.InjOn g (univ : Finset W) := fun w _ w' _ he =>
    Option.some_injective _ (by rw [← hg w, he, hg w'])
  have h1 := card_le_card_of_injOn (t := univ.erase m) g (fun w _ => mem_coe.2 (mem_erase.2
    ⟨fun he => hm w (he ▸ hg w), mem_univ _⟩)) hinj
  rw [card_erase_of_mem (mem_univ m), card_univ, card_univ] at h1
  have h2 := Fintype.card_pos_iff.2 ⟨m⟩
  omega

/-- With equal numbers of men and women, a stable assignment marries everybody. -/
theorem exists_equiv_of_isStable (h : Fintype.card M = Fintype.card W) {μ : M → Option W}
    (hμ : P.toAdmissions.IsStable μ) : ∃ σ : M ≃ W, ∀ m, μ m = some (σ m) := by
  choose g hg using P.exists_husband h.ge hμ
  have hinj : Function.Injective g := fun w w' he =>
    Option.some_injective _ (by rw [← hg w, he, hg w'])
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).2 ⟨hinj, h.symm⟩)
  refine ⟨e.symm, fun m => ?_⟩
  have := hg (e.symm m)
  rwa [show g (e.symm m) = m from e.apply_symm_apply m] at this

variable [DecidableEq M]

/-- When the men propose, the procedure marries everybody, and the result is stable and optimal
for the men.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Section 3
and Theorem 2. -/
theorem exists_isManOptimal (h : Fintype.card M = Fintype.card W) :
    ∃ σ : M ≃ W, (∀ m, P.toAdmissions.deferredAcceptance m = some (σ m)) ∧ P.IsManOptimal σ := by
  have hopt := P.toAdmissions.theorem2
  obtain ⟨σ, hσ⟩ := P.exists_equiv_of_isStable h hopt.toIsStable
  have he : P.toAdmissions.deferredAcceptance = fun m => some (σ m) := funext hσ
  rw [he] at hopt
  refine ⟨σ, hσ, P.isStable_toAdmissions.1 hopt.toIsStable, fun τ hτ m => ?_⟩
  simpa [AdmissionsProblem.outcomeRank, toAdmissions] using
    hopt.rank_le _ (P.isStable_toAdmissions.2 hτ) m

/-- With `n` men and `n` women, every woman has received a proposal by stage
`(n - 1) ^ 2 + 1 = n ^ 2 - 2 * n + 2`.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
proof of Theorem 1. -/
theorem exists_proposal (h : Fintype.card M = Fintype.card W) (w : W) :
    ∃ m, P.toAdmissions.Applies (P.toAdmissions.rejections ((Fintype.card M - 1) ^ 2)) m w := by
  obtain ⟨σ, hσ, -⟩ := P.exists_isManOptimal h
  refine ⟨σ.symm w, (AdmissionsProblem.deferredAcceptance_eq_some_iff
    (AdmissionsProblem.rejections_stop fun _ => Nat.one_pos)).1 ?_⟩
  simp [hσ]

/-- The procedures with men and with women proposing give the same marriages exactly when there is
only one stable set of marriages.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 13. -/
theorem procedures_agree_iff (h : Fintype.card M = Fintype.card W) :
    (∀ m w, P.toAdmissions.deferredAcceptance m = some w ↔
      P.swap.toAdmissions.deferredAcceptance w = some m) ↔ ∃! σ, P.IsStable σ := by
  obtain ⟨σ, hσ, hopt⟩ := P.exists_isManOptimal h
  obtain ⟨ρ, hρ, hopt'⟩ := P.swap.exists_isManOptimal h.symm
  simp only [hσ, hρ, Option.some_inj]
  constructor
  · intro hag
    refine ⟨σ, hopt.isStable, fun τ hτ => ?_⟩
    by_contra hne
    obtain ⟨m, hm⟩ : ∃ m, τ m ≠ σ m := by
      by_contra! hall
      exact hne (Equiv.ext hall)
    have hρm : ρ (σ m) = m := (hag m (σ m)).1 rfl
    refine hτ m (σ m) ⟨lt_of_le_of_ne (hopt.rank_le τ hτ m) fun he =>
      hm (P.manRank_injective m he).symm, ?_⟩
    have hle := hopt'.rank_le τ.symm (P.isStable_swap.2 hτ) (σ m)
    rw [hρm] at hle
    refine lt_of_le_of_ne hle fun he => hm ?_
    exact (Equiv.eq_symm_apply τ).1 (P.womanRank_injective _ he)
  · rintro ⟨τ, -, huniq⟩ m w
    have h1 := huniq σ hopt.isStable
    have h2 := huniq ρ.symm ((P.isStable_swap (σ := ρ.symm)).1 (by simpa using hopt'.isStable))
    rw [h1, ← h2, Equiv.symm_apply_eq, eq_comm]

end Finite

/-- **Theorem 1.** With equal finite numbers of men and women, there is a stable set of marriages
for all preferences.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962),
Theorem 1. -/
theorem theorem1 [Finite M] [Finite W] (P : MarriageProblem M W) (h : Nat.card M = Nat.card W) :
    ∃ σ : M ≃ W, P.IsStable σ := by
  classical
  have := Fintype.ofFinite M
  have := Fintype.ofFinite W
  obtain ⟨σ, -, hσ⟩ := P.exists_isManOptimal (by simpa [Nat.card_eq_fintype_card] using h)
  exact ⟨σ, hσ.isStable⟩

end MarriageProblem

/-! ### The examples of the paper -/

/-- Example 1. Rows are the men, columns the women. The first matrix has the ranks given by the men,
the second one those given by the women.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Example 1. -/
def example1 : MarriageProblem (Fin 3) (Fin 3) where
  manRank := ![![1, 2, 3], ![3, 1, 2], ![2, 3, 1]]
  womanRank w m := ![![3, 2, 1], ![1, 3, 2], ![2, 1, 3]] m w
  manRank_injective := by decide
  womanRank_injective := by decide

/-- Example 2.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Example 2. -/
def example2 : MarriageProblem (Fin 4) (Fin 4) where
  manRank := ![![1, 2, 3, 4], ![1, 4, 3, 2], ![2, 1, 3, 4], ![4, 2, 3, 1]]
  womanRank w m := ![![3, 3, 2, 3], ![4, 1, 3, 2], ![2, 4, 4, 1], ![1, 2, 1, 4]] m w
  manRank_injective := by decide
  womanRank_injective := by decide

/-- The example that requires ten iterations.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 13. -/
def exampleTen : MarriageProblem (Fin 4) (Fin 4) where
  manRank := ![![1, 2, 3, 4], ![1, 2, 3, 4], ![3, 1, 2, 4], ![2, 3, 1, 4]]
  womanRank w m := ![![3, 2, 1, 3], ![4, 3, 2, 4], ![1, 4, 3, 2], ![2, 1, 4, 1]] m w
  manRank_injective := by decide
  womanRank_injective := by decide

/-- Of the six sets of marriages in Example 1, exactly three are stable: the first choice
of every man, the second choice of everybody, and the first choice of every woman. -/
theorem example1_isStable_iff (σ : Fin 3 ≃ Fin 3) :
    example1.IsStable σ ↔ ⇑σ = ![0, 1, 2] ∨ ⇑σ = ![1, 2, 0] ∨ ⇑σ = ![2, 0, 1] := by
  unfold MarriageProblem.IsStable
  revert σ
  decide +kernel

/-- Example 2 has exactly one stable set of marriages, the circled one. -/
theorem example2_isStable_iff (σ : Fin 4 ≃ Fin 4) :
    example2.IsStable σ ↔ ⇑σ = ![2, 3, 0, 1] := by
  unfold MarriageProblem.IsStable
  revert σ
  decide +kernel

/-- In Example 2 nobody gets their first choice in a stable set of marriages. -/
theorem example2_no_first_choice {σ : Fin 4 ≃ Fin 4} (h : example2.IsStable σ) :
    (∀ m, example2.manRank m (σ m) ≠ 1) ∧ ∀ w, example2.womanRank w (σ.symm w) ≠ 1 := by
  revert σ
  unfold MarriageProblem.IsStable
  decide +kernel

/-- Example 3, the problem of the roommates. Boys `0`, `1` and `2` rank `1`, `2` and `0` first,
and all three rank boy `3` last. Then every way `f` of forming pairs leaves two boys who are not
roommates and prefer each other to their roommates.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), Example 3. -/
theorem example3_no_stable_pairing (rank : Fin 4 → Fin 4 → ℕ)
    (h0 : rank 0 1 < rank 0 2 ∧ rank 0 2 < rank 0 3)
    (h1 : rank 1 2 < rank 1 0 ∧ rank 1 0 < rank 1 3)
    (h2 : rank 2 0 < rank 2 1 ∧ rank 2 1 < rank 2 3)
    (f : Fin 4 → Fin 4) (hf : ∀ i, f (f i) = i) (hne : ∀ i, f i ≠ i) :
    ∃ i j, i ≠ j ∧ f i ≠ j ∧ rank i j < rank i (f i) ∧ rank j i < rank j (f j) := by
  have key : f 3 = 0 ∧ f 0 = 3 ∧ f 2 = 1 ∨ f 3 = 1 ∧ f 1 = 3 ∧ f 0 = 2 ∨
      f 3 = 2 ∧ f 2 = 3 ∧ f 1 = 0 := by
    revert f
    decide +kernel
  rcases key with ⟨-, h, h'⟩ | ⟨-, h, h'⟩ | ⟨-, h, h'⟩
  · exact ⟨0, 2, by decide, by simp [h], by rw [h]; exact h0.2, by rw [h']; exact h2.1⟩
  · exact ⟨1, 0, by decide, by simp [h], by rw [h]; exact h1.2, by rw [h']; exact h0.1⟩
  · exact ⟨2, 1, by decide, by simp [h], by rw [h]; exact h2.2, by rw [h']; exact h1.1⟩

/-- The rejections in `exampleTen` after eight and after nine stages. -/
theorem exampleTen_rejections :
    exampleTen.toAdmissions.rejections 8 = ![{0, 1}, {0, 1}, {1, 2}, {0, 2}] ∧
      exampleTen.toAdmissions.rejections 9 = ![{0, 1}, {0, 1, 2}, {1, 2}, {0, 2}] := by
  have h0 : exampleTen.toAdmissions.rejections 0 = ![∅, ∅, ∅, ∅] := by decide +kernel
  have h1 : exampleTen.toAdmissions.rejections 1 = ![∅, {0}, ∅, ∅] := by
    rw [AdmissionsProblem.rejections_succ, h0]; decide +kernel
  have h2 : exampleTen.toAdmissions.rejections 2 = ![∅, {0}, {1}, ∅] := by
    rw [AdmissionsProblem.rejections_succ, h1]; decide +kernel
  have h3 : exampleTen.toAdmissions.rejections 3 = ![∅, {0}, {1}, {2}] := by
    rw [AdmissionsProblem.rejections_succ, h2]; decide +kernel
  have h4 : exampleTen.toAdmissions.rejections 4 = ![{0}, {0}, {1}, {2}] := by
    rw [AdmissionsProblem.rejections_succ, h3]; decide +kernel
  have h5 : exampleTen.toAdmissions.rejections 5 = ![{0}, {0, 1}, {1}, {2}] := by
    rw [AdmissionsProblem.rejections_succ, h4]; decide +kernel
  have h6 : exampleTen.toAdmissions.rejections 6 = ![{0}, {0, 1}, {1, 2}, {2}] := by
    rw [AdmissionsProblem.rejections_succ, h5]; decide +kernel
  have h7 : exampleTen.toAdmissions.rejections 7 = ![{0}, {0, 1}, {1, 2}, {0, 2}] := by
    rw [AdmissionsProblem.rejections_succ, h6]; decide +kernel
  have h8 : exampleTen.toAdmissions.rejections 8 = ![{0, 1}, {0, 1}, {1, 2}, {0, 2}] := by
    rw [AdmissionsProblem.rejections_succ, h7]; decide +kernel
  exact ⟨h8, by rw [AdmissionsProblem.rejections_succ, h8]; decide +kernel⟩

/-- The procedure takes exactly ten stages in `exampleTen`. At stage nine woman `3` has no proposal
yet, and at stage ten every woman has one. Since `4 ^ 2 - 2 * 4 + 2 = 10`, the bound in the proof
of Theorem 1 is attained.

Reference: Gale & Shapley, *College Admissions and the Stability of Marriage* (1962), p. 13. -/
theorem exampleTen_stages :
    (∀ m, ¬ exampleTen.toAdmissions.Applies (exampleTen.toAdmissions.rejections 8) m 3) ∧
      ∀ w, ∃ m, exampleTen.toAdmissions.Applies (exampleTen.toAdmissions.rejections 9) m w := by
  rw [exampleTen_rejections.1, exampleTen_rejections.2]
  decide +kernel

/-! ### The printed definition of instability -/

/-- One college with one place and two applicants. The college prefers applicant `1`. -/
def onePlace : AdmissionsProblem (Fin 2) (Fin 1) where
  quota := ![1]
  applicantList := ![{0}, {0}]
  collegeList := ![{0, 1}]
  applicantRank := ![![1], ![1]]
  collegeRank := ![![2, 1]]
  applicantRank_injOn := by unfold Set.InjOn; decide
  collegeRank_injOn := by unfold Set.InjOn; decide

/-- In `onePlace`, admit applicant `0` and leave applicant `1` out. The printed definition does not
call this unstable, because applicant `1` is assigned to no college. Applicant `0` is strictly
better off than under the deferred acceptance procedure. So Theorem 2 needs a definition of
stability that covers unassigned applicants. -/
theorem theorem2_as_printed_false :
    onePlace.IsAssignment ![some 0, none] ∧ ¬ onePlace.IsUnstableAsPrinted ![some 0, none] ∧
      onePlace.outcomeRank 0 (some 0) <
        onePlace.outcomeRank 0 (onePlace.deferredAcceptance 0) := by
  refine ⟨⟨by decide, by decide, by decide⟩,
    by unfold AdmissionsProblem.IsUnstableAsPrinted; decide, ?_⟩
  have h1 : onePlace.rejections 1 = ![{0}, ∅] := by decide +kernel
  have h2 : onePlace.rejections (1 + 1) = onePlace.rejections 1 := by
    rw [AdmissionsProblem.rejections_succ, h1]; decide +kernel
  have h : onePlace.deferredAcceptance 0 = none := by
    rw [AdmissionsProblem.deferredAcceptance_eq_none_iff h2, h1]
    decide +kernel
  rw [h]
  decide

/-! ### The theorems applied to concrete problems -/

/-- The procedure in `sample` gives `sampleBest`. College `0` rejects applicant `3` at the first
stage, and there are no further rejections. -/
theorem sample_deferredAcceptance : sample.deferredAcceptance = sampleBest := by
  have h1 : sample.rejections 1 = ![∅, ∅, ∅, {0}] := by decide +kernel
  have h2 : sample.rejections (1 + 1) = sample.rejections 1 := by
    rw [AdmissionsProblem.rejections_succ, h1]; decide +kernel
  funext i
  fin_cases i
  · exact (AdmissionsProblem.deferredAcceptance_eq_some_iff h2).2 (by rw [h1]; decide +kernel)
  · exact (AdmissionsProblem.deferredAcceptance_eq_some_iff h2).2 (by rw [h1]; decide +kernel)
  · exact (AdmissionsProblem.deferredAcceptance_eq_some_iff h2).2 (by rw [h1]; decide +kernel)
  · exact (AdmissionsProblem.deferredAcceptance_eq_none_iff h2).2 (by rw [h1]; decide +kernel)

/-- Theorem 2 applied to `sample`: `sampleBest` is optimal. The assignment `sampleOther` is also
stable, and applicant `0` is strictly worse off in it. -/
theorem theorem2_sample :
    sample.IsOptimal sampleBest ∧ sample.IsStable sampleOther ∧
      sample.outcomeRank 0 (sampleBest 0) < sample.outcomeRank 0 (sampleOther 0) :=
  ⟨sample_deferredAcceptance ▸ sample.theorem2,
    ⟨⟨by decide, by decide, by decide⟩, by unfold AdmissionsProblem.Blocks; decide⟩, by decide⟩

/-- Theorem 1 applied to Example 1. The stable set that it provides is one of the three found
in the paper. -/
theorem theorem1_example1 : ∃ σ : Fin 3 ≃ Fin 3, example1.IsStable σ ∧
    (⇑σ = ![0, 1, 2] ∨ ⇑σ = ![1, 2, 0] ∨ ⇑σ = ![2, 0, 1]) := by
  obtain ⟨σ, hσ⟩ := example1.theorem1 rfl
  exact ⟨σ, hσ, (example1_isStable_iff σ).1 hσ⟩

end

end GS62
