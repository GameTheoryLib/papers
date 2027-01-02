import GameTheoryLib.NormalForm.TwoPlayer
import GameTheoryLib.MathlibExtras.Mixture
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

/-!
# The bargaining problem

A formalization of J. F. Nash, *The Bargaining Problem*, Econometrica 18(2), 1950, 155-162.

The paper represents a two-person bargaining situation by the compact convex set of utility
pairs that the two bargainers can reach, with the utility of no cooperation set to zero. It
asks that the solution point satisfy assumptions (6), (7) and (8), and shows that the solution
is then the point of the first quadrant where the product of the two utilities is largest.

* Part 1 treats the utility theory of one individual, assumptions (1)-(5).
* Part 2 defines bargaining problems, assumptions (6)-(8) and the maximizer of the product, and
  instantiates them with the barter between Bill and Jack.
* Part 3 proves the main theorem, its converse, and the role of the choice of utility scales.
* Part 4 treats the examples: the barter between Bill and Jack, and bargaining with money.

Two-person games come from `GameTheoryLib.TwoPlayerGame`, and lotteries over the deals of
such a game from Mathlib's `Convexity.StdSimplex`. The library has no bargaining model, so the
structure `Problem` is new.
-/

open Set Filter Topology Convexity GameTheoryLib

namespace Nas50b

/-! ## Part 1: utility theory of one individual -/

section Utility

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The probability combination `pA + (1 - p)B` of two anticipations. -/
def combo (p : ℝ) (A B : E) : E := p • A + (1 - p) • B

/-- `A` is better than `B`, where `R A B` reads "`A` is at least as desirable as `B`". -/
def Better (R : E → E → Prop) (A B : E) : Prop := R A B ∧ ¬ R B A

/-- `A` and `B` are equally desirable. -/
def Equal (R : E → E → Prop) (A B : E) : Prop := R A B ∧ R B A

/-- Assumptions (1), (2), (3) and (5) on the preference `R` of one individual over a set `K` of
anticipations. Transitivity of `R` contains the transitivity of "better" in (2) and the rule in
(5) that equally desirable anticipations can replace each other in any comparison. -/
structure PreferenceAssumptions (K : Set E) (R : E → E → Prop) : Prop where
  /-- Assumption (1): any two anticipations can be compared. -/
  total : ∀ A ∈ K, ∀ B ∈ K, R A B ∨ R B A
  /-- Assumption (2), and the last sentence of (5). -/
  trans : ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, R A B → R B C → R A C
  /-- Assumption (3): mixing equally desirable anticipations changes nothing. -/
  mix_equal : ∀ A ∈ K, ∀ B ∈ K, ∀ p ∈ Icc (0 : ℝ) 1, Equal R A B →
    Equal R (combo p A B) A ∧ Equal R (combo p A B) B
  /-- Assumption (5): equally desirable anticipations can replace each other in a mixture. -/
  subst : ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, ∀ p ∈ Icc (0 : ℝ) 1, Equal R A B →
    Equal R (combo p A C) (combo p B C)

/-- Assumption (4) as printed: if `A` is better than `B` and `B` better than `C`, some
combination of `A` and `C` is just as desirable as `C`. -/
def ContinuityPrinted (K : Set E) (R : E → E → Prop) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, Better R A B → Better R B C →
    ∃ p ∈ Icc (0 : ℝ) 1, Equal R (combo p A C) C

/-- Assumption (4) with the misprint corrected: the combination is just as desirable as `B`. -/
def Continuity (K : Set E) (R : E → E → Prop) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, Better R A B → Better R B C →
    ∃ p ∈ Icc (0 : ℝ) 1, Equal R (combo p A C) B

/-- The strict form of (5), which the paper does not state: replacing `B` by a better `A` in a
mixture, with positive probability, makes the mixture better. -/
def StrictSubstitution (K : Set E) (R : E → E → Prop) : Prop :=
  ∀ A ∈ K, ∀ B ∈ K, ∀ C ∈ K, ∀ p ∈ Ioc (0 : ℝ) 1, Better R A B →
    Better R (combo p A C) (combo p B C)

/-- `u` is a utility function for the preference `R` on `K`: it has properties (a) and (b). -/
structure IsUtility (K : Set E) (R : E → E → Prop) (u : E → ℝ) : Prop where
  /-- Property (a): larger utility means more desirable. -/
  lt_iff : ∀ A ∈ K, ∀ B ∈ K, u B < u A ↔ Better R A B
  /-- Property (b): utility is linear in probabilities. -/
  linear : ∀ A ∈ K, ∀ B ∈ K, ∀ p ∈ Icc (0 : ℝ) 1, u (combo p A B) = p * u A + (1 - p) * u B

/-- The graph of a situation: the utility pairs of all available anticipations. -/
def utilityGraph (K : Set E) (u₁ u₂ : E → ℝ) : Set (ℝ × ℝ) := (fun A => (u₁ A, u₂ A)) '' K

/-! ### What assumptions (1)-(5) give -/

variable {K : Set E} {R : E → E → Prop} {u v : E → ℝ}

theorem combo_mem (hK : Convex ℝ K) {A B : E} (hA : A ∈ K) (hB : B ∈ K) {p : ℝ}
    (hp : p ∈ Icc (0 : ℝ) 1) : combo p A B ∈ K :=
  hK hA hB hp.1 (by linarith [hp.2]) (by ring)

/-- As printed, assumption (4) asks for nothing: probability `0` of `A` always works. -/
theorem continuityPrinted_of_total (h : ∀ A ∈ K, ∀ B ∈ K, R A B ∨ R B A) :
    ContinuityPrinted K R := by
  intro A _ B _ C hC _ _
  have : R C C := (h C hC C hC).elim id id
  exact ⟨0, by simp, by simpa [combo, Equal] using this⟩

/-- Lotteries over three outcomes: `(x, y)` gives the first with probability `x`, the second
with probability `y` and the third with the remaining probability. -/
def threeOutcomes : Set (ℝ × ℝ) := {A | 0 ≤ A.1 ∧ 0 ≤ A.2 ∧ A.1 + A.2 ≤ 1}

/-- The individual looks first at the probability of the first outcome, and at the probability
of the second only to break ties. -/
def Lexicographic (A B : ℝ × ℝ) : Prop := B.1 < A.1 ∨ B.1 = A.1 ∧ B.2 ≤ A.2

theorem better_lexicographic {A B : ℝ × ℝ} :
    Better Lexicographic A B ↔ B.1 < A.1 ∨ B.1 = A.1 ∧ B.2 < A.2 := by
  unfold Better Lexicographic
  constructor
  · rintro ⟨h | ⟨h, h'⟩, hn⟩
    · exact .inl h
    · exact .inr ⟨h, lt_of_not_ge fun hh => hn (.inr ⟨h.symm, hh⟩)⟩
  · rintro (h | ⟨h, h'⟩)
    · exact ⟨.inl h, by rintro (h' | ⟨h', -⟩) <;> linarith⟩
    · exact ⟨.inr ⟨h, h'.le⟩, by rintro (h' | ⟨-, h'⟩) <;> linarith⟩

theorem equal_lexicographic {A B : ℝ × ℝ} : Equal Lexicographic A B ↔ A = B := by
  unfold Equal Lexicographic
  constructor
  · rintro ⟨h | ⟨h₁, h₂⟩, h' | ⟨h₁', h₂'⟩⟩
    · linarith
    · linarith
    · linarith
    · exact Prod.ext h₁' (le_antisymm h₂' h₂)
  · rintro rfl; simp

/-- **Assumptions (1)-(5) as printed do not give a utility function.** The lexicographic
preference satisfies all of them, even with the strict form of (5), and has no utility
function. -/
theorem printed_not_sufficient :
    PreferenceAssumptions threeOutcomes Lexicographic ∧
      ContinuityPrinted threeOutcomes Lexicographic ∧
      StrictSubstitution threeOutcomes Lexicographic ∧
      ¬ ∃ u, IsUtility threeOutcomes Lexicographic u := by
  have htot : ∀ A ∈ threeOutcomes, ∀ B ∈ threeOutcomes, Lexicographic A B ∨ Lexicographic B A := by
    intro A _ B _
    unfold Lexicographic
    rcases lt_trichotomy A.1 B.1 with h | h | h
    · exact .inr (.inl h)
    · rcases le_total A.2 B.2 with h' | h'
      · exact .inr (.inr ⟨h, h'⟩)
      · exact .inl (.inr ⟨h.symm, h'⟩)
    · exact .inl (.inl h)
  refine ⟨⟨htot, ?_, ?_, ?_⟩, continuityPrinted_of_total htot, ?_, ?_⟩
  · rintro A - B - C - (h | ⟨h, h'⟩) (k | ⟨k, k'⟩)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inl (by linarith)
    · exact .inr ⟨by linarith, by linarith⟩
  · intro A _ B _ p _ h
    obtain rfl := equal_lexicographic.mp h
    have : combo p A A = A := by unfold combo; module
    rw [this]
    exact ⟨h, h⟩
  · intro A _ B _ C _ p _ h
    obtain rfl := equal_lexicographic.mp h
    exact equal_lexicographic.mpr rfl
  · intro A _ B _ C _ p hp h
    rw [better_lexicographic] at h ⊢
    simp only [combo, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    rcases h with h | ⟨h, h'⟩
    · exact .inl (by linarith [mul_lt_mul_of_pos_left h hp.1])
    · exact .inr ⟨by rw [h], by linarith [mul_lt_mul_of_pos_left h' hp.1]⟩
  · rintro ⟨u, hu⟩
    have mA : ((1, 0) : ℝ × ℝ) ∈ threeOutcomes := by norm_num [threeOutcomes]
    have mB : ((0, 1) : ℝ × ℝ) ∈ threeOutcomes := by norm_num [threeOutcomes]
    have mC : ((0, 0) : ℝ × ℝ) ∈ threeOutcomes := by norm_num [threeOutcomes]
    have hBC := (hu.lt_iff _ mB _ mC).mpr (better_lexicographic.mpr (.inr ⟨rfl, one_pos⟩))
    have hAB := (hu.lt_iff _ mA _ mB).mpr (better_lexicographic.mpr (.inl one_pos))
    -- a small enough chance of the first outcome is worth less than the second outcome
    set p := (u (0, 1) - u (0, 0)) / (u (1, 0) - u (0, 0)) with hp
    have hd : 0 < u (1, 0) - u (0, 0) := by linarith
    have hp0 : 0 < p := div_pos (by linarith) hd
    have hp1 : p ≤ 1 := (div_le_one hd).mpr (by linarith)
    have hl := hu.linear _ mA _ mC p ⟨hp0.le, hp1⟩
    have he : p * (u (1, 0) - u (0, 0)) = u (0, 1) - u (0, 0) := div_mul_cancel₀ _ hd.ne'
    have hc : combo p ((1, 0) : ℝ × ℝ) (0, 0) = (p, 0) := by simp [combo]
    rw [hc] at hl
    have := (hu.lt_iff (p, 0) ⟨hp0.le, le_rfl, by simpa using hp1⟩ _ mB).mpr
      (better_lexicographic.mpr (.inl hp0))
    linarith

/-- An individual who faces lotteries over a good and a bad outcome, described by the
probability of the good one, and values only certainty of the good outcome. -/
def OnlyCertainty (A B : ℝ) : Prop := B = 1 → A = 1

/-- **Correcting the misprint in (4) is not enough.** The preference that values only certainty
satisfies (1), (2), (3), (5) and the corrected (4), and has no utility function. -/
theorem corrected_not_sufficient :
    PreferenceAssumptions (Icc (0 : ℝ) 1) OnlyCertainty ∧
      Continuity (Icc (0 : ℝ) 1) OnlyCertainty ∧
      ¬ ∃ u, IsUtility (Icc (0 : ℝ) 1) OnlyCertainty u := by
  have hone : ∀ A ∈ Icc (0 : ℝ) 1, ∀ C ∈ Icc (0 : ℝ) 1, ∀ p ∈ Icc (0 : ℝ) 1,
      (combo p A C = 1 ↔ (p = 0 ∨ A = 1) ∧ (p = 1 ∨ C = 1)) := by
    intro A hA C hC p hp
    simp only [combo, smul_eq_mul]
    constructor
    · intro h
      have h₁ : 0 ≤ p * (1 - A) := mul_nonneg hp.1 (by linarith [hA.2])
      have h₂ : 0 ≤ (1 - p) * (1 - C) := mul_nonneg (by linarith [hp.2]) (by linarith [hC.2])
      have e₁ : p * (1 - A) = 0 := by linarith
      have e₂ : (1 - p) * (1 - C) = 0 := by linarith
      rcases mul_eq_zero.mp e₁ with h | h <;> rcases mul_eq_zero.mp e₂ with h' | h' <;>
        constructor <;> first | (left; linarith) | (right; linarith)
    · rintro ⟨rfl | rfl, h | rfl⟩
      · norm_num at h
      · ring
      · rw [h]; ring
      · ring
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · intro A _ B _
    unfold OnlyCertainty
    tauto
  · intro A _ B _ C _ h h' hC
    exact h (h' hC)
  · intro A hA B hB p hp ⟨h, h'⟩
    unfold Equal OnlyCertainty at *
    rw [hone A hA B hB p hp]
    have : ¬ (p = 0 ∧ p = 1) := by rintro ⟨rfl, h⟩; norm_num at h
    tauto
  · intro A hA B hB C hC p hp ⟨h, h'⟩
    unfold Equal OnlyCertainty at *
    rw [hone A hA C hC p hp, hone B hB C hC p hp]
    tauto
  · rintro A - B - C - ⟨-, h⟩ ⟨-, h'⟩
    unfold OnlyCertainty at h h'
    tauto
  · rintro ⟨u, hu⟩
    have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have m1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have mh : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have h₁ := (hu.lt_iff 1 m1 0 m0).mpr ⟨fun _ => rfl, fun h => by simpa using h rfl⟩
    have h₂ : ¬ u 0 < u (1 / 2) := fun h =>
      ((hu.lt_iff _ mh _ m0).mp h).2 fun h => by norm_num at h
    have h₃ := hu.linear 1 m1 0 m0 (1 / 2) mh
    have e : combo (1 / 2 : ℝ) (1 : ℝ) 0 = 1 / 2 := by simp [combo]
    rw [e] at h₃
    linarith

/-! #### The repaired statement -/

section Existence

variable (hK : Convex ℝ K) (h : PreferenceAssumptions K R) (h4 : Continuity K R)
  (h5 : StrictSubstitution K R)

include h in
private theorem better_of_not {A B : E} (hA : A ∈ K) (hB : B ∈ K) (hn : ¬ R B A) :
    Better R A B := ⟨(h.total A hA B hB).resolve_right hn, hn⟩

include h in
private theorem refl' {A : E} (hA : A ∈ K) : R A A := (h.total A hA A hA).elim id id

include h in
private theorem Equal.trans' {A B C : E} (hA : A ∈ K) (hB : B ∈ K) (hC : C ∈ K)
    (h₁ : Equal R A B) (h₂ : Equal R B C) : Equal R A C :=
  ⟨h.trans A hA B hB C hC h₁.1 h₂.1, h.trans C hC B hB A hA h₂.2 h₁.2⟩

include h in
private theorem Better.congr {A A' B B' : E} (hA : A ∈ K) (hA' : A' ∈ K) (hB : B ∈ K)
    (hB' : B' ∈ K) (e₁ : Equal R A A') (e₂ : Equal R B B') (hb : Better R A B) :
    Better R A' B' :=
  ⟨h.trans _ hA' _ hA _ hB' e₁.2 (h.trans _ hA _ hB _ hB' hb.1 e₂.1),
    fun hr => hb.2 (h.trans _ hB _ hB' _ hA e₂.1 (h.trans _ hB' _ hA' _ hA hr e₁.2))⟩

private theorem combo_self (p : ℝ) (A : E) : combo p A A = A := by unfold combo; module

private theorem combo_comm (p : ℝ) (A B : E) : combo (1 - p) A B = combo p B A := by
  unfold combo; module

include hK h5 in
/-- A larger chance of the better anticipation is better. -/
private theorem combo_mono {A C : E} (hA : A ∈ K) (hC : C ∈ K) (hAC : Better R A C) {p q : ℝ}
    (hq : 0 ≤ q) (hqp : q < p) (hp : p ≤ 1) : Better R (combo p A C) (combo q A C) := by
  have p0 : 0 < p := hq.trans_lt hqp
  have hX := combo_mem hK hA hC ⟨p0.le, hp⟩
  have h₁ : Better R (combo p A C) C := by
    simpa only [combo_self] using h5 A hA C hC C hC p ⟨p0, hp⟩ hAC
  have hs : q / p < 1 := (div_lt_one p0).mpr hqp
  have h₂ := h5 _ hX C hC _ hX (1 - q / p) ⟨by linarith, by linarith [div_nonneg hq p0.le]⟩ h₁
  rw [combo_self, combo_comm] at h₂
  have e : combo (q / p) (combo p A C) C = combo q A C := by
    have : q / p * p = q := div_mul_cancel₀ _ p0.ne'
    unfold combo
    calc _ = (q / p * p) • A + (1 - q / p * p) • C := by module
      _ = _ := by rw [this]
  rwa [e] at h₂

/-- `B` is as desirable as the combination of `a` and `c` with probability `l` of `a`. -/
private def Level (R : E → E → Prop) (a c B : E) (l : ℝ) : Prop :=
  l ∈ Icc (0 : ℝ) 1 ∧ Equal R B (combo l a c)

include h4 in
private theorem exists_level {a c B : E} (ha : a ∈ K) (hc : c ∈ K) (hB : B ∈ K)
    (h₁ : R a B) (h₂ : R B c) : ∃ l, Level R a c B l := by
  by_cases e₁ : R B a
  · have e : combo 1 a c = a := by simp [combo]
    exact ⟨1, by simp, by rw [e]; exact ⟨e₁, h₁⟩⟩
  by_cases e₂ : R c B
  · have e : combo 0 a c = c := by simp [combo]
    exact ⟨0, by simp, by rw [e]; exact ⟨h₂, e₂⟩⟩
  obtain ⟨p, hp, he⟩ := h4 a ha B hB c hc ⟨h₁, e₁⟩ ⟨h₂, e₂⟩
  exact ⟨p, hp, he.2, he.1⟩

include hK h h5 in
private theorem level_lt_iff {a c B B' : E} (ha : a ∈ K) (hc : c ∈ K) (hac : Better R a c)
    (hB : B ∈ K) (hB' : B' ∈ K) {l l' : ℝ} (hl : Level R a c B l) (hl' : Level R a c B' l') :
    l' < l ↔ Better R B B' := by
  have hm := combo_mem hK ha hc hl.1
  have hm' := combo_mem hK ha hc hl'.1
  have key : ∀ {X Y : E} {s t : ℝ}, X ∈ K → Y ∈ K → Level R a c X s → Level R a c Y t → t < s →
      Better R X Y := fun hX hY hs ht hlt =>
    Better.congr h (combo_mem hK ha hc hs.1) hX (combo_mem hK ha hc ht.1) hY
      ⟨hs.2.2, hs.2.1⟩ ⟨ht.2.2, ht.2.1⟩ (combo_mono hK h5 ha hc hac ht.1.1 hlt hs.1.2)
  refine ⟨key hB hB' hl hl', fun hb => lt_of_not_ge fun hle => ?_⟩
  rcases hle.lt_or_eq with hlt | rfl
  · exact hb.2 (key hB' hB hl' hl hlt).1
  · exact hb.2 (h.trans _ hB' _ hm _ hB hl'.2.1 hl.2.2)

include hK h in
private theorem level_combo {a c B B' : E} (ha : a ∈ K) (hc : c ∈ K) (hB : B ∈ K) (hB' : B' ∈ K)
    {l l' p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hl : Level R a c B l) (hl' : Level R a c B' l') :
    Level R a c (combo p B B') (p * l + (1 - p) * l') := by
  have hp' : 1 - p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hm := combo_mem hK ha hc hl.1
  have hm' := combo_mem hK ha hc hl'.1
  refine ⟨convex_Icc (0 : ℝ) 1 hl.1 hl'.1 hp.1 hp'.1 (by ring), ?_⟩
  have e₁ := h.subst B hB _ hm B' hB' p hp hl.2
  have e₂ := h.subst B' hB' _ hm' _ hm (1 - p) hp' hl'.2
  rw [combo_comm, combo_comm] at e₂
  have e : combo p (combo l a c) (combo l' a c) = combo (p * l + (1 - p) * l') a c := by
    unfold combo; module
  rw [← e]
  exact Equal.trans' h (combo_mem hK hB hB' hp) (combo_mem hK hm hB' hp)
    (combo_mem hK hm hm' hp) e₁ e₂

include h in
/-- Finitely many comparisons: some anticipation is at least as good as two given ones. -/
private theorem exists_upper {A B : E} (hA : A ∈ K) (hB : B ∈ K) :
    ∃ a ∈ K, R a A ∧ R a B := by
  rcases h.total A hA B hB with hr | hr
  · exact ⟨A, hA, refl' h hA, hr⟩
  · exact ⟨B, hB, hr, refl' h hB⟩

include h in
private theorem exists_lower {A B : E} (hA : A ∈ K) (hB : B ∈ K) :
    ∃ a ∈ K, R A a ∧ R B a := by
  rcases h.total A hA B hB with hr | hr
  · exact ⟨B, hB, hr, refl' h hB⟩
  · exact ⟨A, hA, refl' h hA, hr⟩

/-- `t` is the utility of `B` in the scale where `A₀` has utility `1` and `C₀` utility `0`,
measured with the reference pair `a`, `c`. -/
private def Measures (R : E → E → Prop) (A₀ C₀ a c B : E) (t : ℝ) : Prop :=
  ∃ lA lC lB, Level R a c A₀ lA ∧ Level R a c C₀ lC ∧ Level R a c B lB ∧
    t = (lB - lC) / (lA - lC)

include hK h h4 h5 in
/-- The measured utility does not depend on the reference pair. -/
private theorem measures_unique {A₀ C₀ : E} (hA₀ : A₀ ∈ K) (hC₀ : C₀ ∈ K)
    (h₀ : Better R A₀ C₀) {a c a' c' B : E} (ha : a ∈ K) (hc : c ∈ K) (ha' : a' ∈ K)
    (hc' : c' ∈ K) (hB : B ∈ K) (hac : Better R a c) (hac' : Better R a' c') {t t' : ℝ}
    (ht : Measures R A₀ C₀ a c B t) (ht' : Measures R A₀ C₀ a' c' B t') : t = t' := by
  -- compare both pairs with a pair that encloses them
  obtain ⟨a₁, ha₁, r₁, r₂⟩ := exists_upper h ha ha'
  obtain ⟨c₁, hc₁, s₁, s₂⟩ := exists_lower h hc hc'
  have hb₁ : Better R a₁ c₁ :=
    ⟨h.trans _ ha₁ _ ha _ hc₁ r₁ (h.trans _ ha _ hc _ hc₁ hac.1 s₁), fun hr =>
      hac.2 (h.trans _ hc _ hc₁ _ ha s₁ (h.trans _ hc₁ _ ha₁ _ ha hr r₁))⟩
  obtain ⟨m, hm⟩ : ∃ m, Measures R A₀ C₀ a₁ c₁ B m := by
    have hin : ∀ {X : E} {l : ℝ}, X ∈ K → Level R a c X l → ∃ l', Level R a₁ c₁ X l' := by
      intro X l hX hl
      obtain ⟨la, hla⟩ := exists_level h4 ha₁ hc₁ ha r₁ (h.trans _ ha _ hc _ hc₁ hac.1 s₁)
      obtain ⟨lc, hlc⟩ := exists_level h4 ha₁ hc₁ hc (h.trans _ ha₁ _ ha _ hc r₁ hac.1) s₁
      have hk := level_combo hK h ha₁ hc₁ ha hc hl.1 hla hlc
      exact ⟨_, hk.1, Equal.trans' h hX (combo_mem hK ha hc hl.1)
        (combo_mem hK ha₁ hc₁ hk.1) hl.2 hk.2⟩
    obtain ⟨lA, lC, lB, hA, hC, hB', -⟩ := ht
    obtain ⟨x, hx⟩ := hin hA₀ hA
    obtain ⟨y, hy⟩ := hin hC₀ hC
    obtain ⟨z, hz⟩ := hin hB hB'
    exact ⟨_, x, y, z, hx, hy, hz, rfl⟩
  have key : ∀ {a c : E} {t : ℝ}, a ∈ K → c ∈ K → Better R a c → R a₁ a → R c c₁ →
      Measures R A₀ C₀ a c B t → t = m := by
    rintro a c t ha hc hac r s ⟨lA, lC, lB, hA, hC, hB', rfl⟩
    obtain ⟨x, y, z, hx, hy, hz, rfl⟩ := hm
    obtain ⟨la, hla⟩ := exists_level h4 ha₁ hc₁ ha r (h.trans _ ha _ hc _ hc₁ hac.1 s)
    obtain ⟨lc, hlc⟩ := exists_level h4 ha₁ hc₁ hc (h.trans _ ha₁ _ ha _ hc r hac.1) s
    have tr : ∀ {X : E} {l l' : ℝ}, X ∈ K → Level R a c X l → Level R a₁ c₁ X l' →
        l' = l * la + (1 - l) * lc := by
      intro X l l' hX hl hl'
      have hk := level_combo hK h ha₁ hc₁ ha hc hl.1 hla hlc
      have hk' : Level R a₁ c₁ X (l * la + (1 - l) * lc) :=
        ⟨hk.1, Equal.trans' h hX (combo_mem hK ha hc hl.1) (combo_mem hK ha₁ hc₁ hk.1) hl.2 hk.2⟩
      refine le_antisymm (le_of_not_gt fun hlt => ?_) (le_of_not_gt fun hlt => ?_)
      · exact ((level_lt_iff hK h h5 ha₁ hc₁ hb₁ hX hX hl' hk').mp hlt).2 (refl' h hX)
      · exact ((level_lt_iff hK h h5 ha₁ hc₁ hb₁ hX hX hk' hl').mp hlt).2 (refl' h hX)
    have hlt := (level_lt_iff hK h h5 ha₁ hc₁ hb₁ ha hc hla hlc).mpr hac
    have hlt' := (level_lt_iff hK h h5 ha hc hac hA₀ hC₀ hA hC).mpr h₀
    rw [tr hA₀ hA hx, tr hC₀ hC hy, tr hB hB' hz]
    have n₁ : la - lc ≠ 0 := by linarith [hlt] |> fun h : 0 < la - lc => h.ne'
    have n₂ : lA - lC ≠ 0 := by linarith [hlt'] |> fun h : 0 < lA - lC => h.ne'
    have e₁ : lB * la + (1 - lB) * lc - (lC * la + (1 - lC) * lc) = (lB - lC) * (la - lc) := by ring
    have e₂ : lA * la + (1 - lA) * lc - (lC * la + (1 - lC) * lc) = (lA - lC) * (la - lc) := by ring
    rw [e₁, e₂, mul_div_mul_right _ _ n₁]
  rw [key ha hc hac r₁ s₁ ht, key ha' hc' hac' r₂ s₂ ht']

end Existence

/-- **The repaired utility theorem.** With the misprint in (4) corrected and the strict form of
(5) added, assumptions (1)-(5) give a utility function with properties (a) and (b). -/
theorem exists_isUtility (hK : Convex ℝ K) (h : PreferenceAssumptions K R)
    (h4 : Continuity K R) (h5 : StrictSubstitution K R) : ∃ u, IsUtility K R u := by
  by_cases hne : ∃ A₀ ∈ K, ∃ C₀ ∈ K, Better R A₀ C₀
  swap
  · push Not at hne
    exact ⟨fun _ => 0, fun A hA B hB => ⟨fun h => absurd h (lt_irrefl _),
      fun h => absurd h (hne A hA B hB)⟩, fun _ _ _ _ p _ => by ring⟩
  obtain ⟨A₀, hA₀, C₀, hC₀, h₀⟩ := hne
  -- a reference pair that encloses `A₀`, `C₀` and two more anticipations
  have enc : ∀ B ∈ K, ∀ B' ∈ K, ∃ a ∈ K, ∃ c ∈ K, Better R a c ∧ ∃ lA lC l l',
      Level R a c A₀ lA ∧ Level R a c C₀ lC ∧ Level R a c B l ∧ Level R a c B' l' := by
    intro B hB B' hB'
    obtain ⟨a₁, ha₁, r₁, r₂⟩ := exists_upper h hB hB'
    obtain ⟨a, ha, r₃, r₄⟩ := exists_upper h ha₁ hA₀
    obtain ⟨c₁, hc₁, s₁, s₂⟩ := exists_lower h hB hB'
    obtain ⟨c, hc, s₃, s₄⟩ := exists_lower h hc₁ hC₀
    have hac : Better R a c := ⟨h.trans _ ha _ hA₀ _ hc r₄ (h.trans _ hA₀ _ hC₀ _ hc h₀.1 s₄),
      fun hr => h₀.2 (h.trans _ hC₀ _ hc _ hA₀ s₄ (h.trans _ hc _ ha _ hA₀ hr r₄))⟩
    obtain ⟨lA, hlA⟩ := exists_level h4 ha hc hA₀ r₄ (h.trans _ hA₀ _ hC₀ _ hc h₀.1 s₄)
    obtain ⟨lC, hlC⟩ := exists_level h4 ha hc hC₀ (h.trans _ ha _ hA₀ _ hC₀ r₄ h₀.1) s₄
    obtain ⟨l, hl⟩ := exists_level h4 ha hc hB (h.trans _ ha _ ha₁ _ hB r₃ r₁)
      (h.trans _ hB _ hc₁ _ hc s₁ s₃)
    obtain ⟨l', hl'⟩ := exists_level h4 ha hc hB' (h.trans _ ha _ ha₁ _ hB' r₃ r₂)
      (h.trans _ hB' _ hc₁ _ hc s₂ s₃)
    exact ⟨a, ha, c, hc, hac, lA, lC, l, l', hlA, hlC, hl, hl'⟩
  have hex : ∀ B : E, ∃ t : ℝ, B ∈ K → ∃ a ∈ K, ∃ c ∈ K, Better R a c ∧
      Measures R A₀ C₀ a c B t := by
    intro B
    by_cases hB : B ∈ K
    · obtain ⟨a, ha, c, hc, hac, lA, lC, l, -, hlA, hlC, hl, -⟩ := enc B hB B hB
      exact ⟨_, fun _ => ⟨a, ha, c, hc, hac, lA, lC, l, hlA, hlC, hl, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hB⟩
  choose u hu using hex
  have hval : ∀ {a c B : E} {lA lC l : ℝ}, a ∈ K → c ∈ K → B ∈ K → Better R a c →
      Level R a c A₀ lA → Level R a c C₀ lC → Level R a c B l → u B = (l - lC) / (lA - lC) := by
    intro a c B lA lC l ha hc hB hac hlA hlC hl
    obtain ⟨a', ha', c', hc', hac', hm⟩ := hu B hB
    exact measures_unique hK h h4 h5 hA₀ hC₀ h₀ ha' hc' ha hc hB hac' hac hm
      ⟨lA, lC, l, hlA, hlC, hl, rfl⟩
  refine ⟨u, fun A hA B hB => ?_, fun A hA B hB p hp => ?_⟩
  · obtain ⟨a, ha, c, hc, hac, lA, lC, l, l', hlA, hlC, hl, hl'⟩ := enc A hA B hB
    have hd : 0 < lA - lC := sub_pos.mpr ((level_lt_iff hK h h5 ha hc hac hA₀ hC₀ hlA hlC).mpr h₀)
    rw [hval ha hc hA hac hlA hlC hl, hval ha hc hB hac hlA hlC hl', div_lt_div_iff_of_pos_right hd,
      sub_lt_sub_iff_right]
    exact level_lt_iff hK h h5 ha hc hac hA hB hl hl'
  · obtain ⟨a, ha, c, hc, hac, lA, lC, l, l', hlA, hlC, hl, hl'⟩ := enc A hA B hB
    rw [hval ha hc hA hac hlA hlC hl, hval ha hc hB hac hlA hlC hl',
      hval ha hc (combo_mem hK hA hB hp) hac hlA hlC (level_combo hK h ha hc hA hB hp hl hl')]
    ring

/-- If `u` is a utility function, so is `a u + b` for `a > 0`. -/
theorem IsUtility.affine (hu : IsUtility K R u) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    IsUtility K R fun A => a * u A + b where
  lt_iff A hA B hB := by
    rw [← hu.lt_iff A hA B hB, add_lt_add_iff_right, mul_lt_mul_iff_right₀ ha]
  linear A hA B hB p hp := by rw [hu.linear A hA B hB p hp]; ring

/-- Two utility functions of the same preference differ by a change of origin and scale. -/
theorem IsUtility.exists_affine (hK : Convex ℝ K) (hu : IsUtility K R u) (hv : IsUtility K R v) :
    ∃ a > (0 : ℝ), ∃ b : ℝ, ∀ A ∈ K, v A = a * u A + b := by
  have hlt : ∀ A ∈ K, ∀ B ∈ K, u B < u A ↔ v B < v A := fun A hA B hB =>
    (hu.lt_iff A hA B hB).trans (hv.lt_iff A hA B hB).symm
  by_cases hne : ∃ A ∈ K, ∃ C ∈ K, u C < u A
  swap
  · push Not at hne
    rcases K.eq_empty_or_nonempty with rfl | ⟨D, hD⟩
    · exact ⟨1, one_pos, 0, by simp⟩
    refine ⟨1, one_pos, v D - u D, fun A hA => ?_⟩
    have h₁ : u A = u D := le_antisymm (hne A hA D hD) (hne D hD A hA)
    have h₂ : v A = v D := le_antisymm
      (le_of_not_gt fun h => (hne A hA D hD).not_gt ((hlt A hA D hD).mpr h))
      (le_of_not_gt fun h => (hne D hD A hA).not_gt ((hlt D hD A hA).mpr h))
    rw [h₁, h₂]; ring
  obtain ⟨A, hA, C, hC, hAC⟩ := hne
  -- three ordered anticipations have the same utility ratios under `u` and `v`
  have key : ∀ X ∈ K, ∀ Y ∈ K, ∀ Z ∈ K, u Z ≤ u Y → u Y ≤ u X → u Z < u X →
      (v Y - v Z) * (u X - u Z) = (u Y - u Z) * (v X - v Z) := by
    intro X hX Y hY Z hZ h₁ h₂ h₃
    have hd : 0 < u X - u Z := sub_pos.mpr h₃
    set p := (u Y - u Z) / (u X - u Z) with hpdef
    have hp : p ∈ Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) hd.le, (div_le_one hd).mpr (by linarith)⟩
    have hpe : p * (u X - u Z) = u Y - u Z := div_mul_cancel₀ _ hd.ne'
    have hm := combo_mem hK hX hZ hp
    have e₁ : u (combo p X Z) = u Y := by rw [hu.linear X hX Z hZ p hp]; linarith
    have e₂ : v (combo p X Z) = v Y := le_antisymm
      (le_of_not_gt fun h => e₁.not_gt ((hlt _ hm Y hY).mpr h))
      (le_of_not_gt fun h => e₁.symm.not_gt ((hlt Y hY _ hm).mpr h))
    rw [hv.linear X hX Z hZ p hp] at e₂
    rw [← hpe, ← e₂]; ring
  have hd : 0 < u A - u C := sub_pos.mpr hAC
  have hd' : 0 < v A - v C := sub_pos.mpr ((hlt A hA C hC).mp hAC)
  refine ⟨(v A - v C) / (u A - u C), div_pos hd' hd,
    v C - (v A - v C) / (u A - u C) * u C, fun B hB => ?_⟩
  have h : (v B - v C) * (u A - u C) = (u B - u C) * (v A - v C) := by
    rcases le_total (u C) (u B) with h₁ | h₁
    · rcases le_total (u B) (u A) with h₂ | h₂
      · exact key A hA B hB C hC h₁ h₂ hAC
      · have := key B hB A hA C hC hAC.le h₂ (hAC.trans_le h₂)
        linarith
    · have := key A hA C hC B hB h₁ hAC.le (h₁.trans_lt hAC)
      linear_combination -this
  field_simp
  linear_combination h

/-- With the utility of no cooperation set to zero, a utility function is determined up to
multiplication by a positive number. -/
theorem IsUtility.exists_mul (hK : Convex ℝ K) (hu : IsUtility K R u) (hv : IsUtility K R v)
    {D : E} (hD : D ∈ K) (hu0 : u D = 0) (hv0 : v D = 0) :
    ∃ a > (0 : ℝ), ∀ A ∈ K, v A = a * u A := by
  obtain ⟨a, ha, b, h⟩ := hu.exists_affine hK hv
  have hb : b = 0 := by have := h D hD; rw [hu0, hv0] at this; linarith
  exact ⟨a, ha, fun A hA => by rw [h A hA, hb, add_zero]⟩

/-- The graph of a situation is convex, since mixtures of anticipations are anticipations. -/
theorem convex_utilityGraph {R₁ R₂ : E → E → Prop} {u₁ u₂ : E → ℝ} (hK : Convex ℝ K)
    (h₁ : IsUtility K R₁ u₁) (h₂ : IsUtility K R₂ u₂) : Convex ℝ (utilityGraph K u₁ u₂) := by
  rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ s t hs ht hst
  obtain rfl : t = 1 - s := by linarith
  have hp : s ∈ Icc (0 : ℝ) 1 := ⟨hs, by linarith⟩
  exact ⟨combo s A B, combo_mem hK hA hB hp, by
    simp [h₁.linear A hA B hB s hp, h₂.linear A hA B hB s hp]⟩

end Utility

/-! ## Part 2: bargaining problems and assumptions (6)-(8) -/

/-- A bargaining problem: the set of utility pairs the two individuals can reach together. It is
compact, convex, contains the origin (no cooperation), and offers both a possible gain. -/
structure Problem where
  /-- The set of reachable utility pairs. -/
  carrier : Set (ℝ × ℝ)
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  zero_mem : (0, 0) ∈ carrier
  gain : ∃ p ∈ carrier, 0 < p.1 ∧ 0 < p.2

/-- The same set of points after multiplying the two utility functions by `a` and `b`. -/
def rescale (a b : ℝ) (S : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := (fun p => (a * p.1, b * p.2)) '' S

/-- A set of utility pairs is its own mirror image in the line `u₁ = u₂`. -/
def Mirror (S : Set (ℝ × ℝ)) : Prop := ∀ p ∈ S, (p.2, p.1) ∈ S

/-- Assumption (6), with the requirement that the solution be a point of the set. -/
structure Efficient (c : Problem → ℝ × ℝ) : Prop where
  /-- The solution can be reached by an agreement. -/
  mem : ∀ S, c S ∈ S.carrier
  /-- Assumption (6): a point that another point beats for both individuals is not chosen. -/
  ne_of_lt : ∀ S : Problem, ∀ α ∈ S.carrier,
    (∃ β ∈ S.carrier, α.1 < β.1 ∧ α.2 < β.2) → α ≠ c S

/-- Assumption (7): if `T` contains `S` and `c(T)` is in `S`, then `c(T) = c(S)`. -/
def Independent (c : Problem → ℝ × ℝ) : Prop :=
  ∀ S T : Problem, S.carrier ⊆ T.carrier → c T ∈ S.carrier → c T = c S

/-- Assumption (8): if the utility functions `a u₁` and `b u₂` display `S` as symmetric, then
the solution is on the line `a u₁ = b u₂`. -/
def Symmetric (c : Problem → ℝ × ℝ) : Prop :=
  ∀ (S : Problem) (a b : ℝ), 0 < a → 0 < b → Mirror (rescale a b S.carrier) →
    a * (c S).1 = b * (c S).2

/-- Assumptions (6), (7) and (8) together. -/
structure NashAssumptions (c : Problem → ℝ × ℝ) : Prop where
  efficient : Efficient c
  independent : Independent c
  symmetric : Symmetric c

/-- `p` maximizes the product `u₁ u₂` over the points of `S` in the first quadrant. -/
structure IsNashPoint (S : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop where
  mem : p ∈ S
  nonneg₁ : 0 ≤ p.1
  nonneg₂ : 0 ≤ p.2
  max : ∀ q ∈ S, 0 ≤ q.1 → 0 ≤ q.2 → q.1 * q.2 ≤ p.1 * p.2

/-- The graph of a situation is determined up to changes of the two utility scales, once the
utility of the anticipation `D` of no cooperation is zero. -/
theorem utilityGraph_rescale {E : Type*} [AddCommGroup E] [Module ℝ E] {K : Set E}
    {R₁ R₂ : E → E → Prop} {u₁ u₂ v₁ v₂ : E → ℝ} (hK : Convex ℝ K)
    (hu₁ : IsUtility K R₁ u₁) (hu₂ : IsUtility K R₂ u₂) (hv₁ : IsUtility K R₁ v₁)
    (hv₂ : IsUtility K R₂ v₂) {D : E} (hD : D ∈ K) (h₁ : u₁ D = 0) (h₂ : u₂ D = 0)
    (h₃ : v₁ D = 0) (h₄ : v₂ D = 0) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), utilityGraph K v₁ v₂ = rescale a b (utilityGraph K u₁ u₂) := by
  obtain ⟨a, ha, h⟩ := hu₁.exists_mul hK hv₁ hD h₁ h₃
  obtain ⟨b, hb, h'⟩ := hu₂.exists_mul hK hv₂ hD h₂ h₄
  refine ⟨a, ha, b, hb, ?_⟩
  rw [utilityGraph, utilityGraph, rescale, image_image]
  exact image_congr fun A hA => by rw [h A hA, h' A hA]

/-! ### Bargaining over the outcomes of a two-person game -/

section Game

variable {A B : Type*}

/-- The utility gains of a pair of actions over the no-cooperation pair `d`. -/
def gains (G : TwoPlayerGame A B ℝ) (d x : A × B) : ℝ × ℝ :=
  (G.payoff₁ x.1 x.2 - G.payoff₁ d.1 d.2, G.payoff₂ x.1 x.2 - G.payoff₂ d.1 d.2)

/-- The expected gains of a lottery `μ` over pairs of actions. -/
noncomputable def expectedGains (G : TwoPlayerGame A B ℝ) (d : A × B)
    (μ : StdSimplex ℝ (A × B)) : ℝ × ℝ :=
  (μ.iConvexComb fun x => (gains G d x).1, μ.iConvexComb fun x => (gains G d x).2)

/-- Two players of a finite game who may agree on any lottery over pairs of actions, with `d`
as the outcome of no cooperation, face a bargaining problem. -/
def Problem.ofGame [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ) (d : A × B)
    (h : ∃ x, 0 < (gains G d x).1 ∧ 0 < (gains G d x).2) : Problem where
  carrier := convexHull ℝ (range (gains G d))
  compact := (finite_range _).isCompact_convexHull ℝ
  convex := convex_convexHull ℝ _
  zero_mem := subset_convexHull ℝ _ ⟨d, by simp [gains]⟩
  gain := let ⟨x, hx⟩ := h; ⟨_, subset_convexHull ℝ _ ⟨x, rfl⟩, hx⟩

end Game

/-! ### Bill and Jack -/

/-- The goods that Bill owns. -/
inductive BillGood | book | whip | ball | bat | box
  deriving DecidableEq

instance : Fintype BillGood where
  elems := {.book, .whip, .ball, .bat, .box}
  complete i := by cases i <;> simp

/-- The goods that Jack owns. -/
inductive JackGood | pen | toy | knife | hat
  deriving DecidableEq

instance : Fintype JackGood where
  elems := {.pen, .toy, .knife, .hat}
  complete i := by cases i <;> simp

/-- Utility to Bill, and to Jack, of each of Bill's goods. -/
def BillGood.value : BillGood → ℤ × ℤ
  | book => (2, 4) | whip => (2, 2) | ball => (2, 1) | bat => (2, 2) | box => (4, 1)

/-- Utility to Bill, and to Jack, of each of Jack's goods. -/
def JackGood.value : JackGood → ℤ × ℤ
  | pen => (10, 1) | toy => (4, 1) | knife => (6, 2) | hat => (2, 2)

/-- The net utility pair when Bill gives the goods `g` and Jack gives the goods `h`. -/
def barterGain (g : Finset BillGood) (h : Finset JackGood) : ℤ × ℤ :=
  (∑ j ∈ h, j.value.1 - ∑ i ∈ g, i.value.1, ∑ i ∈ g, i.value.2 - ∑ j ∈ h, j.value.2)

/-- The barter as a two-person game: each chooses which of their goods to give away. -/
def barter : TwoPlayerGame (Finset BillGood) (Finset JackGood) ℝ where
  payoff₁ g h := (barterGain g h).1
  payoff₂ g h := (barterGain g h).2

/-- The deal of the paper: book, whip, ball and bat against pen, toy and knife. -/
def paperDeal : Finset BillGood × Finset JackGood :=
  ({.book, .whip, .ball, .bat}, {.pen, .toy, .knife})

theorem gains_barter (x : Finset BillGood × Finset JackGood) :
    gains barter (∅, ∅) x = (((barterGain x.1 x.2).1 : ℝ), ((barterGain x.1 x.2).2 : ℝ)) := by
  simp [gains, barter, barterGain]

/-- The deal of the paper gives Bill a gain of 12 and Jack a gain of 5. -/
theorem gains_paperDeal : gains barter (∅, ∅) paperDeal = (12, 5) := by
  have h : barterGain paperDeal.1 paperDeal.2 = (12, 5) := by decide
  rw [gains_barter, h]; norm_num

/-- The bargaining problem of Bill and Jack, where nobody giving anything is no cooperation. -/
def billAndJack : Problem :=
  .ofGame barter (∅, ∅) ⟨paperDeal, by rw [gains_paperDeal]; norm_num⟩

/-- The definitions apply to a concrete problem, whose set contains the point of the paper. -/
example : (12, 5) ∈ billAndJack.carrier :=
  subset_convexHull ℝ _ ⟨paperDeal, gains_paperDeal⟩

/-! ## Part 3: the main theorem -/

section Product

variable {S : Problem} {p q : ℝ × ℝ}

/-- Since both individuals can gain, both utilities are positive at a maximizer of the product. -/
theorem IsNashPoint.pos (h : IsNashPoint S.carrier p) : 0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨g, hg, h₁, h₂⟩ := S.gain
  have hm := (mul_pos h₁ h₂).trans_le (h.max g hg h₁.le h₂.le)
  exact ⟨pos_of_mul_pos_left hm h.nonneg₂, pos_of_mul_pos_right hm h.nonneg₁⟩

/-- Compactness gives a point of the first quadrant where the product is largest. -/
theorem exists_isNashPoint (S : Problem) : ∃ p, IsNashPoint S.carrier p := by
  have hc : IsCompact (S.carrier ∩ {p | 0 ≤ p.1 ∧ 0 ≤ p.2}) :=
    S.compact.inter_right ((isClosed_le continuous_const continuous_fst).inter
      (isClosed_le continuous_const continuous_snd))
  obtain ⟨p, ⟨hp, h₁, h₂⟩, hm⟩ := hc.exists_isMaxOn ⟨(0, 0), S.zero_mem, le_rfl, le_rfl⟩
    (f := fun p : ℝ × ℝ => p.1 * p.2) (by fun_prop)
  exact ⟨p, hp, h₁, h₂, fun q hq h₁ h₂ => hm ⟨hq, h₁, h₂⟩⟩

/-- Convexity makes the maximizer of the product unique. -/
theorem IsNashPoint.unique (hp : IsNashPoint S.carrier p) (hq : IsNashPoint S.carrier q) :
    p = q := by
  obtain ⟨p₁, p₂⟩ := hp.pos
  obtain ⟨q₁, q₂⟩ := hq.pos
  have he : p.1 * p.2 = q.1 * q.2 :=
    le_antisymm (hq.max p hp.mem p₁.le p₂.le) (hp.max q hq.mem q₁.le q₂.le)
  have hm := S.convex hp.mem hq.mem (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h := hp.max _ hm (by simp; positivity) (by simp; positivity)
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at h
  have hs : p.1 * q.2 + q.1 * p.2 ≤ 2 * (p.1 * p.2) := by linarith
  have hx : p.1 * q.2 = q.1 * p.2 := by
    have h0 : 0 < p.1 * q.2 + q.1 * p.2 := by positivity
    have h1 : (p.1 * q.2 + q.1 * p.2) ^ 2 ≤ (2 * (p.1 * p.2)) ^ 2 := pow_le_pow_left₀ h0.le hs 2
    have h2 : (p.1 * p.2) ^ 2 = (p.1 * q.2) * (q.1 * p.2) := by
      linear_combination (p.1 * p.2) * he
    have h3 : (p.1 * q.2 - q.1 * p.2) ^ 2 ≤ 0 := by linarith
    exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h3 (sq_nonneg _)))
  have h₁ : p.1 = q.1 := by
    have : p.1 ^ 2 = q.1 ^ 2 := by
      have h4 : (p.1 ^ 2 - q.1 ^ 2) * p.2 = 0 := by linear_combination p.1 * he + q.1 * hx
      rcases mul_eq_zero.mp h4 with h | h
      · linarith
      · exact absurd h p₂.ne'
    exact (pow_left_inj₀ p₁.le q₁.le two_ne_zero).mp this
  refine Prod.ext h₁ ?_
  rw [h₁] at he
  exact mul_left_cancel₀ q₁.ne' he

/-- The point of maximum product exists and is unique. -/
theorem existsUnique_isNashPoint (S : Problem) : ∃! p, IsNashPoint S.carrier p :=
  let ⟨p, hp⟩ := exists_isNashPoint S
  ⟨p, hp, fun _ hq => hq.unique hp⟩

/-- The key inequality. In the scales where the maximizer is `(1, 1)`, no point of the set has
`u₁ + u₂ > 2`. -/
theorem IsNashPoint.add_le_two (hp : IsNashPoint S.carrier p) (hq : q ∈ S.carrier) :
    q.1 / p.1 + q.2 / p.2 ≤ 2 := by
  obtain ⟨p₁, p₂⟩ := hp.pos
  by_contra! hlt
  have hD : 0 < (q.1 - p.1) * p.2 + p.1 * (q.2 - p.2) := by
    have h := mul_lt_mul_of_pos_right hlt (mul_pos p₁ p₂)
    have e : (q.1 / p.1 + q.2 / p.2) * (p.1 * p.2) = q.1 * p.2 + p.1 * q.2 := by field_simp
    linarith
  -- close to `p` on the segment from `p` to `q`, the product exceeds its maximum
  have t₁ : Tendsto (fun ε : ℝ => p.1 + ε * (q.1 - p.1)) (𝓝[>] 0) (𝓝 p.1) := by
    have : Continuous fun ε : ℝ => p.1 + ε * (q.1 - p.1) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have t₂ : Tendsto (fun ε : ℝ => p.2 + ε * (q.2 - p.2)) (𝓝[>] 0) (𝓝 p.2) := by
    have : Continuous fun ε : ℝ => p.2 + ε * (q.2 - p.2) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have t₃ : Tendsto (fun ε : ℝ => (q.1 - p.1) * p.2 + p.1 * (q.2 - p.2) +
      ε * ((q.1 - p.1) * (q.2 - p.2))) (𝓝[>] 0)
      (𝓝 ((q.1 - p.1) * p.2 + p.1 * (q.2 - p.2))) := by
    have : Continuous fun ε : ℝ => (q.1 - p.1) * p.2 + p.1 * (q.2 - p.2) +
      ε * ((q.1 - p.1) * (q.2 - p.2)) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  have hI : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT one_pos
  obtain ⟨ε, ⟨h0, h1⟩, e₁, e₂, e₃⟩ := (hI.and ((t₁.eventually_const_lt p₁).and
    ((t₂.eventually_const_lt p₂).and (t₃.eventually_const_lt hD)))).exists
  have hm := S.convex hp.mem hq (by linarith : 0 ≤ 1 - ε) h0.le (by ring)
  have he : (1 - ε) • p + ε • q = (p.1 + ε * (q.1 - p.1), p.2 + ε * (q.2 - p.2)) := by
    ext <;> simp <;> ring
  rw [he] at hm
  have := hp.max _ hm e₁.le e₂.le
  have := mul_pos h0 e₃
  simp only at *
  linarith

end Product

theorem mem_rescale {a b : ℝ} (ha : 0 < a) (hb : 0 < b) {S : Set (ℝ × ℝ)} {q : ℝ × ℝ} :
    q ∈ rescale a b S ↔ (q.1 / a, q.2 / b) ∈ S := by
  constructor
  · rintro ⟨p, hp, rfl⟩
    simpa [ha.ne', hb.ne'] using hp
  · exact fun h => ⟨_, h, by ext <;> simp <;> field_simp⟩

/-- Changing the utility scales of a bargaining problem gives a bargaining problem. -/
def Problem.rescale (S : Problem) (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : Problem where
  carrier := Nas50b.rescale a b S.carrier
  compact := S.compact.image (by fun_prop)
  convex := by
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ s t hs ht hst
    exact ⟨_, S.convex hp hq hs ht hst, by ext <;> simp <;> ring⟩
  zero_mem := ⟨_, S.zero_mem, by simp⟩
  gain := let ⟨p, hp, h₁, h₂⟩ := S.gain
    ⟨_, ⟨p, hp, rfl⟩, mul_pos ha h₁, mul_pos hb h₂⟩

private theorem one_mem_square {L : ℝ} (hL : 1 ≤ L) : ((1, 1) : ℝ × ℝ) ∈
    {p : ℝ × ℝ | p.1 + p.2 ≤ 2 ∧ 2 - 2 * L ≤ p.1 + p.2 ∧ p.1 - p.2 ≤ L ∧ p.2 - p.1 ≤ L} := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only <;> linarith

/-- The square of Figure 1: one side lies on the line `u₁ + u₂ = 2`, the side length is `√2 L`,
and the line `u₁ = u₂` is an axis of symmetry. -/
def square (L : ℝ) (hL : 1 ≤ L) : Problem where
  carrier := {p | p.1 + p.2 ≤ 2 ∧ 2 - 2 * L ≤ p.1 + p.2 ∧ p.1 - p.2 ≤ L ∧ p.2 - p.1 ≤ L}
  compact := by
    refine (isCompact_Icc (a := ((-2 * L, -2 * L) : ℝ × ℝ))
      (b := (2 + L, 2 + L))).of_isClosed_subset ?_ fun p ⟨h₁, h₂, h₃, h₄⟩ => ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · change IsClosed ({p : ℝ × ℝ | p.1 + p.2 ≤ 2} ∩ ({p | 2 - 2 * L ≤ p.1 + p.2} ∩
        ({p | p.1 - p.2 ≤ L} ∩ {p | p.2 - p.1 ≤ L})))
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
        (by fun_prop)).inter ((isClosed_le (by fun_prop) (by fun_prop)).inter
        (isClosed_le (by fun_prop) (by fun_prop))))
    all_goals simp only; linarith
  convex := by
    rintro p ⟨p₁, p₂, p₃, p₄⟩ q ⟨q₁, q₂, q₃, q₄⟩ s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
  zero_mem := by simp; constructor <;> linarith
  gain := ⟨(1, 1), one_mem_square hL, by norm_num⟩

theorem mirror_square (L : ℝ) (hL : 1 ≤ L) : Mirror (square L hL).carrier :=
  fun p ⟨h₁, h₂, h₃, h₄⟩ => ⟨by simp only; linarith, by simp only; linarith, h₄, h₃⟩

variable {c : Problem → ℝ × ℝ}

/-- For a square in the scales `u₁ / x`, `u₂ / y`, assumptions (6) and (8) leave only the point
whose rescaled coordinates are `(1, 1)`. -/
theorem NashAssumptions.square_eq (h : NashAssumptions c) {L : ℝ} (hL : 1 ≤ L) {x y : ℝ}
    (hx : 0 < x) (hy : 0 < y) : c ((square L hL).rescale x y hx hy) = (x, y) := by
  set T := (square L hL).rescale x y hx hy with hT
  have hsym : Mirror (rescale x⁻¹ y⁻¹ T.carrier) := by
    have e : rescale x⁻¹ y⁻¹ T.carrier = (square L hL).carrier := by
      ext q
      rw [mem_rescale (inv_pos.mpr hx) (inv_pos.mpr hy), hT, Problem.rescale, mem_rescale hx hy]
      simp [hx.ne', hy.ne']
    rw [e]; exact mirror_square L hL
  have hd := h.symmetric T x⁻¹ y⁻¹ (inv_pos.mpr hx) (inv_pos.mpr hy) hsym
  obtain ⟨r, hr, he⟩ := h.efficient.mem T
  have h₁ : (c T).1 = x * r.1 := by rw [← he]
  have h₂ : (c T).2 = y * r.2 := by rw [← he]
  have hrr : r.1 = r.2 := by
    rw [h₁, h₂] at hd
    simpa [hx.ne', hy.ne'] using hd
  have hle : r.1 ≤ 1 := by have := hr.1; linarith
  have h1 : r.1 = 1 := by
    by_contra hne
    have hlt : r.1 < 1 := lt_of_le_of_ne hle hne
    refine h.efficient.ne_of_lt T (c T) (h.efficient.mem T)
      ⟨(x, y), ⟨(1, 1), one_mem_square hL, by simp⟩, ?_, ?_⟩ rfl
    · rw [h₁]; simpa using mul_lt_mul_of_pos_left hlt hx
    · rw [h₂, ← hrr]; simpa using mul_lt_mul_of_pos_left hlt hy
  ext
  · rw [h₁, h1, mul_one]
  · rw [h₂, ← hrr, h1, mul_one]

/-- **Nash's theorem.** Under assumptions (6), (7) and (8), the solution of every bargaining
problem is the point of the first quadrant where the product `u₁ u₂` is largest.

Reference: Nash, *The Bargaining Problem* (1950), p. 159. -/
theorem nash_solution (h : NashAssumptions c) (S : Problem) : IsNashPoint S.carrier (c S) := by
  obtain ⟨p, hp⟩ := exists_isNashPoint S
  obtain ⟨p₁, p₂⟩ := hp.pos
  -- the rescaled set is bounded, so a large enough square contains it
  obtain ⟨R, hR⟩ := (S.rescale p.1⁻¹ p.2⁻¹ (inv_pos.mpr p₁)
    (inv_pos.mpr p₂)).compact.isBounded.exists_norm_le
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR _ (Problem.zero_mem _))
  have hL : 1 ≤ 2 * R + 2 := by linarith
  have hsub : S.carrier ⊆ ((square _ hL).rescale p.1 p.2 p₁ p₂).carrier := by
    intro q hq
    refine (mem_rescale p₁ p₂).mpr ?_
    have hb := hR (p.1⁻¹ * q.1, p.2⁻¹ * q.2) ⟨q, hq, rfl⟩
    rw [inv_mul_eq_div, inv_mul_eq_div, Prod.norm_def, max_le_iff, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_le, abs_le] at hb
    obtain ⟨⟨b₁, b₂⟩, b₃, b₄⟩ := hb
    simp only at b₁ b₂ b₃ b₄
    exact ⟨hp.add_le_two hq, by simp only; linarith, by simp only; linarith, by simp only; linarith⟩
  have he := h.square_eq hL p₁ p₂
  have := h.independent S _ hsub (by rw [he]; exact hp.mem)
  rw [← this, he]
  exact hp

/-- The converse, which the paper does not discuss: the rule that picks the maximizer of the
product satisfies (6), (7) and (8). -/
theorem nashAssumptions_of_isNashPoint (h : ∀ S : Problem, IsNashPoint S.carrier (c S)) :
    NashAssumptions c where
  efficient :=
    { mem := fun S => (h S).mem
      ne_of_lt := by
        rintro S _ - ⟨β, hβ, h₁, h₂⟩ rfl
        obtain ⟨p₁, p₂⟩ := (h S).pos
        exact ((h S).max β hβ (p₁.trans h₁).le (p₂.trans h₂).le).not_gt
          (mul_lt_mul'' h₁ h₂ p₁.le p₂.le) }
  independent := fun S T hST hm =>
    IsNashPoint.unique (S := S)
      ⟨hm, (h T).nonneg₁, (h T).nonneg₂, fun q hq => (h T).max q (hST hq)⟩ (h S)
  symmetric := by
    intro S a b ha hb hs
    obtain ⟨p₁, p₂⟩ := (h S).pos
    have hm := (mem_rescale ha hb).mp (hs _ ⟨c S, (h S).mem, rfl⟩)
    have he := (h S).unique (S := S) (q := (b * (c S).2 / a, a * (c S).1 / b))
      ⟨hm, by positivity, by positivity, fun q hq h₁ h₂ => by
        have e : b * (c S).2 / a * (a * (c S).1 / b) = (c S).1 * (c S).2 := by field_simp
        simp only [e]
        exact (h S).max q hq h₁ h₂⟩
    have := congrArg Prod.fst he
    simp only at this
    rw [this]; field_simp

/-- A rule satisfies assumptions (6), (7) and (8) exactly when it maximizes the product. -/
theorem nashAssumptions_iff :
    NashAssumptions c ↔ ∀ S : Problem, IsNashPoint S.carrier (c S) :=
  ⟨nash_solution, nashAssumptions_of_isNashPoint⟩

/-- Exactly one rule satisfies assumptions (6), (7) and (8). -/
theorem existsUnique_solution : ∃! c : Problem → ℝ × ℝ, NashAssumptions c := by
  choose c hc using exists_isNashPoint
  exact ⟨c, nashAssumptions_of_isNashPoint hc,
    fun d hd => funext fun S => (nash_solution hd S).unique (hc S)⟩

/-! ### The choice of utility scales -/

/-- Assumption (8) for one fixed pair of utility functions. -/
def SymmetricFixed (c : Problem → ℝ × ℝ) : Prop :=
  ∀ S : Problem, Mirror S.carrier → (c S).1 = (c S).2

/-- The solution follows a change of the utility scales. -/
def ScaleCovariant (c : Problem → ℝ × ℝ) : Prop :=
  ∀ (S : Problem) (a b : ℝ) (ha : 0 < a) (hb : 0 < b),
    c (S.rescale a b ha hb) = (a * (c S).1, b * (c S).2)

theorem IsNashPoint.rescale {S : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h : IsNashPoint S p) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IsNashPoint (rescale a b S) (a * p.1, b * p.2) where
  mem := ⟨p, h.mem, rfl⟩
  nonneg₁ := mul_nonneg ha.le h.nonneg₁
  nonneg₂ := mul_nonneg hb.le h.nonneg₂
  max := by
    rintro _ ⟨q, hq, rfl⟩ h₁ h₂
    have := h.max q hq (nonneg_of_mul_nonneg_right h₁ ha) (nonneg_of_mul_nonneg_right h₂ hb)
    have := mul_le_mul_of_nonneg_left this (mul_pos ha hb).le
    simp only
    linarith

/-- Given (6) and (7), assumption (8) for every choice of utility scales is the same as (8) for
one choice together with covariance under changes of scale. -/
theorem nashAssumptions_iff_scaleCovariant : NashAssumptions c ↔
    Efficient c ∧ Independent c ∧ SymmetricFixed c ∧ ScaleCovariant c := by
  constructor
  · intro h
    refine ⟨h.efficient, h.independent, fun S hS => ?_, fun S a b ha hb => ?_⟩
    · simpa using h.symmetric S 1 1 one_pos one_pos (by simpa [Nas50b.rescale] using hS)
    · exact (nash_solution h _).unique (S := S.rescale a b ha hb)
        ((nash_solution h S).rescale ha hb)
  · rintro ⟨h₁, h₂, h₃, h₄⟩
    refine ⟨h₁, h₂, fun S a b ha hb hS => ?_⟩
    have := h₃ (S.rescale a b ha hb) hS
    rwa [h₄] at this

/-- Minimizers of `exp (-u₁) + exp (-u₂)` over a convex set are unique. -/
theorem expSum_unique {S : Problem} {p q : ℝ × ℝ} (hp : p ∈ S.carrier) (hq : q ∈ S.carrier)
    (mp : ∀ r ∈ S.carrier, Real.exp (-p.1) + Real.exp (-p.2) ≤ Real.exp (-r.1) + Real.exp (-r.2))
    (mq : ∀ r ∈ S.carrier, Real.exp (-q.1) + Real.exp (-q.2) ≤ Real.exp (-r.1) + Real.exp (-r.2)) :
    p = q := by
  have key : ∀ x y : ℝ, 2 * Real.exp (-(1 / 2 * x + 1 / 2 * y)) +
      (Real.exp (-x / 2) - Real.exp (-y / 2)) ^ 2 = Real.exp (-x) + Real.exp (-y) := by
    intro x y
    have e₁ : Real.exp (-(1 / 2 * x + 1 / 2 * y)) = Real.exp (-x / 2) * Real.exp (-y / 2) := by
      rw [← Real.exp_add]; ring_nf
    have e₂ : ∀ z : ℝ, Real.exp (-z) = Real.exp (-z / 2) ^ 2 := by
      intro z; rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [e₁, e₂ x, e₂ y]; ring
  have hm := mp _ (S.convex hp hq (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hm
  have k₁ := key p.1 q.1
  have k₂ := key p.2 q.2
  have hq' := mq p hp
  have s₁ := sq_nonneg (Real.exp (-p.1 / 2) - Real.exp (-q.1 / 2))
  have s₂ := sq_nonneg (Real.exp (-p.2 / 2) - Real.exp (-q.2 / 2))
  have z₁ : (Real.exp (-p.1 / 2) - Real.exp (-q.1 / 2)) ^ 2 = 0 := by linarith
  have z₂ : (Real.exp (-p.2 / 2) - Real.exp (-q.2 / 2)) ^ 2 = 0 := by linarith
  have r : ∀ x y : ℝ, (Real.exp (-x / 2) - Real.exp (-y / 2)) ^ 2 = 0 → x = y := by
    intro x y h
    have := Real.exp_injective (sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h))
    linarith
  exact Prod.ext (r _ _ z₁) (r _ _ z₂)

/-- The triangle with vertices `(0, 0)`, `(8, 0)` and `(0, 2)`. -/
def triangle : Problem where
  carrier := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + 4 * p.2 ≤ 8}
  compact := by
    refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (8, 2))).of_isClosed_subset
      ?_ fun p ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, ⟨?_, ?_⟩⟩
    · change IsClosed ({p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + 4 * p.2 ≤ 8}))
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
        (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    all_goals simp only; linarith
  convex := by
    rintro p ⟨p₁, p₂, p₃⟩ q ⟨q₁, q₂, q₃⟩ s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    refine ⟨by positivity, by positivity, by nlinarith⟩
  zero_mem := by norm_num
  gain := ⟨(1, 1), by norm_num, by norm_num⟩

/-- If (8) is read for one fixed pair of utility functions only, the theorem fails. The rule that
minimizes `exp (-u₁) + exp (-u₂)` satisfies (6), (7) and that form of (8), but on the triangle
with vertices `(0, 0)`, `(8, 0)`, `(0, 2)` it does not maximize the product. -/
theorem symmetricFixed_not_sufficient : ∃ c : Problem → ℝ × ℝ,
    Efficient c ∧ Independent c ∧ SymmetricFixed c ∧
      ¬ IsNashPoint triangle.carrier (c triangle) := by
  have hex : ∀ S : Problem, ∃ p ∈ S.carrier, ∀ r ∈ S.carrier,
      Real.exp (-p.1) + Real.exp (-p.2) ≤ Real.exp (-r.1) + Real.exp (-r.2) := fun S =>
    S.compact.exists_isMinOn (f := fun p : ℝ × ℝ => Real.exp (-p.1) + Real.exp (-p.2))
      ⟨_, S.zero_mem⟩ (by fun_prop)
  choose c hc hm using hex
  refine ⟨c, ⟨hc, ?_⟩, ?_, ?_, ?_⟩
  · rintro S _ - ⟨β, hβ, h₁, h₂⟩ rfl
    have := hm S β hβ
    have := Real.exp_lt_exp.mpr (neg_lt_neg h₁)
    have := Real.exp_lt_exp.mpr (neg_lt_neg h₂)
    linarith
  · exact fun S T hST hT => expSum_unique hT (hc S) (fun r hr => hm T r (hST hr)) (hm S)
  · intro S hS
    have := expSum_unique (hc S) (hS _ (hc S)) (hm S) fun r hr => by
      have := hm S r hr
      simp only
      linarith
    exact congrArg Prod.fst this
  · intro hN
    have h41 : IsNashPoint triangle.carrier (4, 1) :=
      ⟨by norm_num [triangle], by norm_num, by norm_num, fun q ⟨h₁, h₂, h₃⟩ _ _ => by
        simp only; nlinarith [sq_nonneg (q.1 - 4 * q.2)]⟩
    have h := hm triangle (2, 3 / 2) (by norm_num [triangle])
    rw [hN.unique h41] at h
    simp only at h
    set x := Real.exp (-(1 / 2)) with hx
    have e : ∀ n : ℕ, Real.exp (-(n / 2)) = x ^ n := by
      intro n; rw [hx, ← Real.exp_nat_mul]; ring_nf
    have e1 := e 2
    have e2 := e 3
    have e3 := e 4
    have e4 := Real.exp_pos (-4)
    norm_num at e1 e2 e3
    rw [e1, e2, e3] at h
    have h0 : 0 < x := Real.exp_pos _
    have hu : x * Real.exp (1 / 2) = 1 := by rw [hx, ← Real.exp_add]; simp
    have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hx8 : x * (13 / 8) ≤ 1 := by
      rw [← hu]; exact mul_le_mul_of_nonneg_left (by linarith) h0.le
    have hxs : x ≤ 8 / 13 := by linarith
    have h5 : x ^ 2 + x < 1 := by nlinarith
    have h6 : x ^ 2 * (x ^ 2 + x) < x ^ 2 * 1 := mul_lt_mul_of_pos_left h5 (by positivity)
    nlinarith

/-- The assumption that both individuals can gain is needed. On the segment from `(0, 0)` to
`(1, 0)`, a compact convex set, every point maximizes the product. -/
theorem isNashPoint_segment {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    IsNashPoint (Icc (0 : ℝ) 1 ×ˢ {0}) (t, 0) where
  mem := ⟨ht, rfl⟩
  nonneg₁ := ht.1
  nonneg₂ := le_rfl
  max := by rintro ⟨a, b⟩ ⟨-, hb⟩ - -; simp_all

/-! ## Part 4: the examples -/

section Lottery

variable {A B : Type*}

/-- The reachable points are exactly the expected gains of lotteries over pairs of actions. -/
theorem mem_convexHull_gains_iff (G : TwoPlayerGame A B ℝ) (d : A × B) (p : ℝ × ℝ) :
    p ∈ convexHull ℝ (range (gains G d)) ↔ ∃ μ, expectedGains G d μ = p := by
  constructor
  · refine fun hp => convexHull_min (t := {p | ∃ μ, expectedGains G d μ = p}) ?_ ?_ hp
    · rintro _ ⟨x, rfl⟩
      exact ⟨.single x, by simp [expectedGains]⟩
    · rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ s t hs ht hst
      obtain rfl : s = 1 - t := by linarith
      refine ⟨MathlibExtras.mix μ ν t, ?_⟩
      have hI : t ∈ Icc (0 : ℝ) 1 := ⟨ht, by linarith⟩
      simp only [expectedGains, MathlibExtras.iConvexComb_mix μ ν hI]
      rfl
  · rintro ⟨μ, rfl⟩
    have e : expectedGains G d μ = ∑ x ∈ μ.weights.support, μ.weights x • gains G d x := by
      ext <;> simp [expectedGains, iConvexComb_eq_sum, Finsupp.sum, Prod.fst_sum, Prod.snd_sum]
    rw [e]
    refine (convex_convexHull ℝ _).sum_mem (fun x _ => μ.nonneg x) ?_
      fun x _ => subset_convexHull ℝ _ ⟨x, rfl⟩
    simpa [Finsupp.sum] using μ.total

/-- If a linear function of the gains is at most `m` for every pair of actions, with equality
only at `x₀`, the same holds for lotteries, with equality only at `x₀` with certainty. -/
theorem expectedGains_le [Finite A] [Finite B] (G : TwoPlayerGame A B ℝ) (d : A × B)
    {a b m : ℝ} {x₀ : A × B} (h : ∀ x, a * (gains G d x).1 + b * (gains G d x).2 ≤ m ∧
      (a * (gains G d x).1 + b * (gains G d x).2 = m → x = x₀)) (μ : StdSimplex ℝ (A × B)) :
    a * (expectedGains G d μ).1 + b * (expectedGains G d μ).2 ≤ m ∧
      (a * (expectedGains G d μ).1 + b * (expectedGains G d μ).2 = m → μ = .single x₀) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  have hsum : ∑ x, μ.weights x = 1 := by
    have := μ.total
    rwa [Finsupp.sum_fintype _ _ (by simp)] at this
  have e : m - (a * (expectedGains G d μ).1 + b * (expectedGains G d μ).2) =
      ∑ x, μ.weights x * (m - (a * (gains G d x).1 + b * (gains G d x).2)) := by
    have e : ∀ x, μ.weights x * (m - (a * (gains G d x).1 + b * (gains G d x).2)) =
        μ.weights x * m - (a * (μ.weights x * (gains G d x).1) +
          b * (μ.weights x * (gains G d x).2)) := fun x => by ring
    simp only [expectedGains, MathlibExtras.iConvexComb_eq_univ_sum, e, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul]
  have hn : ∀ x ∈ Finset.univ, 0 ≤ μ.weights x *
      (m - (a * (gains G d x).1 + b * (gains G d x).2)) :=
    fun x _ => mul_nonneg (μ.nonneg x) (sub_nonneg.mpr (h x).1)
  refine ⟨by linarith [Finset.sum_nonneg hn], fun heq => ?_⟩
  rw [heq, sub_self, eq_comm, Finset.sum_eq_zero_iff_of_nonneg hn] at e
  have hz : ∀ x, x ≠ x₀ → μ.weights x = 0 := fun x hx =>
    (mul_eq_zero.mp (e x (Finset.mem_univ x))).resolve_right fun h0 =>
      hx ((h x).2 (by linarith))
  refine StdSimplex.weights_inj.mp (Finsupp.ext fun x => ?_)
  by_cases hx : x = x₀
  · subst hx
    rw [Finset.sum_eq_single x (fun y _ hy => hz y hy) (by simp)] at hsum
    simp [hsum]
  · rw [hz x hx]
    simp [Ne.symm hx]

end Lottery

/-! ### Bill and Jack -/

/-- In the direction `(5, 12)`, the deal of the paper is strictly better than all others. -/
theorem barterGain_bound : ∀ (g : Finset BillGood) (h : Finset JackGood),
    5 * (barterGain g h).1 + 12 * (barterGain g h).2 ≤ 120 ∧
      (5 * (barterGain g h).1 + 12 * (barterGain g h).2 = 120 → (g, h) = paperDeal) := by
  decide +kernel

/-- No lottery exceeds `5 u₁ + 12 u₂ = 120`, and only the deal of the paper, agreed with
certainty, attains it. -/
theorem expectedGains_barter (μ : StdSimplex ℝ (Finset BillGood × Finset JackGood)) :
    5 * (expectedGains barter (∅, ∅) μ).1 + 12 * (expectedGains barter (∅, ∅) μ).2 ≤ 120 ∧
      (5 * (expectedGains barter (∅, ∅) μ).1 + 12 * (expectedGains barter (∅, ∅) μ).2 = 120 →
        μ = .single paperDeal) := by
  refine expectedGains_le barter (∅, ∅) (fun x => ?_) μ
  rw [gains_barter]
  simp only
  exact ⟨by exact_mod_cast (barterGain_bound x.1 x.2).1,
    fun h => (barterGain_bound x.1 x.2).2 (by exact_mod_cast h)⟩

/-- The product of the utility gains of Bill and Jack is largest at `(12, 5)`. -/
theorem isNashPoint_billAndJack : IsNashPoint billAndJack.carrier (12, 5) where
  mem := subset_convexHull ℝ _ ⟨paperDeal, gains_paperDeal⟩
  nonneg₁ := by norm_num
  nonneg₂ := by norm_num
  max q hq h₁ h₂ := by
    obtain ⟨μ, rfl⟩ := (mem_convexHull_gains_iff _ _ _).mp hq
    have := (expectedGains_barter μ).1
    nlinarith [sq_nonneg (5 * (expectedGains barter (∅, ∅) μ).1 -
      12 * (expectedGains barter (∅, ∅) μ).2)]

/-- **Bill and Jack.** Under assumptions (6), (7) and (8), Bill gains 12 and Jack gains 5.

Reference: Nash, *The Bargaining Problem* (1950), pp. 160-161. -/
theorem billAndJack_solution {c : Problem → ℝ × ℝ} (h : NashAssumptions c) :
    c billAndJack = (12, 5) :=
  (nash_solution h billAndJack).unique isNashPoint_billAndJack

/-- The solution of Bill and Jack is a vertex of the set of reachable utility pairs. -/
theorem vertex_billAndJack : ((12, 5) : ℝ × ℝ) ∈ extremePoints ℝ billAndJack.carrier := by
  have hb : ∀ q ∈ billAndJack.carrier, 5 * q.1 + 12 * q.2 ≤ 120 ∧
      (5 * q.1 + 12 * q.2 = 120 → q = (12, 5)) := by
    intro q hq
    obtain ⟨μ, rfl⟩ := (mem_convexHull_gains_iff _ _ _).mp hq
    refine ⟨(expectedGains_barter μ).1, fun h => ?_⟩
    rw [(expectedGains_barter μ).2 h, ← gains_paperDeal]
    simp [expectedGains]
  refine mem_extremePoints.mpr ⟨isNashPoint_billAndJack.mem, fun x hx y hy hxy => ?_⟩
  obtain ⟨s, t, hs, ht, hst, he⟩ := hxy
  have e₁ := congrArg Prod.fst he
  have e₂ := congrArg Prod.snd he
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at e₁ e₂
  obtain rfl : t = 1 - s := by linarith
  have bx := (hb x hx).1
  have by' := (hb y hy).1
  have hc : s * (120 - (5 * x.1 + 12 * x.2)) + (1 - s) * (120 - (5 * y.1 + 12 * y.2)) = 0 := by
    linear_combination (-5) * e₁ - 12 * e₂
  have h₁ := mul_nonneg hs.le (sub_nonneg.mpr bx)
  have h₂ := mul_nonneg ht.le (sub_nonneg.mpr by')
  have z₁ := (mul_eq_zero.mp
    (by linarith : s * (120 - (5 * x.1 + 12 * x.2)) = 0)).resolve_left hs.ne'
  have z₂ := (mul_eq_zero.mp
    (by linarith : (1 - s) * (120 - (5 * y.1 + 12 * y.2)) = 0)).resolve_left ht.ne'
  exact ⟨(hb x hx).2 (by linarith), (hb y hy).2 (by linarith)⟩

/-- Only one lottery over deals reaches the solution: the deal of the paper with certainty. -/
theorem unique_deal (μ : StdSimplex ℝ (Finset BillGood × Finset JackGood)) :
    expectedGains barter (∅, ∅) μ = (12, 5) ↔ μ = .single paperDeal := by
  constructor
  · intro h
    exact (expectedGains_barter μ).2 (by rw [h]; norm_num)
  · rintro rfl
    rw [← gains_paperDeal]
    simp [expectedGains]

/-! ### Bargaining with money -/

/-- The utility pairs reached by a barter deal in `K` followed by a payment of `t` from the
second bargainer to the first, when utility is measured in money. -/
def withMoney (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := {p | ∃ b ∈ K, ∃ t : ℝ, p = (b.1 + t, b.2 - t)}

/-- With money, the first quadrant part of the set is an isosceles right triangle whose legs are
the largest total gain `m` of a barter deal. -/
theorem quadrant_withMoney {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (h0 : (0, 0) ∈ K) {b : ℝ × ℝ}
    (hb : b ∈ K) (hmax : ∀ q ∈ K, q.1 + q.2 ≤ b.1 + b.2) (hm : 0 < b.1 + b.2) (p : ℝ × ℝ) :
    (p ∈ withMoney K ∧ 0 ≤ p.1 ∧ 0 ≤ p.2) ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ b.1 + b.2 := by
  constructor
  · rintro ⟨⟨q, hq, t, rfl⟩, h₁, h₂⟩
    exact ⟨h₁, h₂, by have := hmax q hq; simp only; linarith⟩
  · rintro ⟨h₁, h₂, h₃⟩
    refine ⟨?_, h₁, h₂⟩
    set s := (p.1 + p.2) / (b.1 + b.2) with hs
    have hs0 : 0 ≤ s := div_nonneg (by linarith) hm.le
    have hs1 : s ≤ 1 := (div_le_one hm).mpr h₃
    have he : s * (b.1 + b.2) = p.1 + p.2 := div_mul_cancel₀ _ hm.ne'
    refine ⟨_, hK hb h0 hs0 (sub_nonneg.mpr hs1) (by ring), p.1 - s * b.1, ?_⟩
    ext
    · simp
    · simp; linarith

/-- **Bargaining with money.** If `S` agrees in the first quadrant with a barter set completed
by money payments, assumptions (6), (7) and (8) give both bargainers half of the largest total
gain `m`, and every barter deal that leads to the solution has total gain `m`.

Reference: Nash, *The Bargaining Problem* (1950), pp. 161-162 and Figure 3. -/
theorem money_solution {c : Problem → ℝ × ℝ} (h : NashAssumptions c) (S : Problem)
    {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (h0 : (0, 0) ∈ K) {b : ℝ × ℝ} (hb : b ∈ K)
    (hmax : ∀ q ∈ K, q.1 + q.2 ≤ b.1 + b.2) (hm : 0 < b.1 + b.2)
    (hS : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → (p ∈ S.carrier ↔ p ∈ withMoney K)) :
    c S = ((b.1 + b.2) / 2, (b.1 + b.2) / 2) ∧
      ∀ q ∈ K, ∀ t : ℝ, c S = (q.1 + t, q.2 - t) → q.1 + q.2 = b.1 + b.2 := by
  have hq : ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → (p ∈ S.carrier ↔ p.1 + p.2 ≤ b.1 + b.2) := by
    intro p h₁ h₂
    rw [hS p h₁ h₂]
    have := quadrant_withMoney hK h0 hb hmax hm p
    exact ⟨fun hp => (this.mp ⟨hp, h₁, h₂⟩).2.2, fun hp => (this.mpr ⟨h₁, h₂, hp⟩).1⟩
  have hc : c S = ((b.1 + b.2) / 2, (b.1 + b.2) / 2) := by
    refine (nash_solution h S).unique ⟨(hq _ (by simp only; linarith) (by simp only; linarith)).mpr
      (by simp only; linarith), by simp only; linarith, by simp only; linarith, ?_⟩
    intro p hp h₁ h₂
    have := (hq p h₁ h₂).mp hp
    simp only
    nlinarith [sq_nonneg (p.1 - p.2)]
  refine ⟨hc, fun q _ t he => ?_⟩
  have e₁ := congrArg Prod.fst (hc.symm.trans he)
  have e₂ := congrArg Prod.snd (hc.symm.trans he)
  simp only at e₁ e₂
  linarith

/-- The hypotheses of `money_solution` can be met for every barter set `K`: the triangle itself is
a bargaining problem that agrees with the set with money in the first quadrant. -/
theorem exists_money_problem {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (h0 : (0, 0) ∈ K) {b : ℝ × ℝ}
    (hb : b ∈ K) (hmax : ∀ q ∈ K, q.1 + q.2 ≤ b.1 + b.2) (hm : 0 < b.1 + b.2) :
    ∃ S : Problem, ∀ p : ℝ × ℝ, 0 ≤ p.1 → 0 ≤ p.2 → (p ∈ S.carrier ↔ p ∈ withMoney K) := by
  set m := b.1 + b.2 with hmdef
  refine ⟨⟨{p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ m}, ?_, ?_, by simpa using hm.le,
    ⟨(m / 2, m / 2), by refine ⟨?_, ?_, ?_⟩ <;> simp only <;> linarith,
      by constructor <;> simp only <;> linarith⟩⟩, fun p h₁ h₂ => ?_⟩
  · refine (isCompact_Icc (a := ((0, 0) : ℝ × ℝ)) (b := (m, m))).of_isClosed_subset
      ?_ fun p ⟨h₁, h₂, h₃⟩ => ⟨⟨h₁, h₂⟩, ⟨?_, ?_⟩⟩
    · change IsClosed ({p : ℝ × ℝ | 0 ≤ p.1} ∩ ({p | 0 ≤ p.2} ∩ {p | p.1 + p.2 ≤ m}))
      exact (isClosed_le (by fun_prop) (by fun_prop)).inter ((isClosed_le (by fun_prop)
        (by fun_prop)).inter (isClosed_le (by fun_prop) (by fun_prop)))
    all_goals simp only; linarith
  · rintro p ⟨p₁, p₂, p₃⟩ q ⟨q₁, q₂, q₃⟩ s t hs ht hst
    obtain rfl : t = 1 - s := by linarith
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    exact ⟨by positivity, by positivity, by nlinarith⟩
  · have := quadrant_withMoney hK h0 hb hmax hm p
    exact ⟨fun hp => (this.mpr hp).1, fun hp => this.mp ⟨hp, h₁, h₂⟩⟩

/-! ### The hypotheses hold together -/

/-- Some rule satisfies (6), (7) and (8), and on the problem of Bill and Jack it selects the
point `(12, 5)` of the paper, by the main theorem. -/
theorem hypotheses_hold_together :
    ∃ c : Problem → ℝ × ℝ, NashAssumptions c ∧ c billAndJack = (12, 5) :=
  let ⟨c, hc, _⟩ := existsUnique_solution
  ⟨c, hc, billAndJack_solution hc⟩

end Nas50b
