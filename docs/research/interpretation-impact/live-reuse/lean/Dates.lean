import Receipt

namespace Dates29
open CnLaw.Findings.NationalAudit
open Native29 Review29

def pre (h : Nat) :=
  ∀ m, Social.inArt82DoubleWageWindow h m → m < Social.laborLawEffectiveMonth
def tightPre (h : Nat) :=
  ∀ m, SocialTight.inArt82DoubleWageWindow h m → m < SocialTight.laborLawEffectiveMonth

-- Relative windows are portable, calendar comparisons generally are not.
theorem translate (a b k : Nat) (id ok : Bool) :
    (Social.inArt82DoubleWageWindow a (a+k) ↔ Social.inArt82DoubleWageWindow b (b+k)) ∧
    (SocialTight.inArt82DoubleWageWindow a (a+k) ↔
      SocialTight.inArt82DoubleWageWindow b (b+k)) ∧
    month a (a+k) id ok = month b (b+k) id ok := by
  refine ⟨?_,?_,?_⟩
  · unfold Social.inArt82DoubleWageWindow; omega
  · unfold SocialTight.inArt82DoubleWageWindow; omega
  · simp [month]

theorem anchored (a b : Nat) :
    (pre a ↔ tightPre b) ↔ ((a ≤ 24085) ↔ (b ≤ 24085)) := by
  unfold pre tightPre
  rw [(Social.laborContract_art97_month_boundary a).1,
      (SocialTight.laborContract_art97_month_boundary b).1]

def first := 2005 * 12 + 1
def second := 2008 * 12 + 3

theorem twoPeople :
    first = 24061 ∧ second = 24099 ∧ pre 24000 ∧ pre first ∧ tightPre first ∧
    ¬ pre second ∧ ¬ tightPre second ∧
    (∀ k, month 24000 (24000+k) true true = month first (first+k) true true ∧
          month 24000 (24000+k) true true = month second (second+k) true true) := by
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,fun k =>
    ⟨(translate _ _ _ _ _).2.2,(translate _ _ _ _ _).2.2⟩⟩
  · exact (Social.laborContract_art97_month_boundary _).1.mpr (by decide)
  · exact (Social.laborContract_art97_month_boundary _).1.mpr (by decide)
  · exact (SocialTight.laborContract_art97_month_boundary _).1.mpr (by decide)
  · exact fun h => (by decide : ¬ second ≤ 2007 * 12 + 1)
      ((Social.laborContract_art97_month_boundary _).1.mp h)
  · exact fun h => (by decide : ¬ second ≤ 2007 * 12 + 1)
      ((SocialTight.laborContract_art97_month_boundary _).1.mp h)

theorem oneMonthCrossing :
    pre 24085 ∧ ¬ tightPre 24086 ∧
    (∀ k, month 24085 (24085+k) true true = month 24086 (24086+k) true true) := by
  have a : pre 24085 := (Social.laborContract_art97_month_boundary _).1.mpr (by decide)
  exact ⟨a,fun h => (by decide : ¬ ((24085 : Nat) ≤ 24085 ↔ 24086 ≤ 24085))
      ((anchored _ _).mp (iff_of_true a h)),fun k => (translate _ _ _ _ _).2.2⟩

-- The two original dates are positive and negative controls for the same
-- mathematical question. Neither statement determines an individual's claim.
theorem originalWitnesses :
    (∃ m, Social.inArt82DoubleWageWindow first m ∧
      SocialTight.inArt82DoubleWageWindow first m ∧
      m < Social.laborLawEffectiveMonth ∧ m < SocialTight.laborLawEffectiveMonth) ∧
    (∃ m, Social.inArt82DoubleWageWindow second m ∧
      SocialTight.inArt82DoubleWageWindow second m ∧
      Social.laborLawEffectiveMonth ≤ m ∧ SocialTight.laborLawEffectiveMonth ≤ m) := by
  refine ⟨parentNotVacuous _ (by decide),24101,?_⟩
  unfold Social.inArt82DoubleWageWindow SocialTight.inArt82DoubleWageWindow
  decide

end Dates29
