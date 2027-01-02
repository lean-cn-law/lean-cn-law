import CnLaw.Examples.GovernmentProcurement.Real.Round3A

/- Conditional results of the pinned model. No conclusion that a particular
   delivery date or liability reading is legally correct. -/
namespace JMTime
open RuleGauge RuleGauge.Real RuleGauge.Contest RuleGauge.Formal.ContestCore

-- The same calendar and the same objection receipt feed both judgements.
-- The answer can come on the filing day, provided it was unavailable at filing.
theorem after_deadline {cal : Calendar} {z : Complaint} {c : Cure}
    {k : Knowledge} {p : PriorLetter} {ans : Nat}
    (ad : intake cal z c k p = .accept)
    (silent : z.hasAnswer = false) (order : z.filed.day ≤ ans) :
    ∃ d, due cal z.prior.filed.received .reply = some d ∧ d < ans := by
  obtain ⟨_, _, _, _, d, _, hd, _, start, _⟩ := intake_gate ad
  simp [complaintStart, silent] at start
  exact ⟨d, hd, by omega⟩

theorem routes {cal : Calendar} {z : Complaint} {c : Cure}
    {k : Knowledge} {p : PriorLetter} {ans : Nat}
    (ad : intake cal z c k p = .accept)
    (silent : z.hasAnswer = false) (order : z.filed.day ≤ ans)
    (today : Nat) (explained serious : Bool) :
    unansweredWarn cal z.prior.filed.received today (some ans) explained serious = some true ∧
    unansweredWarn cal z.prior.filed.received today (some ans) explained serious .order36 = none := by
  obtain ⟨d, hd, late⟩ := after_deadline ad silent order
  have overdueYes : overdue cal .challenge z.prior.filed.received today (some ans) = some true := by
    simp [overdue, Query.task, hd, late]
  constructor
  · rw [reg68_warn_iff_overdue]
    exact overdueYes
  · simp [unansweredWarn, unanswered36, overdueYes]

theorem calendar_required {cal : Calendar} {z : Complaint}
    (noEnd : due cal z.prior.filed.received .reply = none) (today ans : Nat) :
    intake cal z ≠ .accept ∧
    unansweredWarn cal z.prior.filed.received today (some ans) false false = none := by
  constructor
  · intro h
    obtain ⟨_, _, _, _, _, _, hd, _⟩ := intake_gate h
    rw [noEnd] at hd
    contradiction
  · rw [reg68_warn_iff_overdue]
    simp [overdue, Query.task, noEnd]

abbrev dropDay := ord 2023 2 26
abbrev foundDay := ord 2023 3 14
abbrev rulingDay := ord 2023 4 28

theorem every_receipt (recDay : Nat) (ad : intake y2023.cal (jm7 recDay) = .accept)
    (explained serious : Bool) :
    unansweredWarn y2023.cal recDay rulingDay (some foundDay) explained serious = some true ∧
    unansweredWarn y2023.cal recDay rulingDay (some foundDay) explained serious .order36 = none := by
  exact routes (ans := foundDay) ad (by rfl) (by change ord 2023 3 13 ≤ foundDay; decide) rulingDay explained serious

theorem no_concurrent_no_warning :
    ¬ ∃ r, intake y2023.cal (jm7 r) = .accept ∧
      unansweredWarn y2023.cal r rulingDay (some foundDay) false false = some false := by
  rintro ⟨d, ad, no⟩
  have h := (every_receipt d ad false false).1
  exact (by decide : (some false : Option Bool) ≠ some true) (no.symm.trans h)

-- The implication is inhabited. Mixing dates creates an unattainable pair.
theorem two_dates :
    intake y2023.cal (jm7 dropDay) = .accept ∧
    unansweredWarn y2023.cal dropDay rulingDay (some foundDay) false false = some true ∧
    unansweredWarn y2023.cal dropDay rulingDay (some foundDay) false false .order36 = none ∧
    intake y2023.cal (jm7 foundDay) = .early ∧
    unansweredWarn y2023.cal foundDay rulingDay (some foundDay) false false = some false := by
  obtain ⟨_, ad, warn, early, no⟩ := n3ca04_jm_receipt_split
  exact ⟨ad, warn, (every_receipt _ ad false false).2, early, no⟩

-- Synthetic control: a timely answer known before filing and dissatisfaction.
def timely : Complaint := { jm7 dropDay with response := some (ord 2023 3 7), dissatisfied := true }

theorem answered_control :
    timely.hasAnswer = true ∧ intake y2023.cal timely = .accept ∧
    unansweredWarn y2023.cal dropDay rulingDay (some (ord 2023 3 7)) false false = some false := by
  decide +kernel

-- Stronger counterexample: same-day answer on the deadline, all other
-- chronological assumptions of 'routes' still true except 'silent'.
def atLimit : Complaint := { timely with filed := ⟨ord 2023 3 7, none⟩ }

theorem silent_needed :
    atLimit.hasAnswer = true ∧ atLimit.filed.day ≤ ord 2023 3 7 ∧
    intake y2023.cal atLimit = .accept ∧
    unansweredWarn y2023.cal dropDay rulingDay (some (ord 2023 3 7)) false false = some false := by
  decide +kernel

theorem missing_horizon :
    intake [] (jm7 dropDay) ≠ .accept ∧
    unansweredWarn [] dropDay rulingDay (some foundDay) false false = none := by
  exact calendar_required (z := jm7 dropDay) (cal := []) (by decide) _ _

end JMTime
