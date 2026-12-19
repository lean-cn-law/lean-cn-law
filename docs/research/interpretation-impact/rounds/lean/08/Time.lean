namespace EventTime
open CnLaw.Semantics.PropertyRenewal

-- Synthetic ordered day units. The constant 1440 is a modelling convention;
-- 'g' is the difference of the two date indices, not elapsed 24-hour periods.
abbrev Minute := Fin 1440
def timing (g : Int) (a b : Minute) : Phase :=
  if (a.val : Int) < 1440*g + b.val then .before
  else if (a.val : Int) = 1440*g + b.val then .atExpiry else .after

def allowed (g : Int) (p : Phase) : Prop :=
  match p with
  | .before => 0 ≤ g
  | .atExpiry => g = 0
  | .after => g ≤ 0
  | .unknown => False

instance (g : Int) (p : Phase) : Decidable (allowed g p) := by
  cases p <;> unfold allowed <;> infer_instance

theorem sound (g : Int) (a b : Minute) : allowed g (timing g a b) := by
  unfold timing
  split
  · change 0 ≤ g
    omega
  · split
    · change g = 0
      omega
    · change g ≤ 0
      omega

theorem complete (g : Int) (p : Phase) (h : allowed g p) :
    ∃ a b, timing g a b = p := by
  cases p with
  | before =>
    change 0 ≤ g at h
    refine ⟨0,1,?_⟩
    have e : (((0 : Minute).val) : Int) < 1440*g + (1 : Minute).val := by
      change 0 < 1440*g + 1
      omega
    exact ite_eq_left e
  | atExpiry =>
    change g = 0 at h
    subst g
    exact ⟨0,0,rfl⟩
  | after =>
    change g ≤ 0 at h
    refine ⟨1,0,?_⟩
    unfold timing
    change (if (1 : Int) < 1440*g + 0 then Phase.before
      else if 1 = 1440*g + 0 then Phase.atExpiry else Phase.after) = _
    split <;> first | omega | split <;> first | omega | rfl
  | unknown => exact False.elim h

theorem exactly (g : Int) (p : Phase) : allowed g p ↔ ∃ a b, timing g a b = p := by
  constructor
  · exact complete g p
  · rintro ⟨a,b,rfl⟩
    exact sound _ _ _

inductive Period where | statutory | agreedOne | agreedZero
  deriving DecidableEq, Repr
def period : Period → NoticePeriod
  | .statutory => .statutory
  | .agreedOne => .agreed 1
  | .agreedZero => .agreed 0

def row (g : Int) (p : Phase) (t : Period) : RefusalCase :=
  { refusalBase with
    noticePhase := p
    period := period t
    noticeLeadDays := some g }

def norm (g : Int) : Int := if g < 0 then -1 else if g = 0 then 0 else if g < 90 then 1 else 90

def answer (g : Int) (p : Phase) (t : Period) :=
  (refusalNotice (row g p t),refusalNoticeAlternative (row g p t))

theorem sameZone (g : Int) (p : Phase) : allowed (norm g) p ↔ allowed g p := by
  cases p <;> by_cases h : g < 0 <;> by_cases e : g = 0 <;> by_cases k : g < 90 <;>
    simp [allowed,norm,h,e,k] <;> omega

theorem coreEq (g : Int) (p : Phase) (t : Period) :
    refusalNoticeCore (row (norm g) p t) = refusalNoticeCore (row g p t) := by
  have eq (m : Int) (valid : m = 0 ∨ m = 1 ∨ m = 90) : m ≤ norm g ↔ m ≤ g := by
    unfold norm
    split <;> first | omega | split <;> first | omega | split <;> omega
  cases t <;> simp [refusalNoticeCore,row,period,leadCheck,refusalDays,NoticePeriod.basis,refusalBase,
    eq 90 (by decide),eq 0 (by decide),eq 1 (by decide)]

theorem answersEq (g : Int) (p : Phase) (t : Period) :
    answer (norm g) p t = answer g p t := by
  have e : norm g = 0 ↔ g = 0 := (sameZone g .atExpiry)
  have cond : ((row (norm g) p t).period = .agreed 0 ∧
        (row (norm g) p t).noticeLeadDays = some 0) ↔
      ((row g p t).period = .agreed 0 ∧ (row g p t).noticeLeadDays = some 0) := by
    simp [row,e]
  unfold answer refusalNoticeAlternative refusalNotice
  simp only [cond,coreEq]
  rfl

theorem finiteTest (g : Int) (p : Phase) (t : Period) (h : allowed g p) :
    ∃ d ∈ ([-1,0,1,90] : List Int), (∃ a b, timing d a b = p) ∧ answer d p t = answer g p t := by
  refine ⟨norm g,?_,complete _ _ ((sameZone g p).mpr h),answersEq _ _ _⟩
  by_cases h : g < 0 <;> by_cases e : g = 0 <;> by_cases k : g < 90 <;>
    simp [norm,h,e,k] <;> omega

theorem sameDate :
    answer 0 (timing 0 0 1) .agreedZero = (.yes,.yes) ∧
    answer 0 (timing 0 1 1) .agreedZero = (.no,.yes) ∧
    answer 0 (timing 0 2 1) .agreedZero = (.no,.no) := by decide

theorem missingOrder : answer 0 .unknown .agreedZero = (.unknown,.unknown) := by decide

-- This target behaves just like the strict test on the old representative set.
def earlierDateOnly (g : Int) (p : Phase) (t : Period) :=
  if 0 < g then refusalNotice (row g p t) else Evidence.no

theorem coarseMiss :
    (∀ pair ∈ ([(90,.before),(1,.before),(0,.atExpiry),(-1,.after)] : List (Int × Phase)),
      earlierDateOnly pair.1 pair.2 .agreedZero = (answer pair.1 pair.2 .agreedZero).1) ∧
    earlierDateOnly 0 .before .agreedZero ≠ (answer 0 .before .agreedZero).1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  decide
end EventTime

#print axioms EventTime.sound
#print axioms EventTime.complete
#print axioms EventTime.exactly
#print axioms EventTime.sameZone
#print axioms EventTime.coreEq
#print axioms EventTime.answersEq
#print axioms EventTime.finiteTest
#print axioms EventTime.sameDate
#print axioms EventTime.missingOrder
#print axioms EventTime.coarseMiss
