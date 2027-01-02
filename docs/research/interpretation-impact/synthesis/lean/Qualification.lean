import Base

/- Distinguish the fact being checked, the duty to notify, the action
   taken in this tender and the period to which a separate bar applies. -/
namespace S3Qual
open RuleGauge RuleGauge.Route RuleGauge.Contest

def entry (screened passed changed agent buyer proxy : Bool) : QualificationChange :=
  ⟨screened && passed,changed,buyer,proxy,agent⟩

theorem notice_bridge (screened passed changed agent buyer proxy checked : Bool) :
    recheck screened passed changed agent buyer proxy checked =
    ((screened || checked) && !(failedNotice (entry screened passed changed agent buyer proxy))) := by
  simp [recheck,entry,failedNotice]

theorem notice_alone (screened passed changed agent buyer proxy : Bool) (g : Nat)
    (s k : Bool) :
    (supplier [] (entry screened passed changed agent buyer proxy) g s k).invalid = true ↔
      screened = true ∧ passed = true ∧ changed = true ∧
        ¬(buyer = true ∧ (agent = true → proxy = true)) := by
  rw [invalidity_iff]
  cases agent <;> cases buyer <;> simp [entry,failedNotice,and_assoc]

theorem not_equivalent :
    recheck false false false true false false false = false ∧
    failedNotice (entry false false false true false false) = false ∧
    failedNotice (entry true true true false true false) = false ∧
    failedNotice (entry true true true true true false) = true := by decide

theorem vote_iff (s : Supplier) (sub rev : Nat) (rs : List Party.Record) (b : Bool) :
    Party.qualifiedFor s sub rev rs = some b ↔
    Party.qualifiedAt s sub rs = some b ∧ Party.qualifiedAt s rev rs = some b := by
  constructor
  · exact Party.qualifiedFor_sound s sub rev rs b
  · rintro ⟨a,c⟩
    simp [Party.qualifiedFor,a,c]

theorem not_negative (s : Supplier) (sub rev : Nat) (rs : List Party.Record)
    (h : Party.qualifiedAt s sub rs ≠ Party.qualifiedAt s rev rs) :
    Party.qualifiedFor s sub rev rs = none := by
  cases t : Party.qualifiedFor s sub rev rs with
  | none => rfl
  | some b =>
    obtain ⟨a,c⟩ := (vote_iff ..).mp t
    exact (h (a.trans c.symm)).elim

theorem same_responsible (a b : Supplier) (diff : a.id ≠ b.id)
    (same : a.head = b.head) (sole : Bool) :
    related a b = true ∧
    Party.contractClear sole [.single a,.single b] = false := by
  have h : related a b = true := by simp [related,diff,same]
  exact ⟨h,by simp [Party.contractClear,Party.anyPair,Party.memberRelated,Party.Bid.members,h]⟩

-- A separate final sanction has its own addressee and time interval.
-- Do not feed an end date to Supplier.basic before the order takes effect.
structure Bar where
  who : Nat
  first : Nat
  stop : Nat

def applies (b : Bar) (s : Supplier) (t : Nat) :=
  s.id = b.who ∧ b.first ≤ t ∧ t < b.stop

def atDate (b : Bar) (s : Supplier) (t : Nat) : Bool :=
  if s.id = b.who ∧ b.first ≤ t ∧ t < b.stop then
    ({s with barredUntil := some b.stop}).basic t
  else s.basic t

theorem bar_changes (b : Bar) (s : Supplier) (t : Nat) :
    s.basic t ≠ atDate b s t ↔ s.basic t = true ∧ applies b s t := by
  unfold atDate applies
  split
  next h =>
    rw [ban_blocks _ _ _ h.2.2]
    simp [h]
  next h => simp [h]

theorem no_backdate (b : Bar) (s : Supplier) (t : Nat)
    (notYet : t < b.first) (valid : s.basic t = true) (order : b.first < b.stop) :
    atDate b s t = true ∧ ({s with barredUntil := some b.stop}).basic t = false := by
  exact ⟨by simp [atDate,Nat.not_le.mpr notYet,valid],
    ban_blocks _ _ _ (Nat.lt_trans notYet order)⟩

theorem expiration_only (b : Bar) (s : Supplier) (t : Nat)
    (done : b.stop ≤ t) (p : Penalty) (m : p ∈ s.independentPenalties3y)
    (major : p.major = true) : atDate b s t = false := by
  simp [atDate,Nat.not_lt.mpr done,independent_record_blocks s t p m major]

theorem old_direct_bar (s : Supplier) (d stop : Nat) (h : stop ≤ d) :
    ({s with barredUntil := some stop}).basic d =
      ({s with barredUntil := none}).basic d := expired_restores s d stop h

theorem filing_and_bid :
    (supplier [.falseBid true] {} 0 false false).invalid = true ∧
    (supplier [.falseBid false] {} 0 false false).invalid = false ∧
    (supplier [] (entry true true true true true false) 0 false false).invalid = true ∧
    (supplier [] (entry true true true true true false) 0 false false).exclusion = none := by
  decide

end S3Qual
