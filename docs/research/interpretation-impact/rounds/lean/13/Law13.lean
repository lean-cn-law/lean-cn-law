namespace Law13
open Loop
open CnLaw.Semantics.SpousalJointDebt

-- A laboratory wrapper around one evidentiary input. No actual legal
-- inference from circular reference is assumed.
open Classical in
noncomputable def packet (p : Prop) : Article1064Facts :=
  .individualBeyondDailyNeeds ⟨.notProven, if p then .proven else .pending, .notProven⟩
def joint (p : Prop) := assess (packet p) .noExclusion = .supported
theorem jointIff (p : Prop) : joint p ↔ p := by
  by_cases a : p <;> simp [joint,packet,assess,a]
theorem pendingOnly (p : Prop) (n : ¬p) : assess (packet p) .noExclusion = .evidencePending := by
  simp [assess,packet,n]
theorem override (r : Article34Ground) (f : Article1064Facts) :
    assess f (.applies r) = .excluded r := rfl
theorem signatures (u : CommonIntent) : assess (.commonIntent u) .noExclusion = .supported := rfl

def echo (base : Region Bool) : Step Bool :=
  fun x i => joint (base i ∨ x (!i))
theorem echoMono (base : Region Bool) : Mono (echo base) := by
  intro x y le i v
  apply (jointIff _).mpr
  exact ((jointIff _).mp v).imp_right (le _)
theorem echoExact (base : Region Bool) (i : Bool) :
    mu (echo base) i ↔ base i ∨ base (!i) := by
  constructor
  · intro h
    apply h (fun k => base k ∨ base (!k))
    intro k v
    rcases (jointIff _).mp v with p|q
    · exact .inl p
    · simpa using q.symm
  · intro src x cl
    rcases src with u|u
    · exact cl i ((jointIff _).mpr (.inl u))
    · exact cl i ((jointIff _).mpr (.inr (cl (!i) ((jointIff _).mpr (.inl u)))))
theorem stale : (∀ i, echo (fun _ => False) (fun _ => True) i) ∧
    ∀ i, ¬mu (echo (fun _ => False)) i := by
  exact ⟨fun i => (jointIff _).mpr (.inr trivial),fun i => by simp [echoExact]⟩

-- With only diagonal facts legal, no one-coordinate edit can move at all.
def valid (v : Bool → Bool) := v true = v false
theorem diagonal :
    (∀ x y, valid x → valid y → ∀ i : Bool, (∀ j, j ≠ i → x j = y j) → x true = y true) ∧
    (∃ x y, valid x ∧ valid y ∧ x true ≠ y true) := by
  constructor
  · intro x y a b i keep
    cases i
    · exact keep true (by decide)
    · exact a.trans ((keep false (by decide)).trans b.symm)
  · exact ⟨fun _ => true,fun _ => false,rfl,rfl,by decide⟩

open CnLaw.Semantics.WorkInjuryDisabilityGrant
theorem gradeDelta (g : Grade) (w u a b : Nat) :
    grantFifths g w a = grantFifths g u b ↔ baseFifths w a = baseFifths u b := by
  have pos : 0 < g.months := by cases g <;> decide
  exact ⟨fun e => Nat.eq_of_mul_eq_mul_left pos e, fun e => by simp [grantFifths,e]⟩
theorem floor (g : Grade) (w u a : Nat) (hw : 5*w ≤ 3*a) (hu : 5*u ≤ 3*a) :
    grantFifths g w a = grantFifths g u a := by
  apply (gradeDelta g w u a a).mpr
  unfold baseFifths
  omega
theorem areaNeeded :
    grantFifths .ten 400000 500000 = grantFifths .ten 400000 600000 ∧
    grantFifths .ten 400000 600000 ≠ grantFifths .ten 400000 800000 ∧
    CnLaw.Semantics.WorkInjuryDisabilityGrant.assess (some .ten) (some 400000) none = none := by decide

open CnLaw.Semantics.CriminalProbation
theorem during (t : Term) (c : Crime) (b : Bool) :
    CnLaw.Semantics.CriminalProbation.assess t b (.crime c) = .revokeJudgeCombine69 .newOffence ↔
    t.finalAt ≤ c.act ∧ c.act ≤ t.last := by
  simp [CnLaw.Semantics.CriminalProbation.assess,inside]
  split <;> simp_all
theorem outsideNew (t : Term) (c : Crime) (b : Bool)
    (old : c.act < t.pronounced) (openCase : c.unadjudicated = true) :
    CnLaw.Semantics.CriminalProbation.assess t b (.crime c) = .revokeJudgeCombine69 .omittedOffence ↔
    t.finalAt ≤ c.found ∧ c.found ≤ t.last := by
  have z := t.ordered
  have h : ¬t.finalAt ≤ c.act := by omega
  simp [CnLaw.Semantics.CriminalProbation.assess,inside,old,openCase,h]

def trial : Term := ⟨5,7,10,by decide,by decide⟩
def result (e : Crime) := CnLaw.Semantics.CriminalProbation.assess trial true (.crime e)
theorem controlRead :
    result ⟨8,10,true,by decide⟩ = result ⟨8,11,true,by decide⟩ ∧
    result ⟨4,10,true,by decide⟩ ≠ result ⟨4,11,true,by decide⟩ := by decide
end Law13

#print axioms Law13.jointIff
#print axioms Law13.pendingOnly
#print axioms Law13.override
#print axioms Law13.signatures
#print axioms Law13.echoMono
#print axioms Law13.echoExact
#print axioms Law13.stale
#print axioms Law13.diagonal
#print axioms Law13.gradeDelta
#print axioms Law13.floor
#print axioms Law13.areaNeeded
#print axioms Law13.during
#print axioms Law13.outsideNew
#print axioms Law13.controlRead
