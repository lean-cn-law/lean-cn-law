import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm

/-! 宪法第79至84条。第79条分别规定选举资格和任期；第80条所列行为须有相应机关的决定。 -/
namespace CnLaw.Semantics.Constitution.Presidency
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.ComparisonConditions

/-! ## 形式化模型 -/

def minimumAge : Bound := ⟨.ge,45,.count,⟨"candidate","completed years of age"⟩⟩

def candidate (prcCitizen voteRight standRight : FactStatus) (age : Option Nat) :=
  FactStatus.all [prcCitizen,voteRight,standRight,
    (age.map (fun a => FactStatus.ofBool (minimumAge.holds a))).getD .undetermined]

/-- 这里只核对所引版本第79条第三款明定的连续任职届数；某版未列上限，仍须另查个案资格。 -/
inductive Edition where | enacted1982 | amended2004 | amended2018 deriving DecidableEq, Repr
def consecutiveCeiling : Edition → Option Nat
  | .enacted1982 | .amended2004 => some 2
  | .amended2018 => none

def satisfiesExpressCeiling (e : Edition) (terms : Nat) :=
  (consecutiveCeiling e).map (fun n => decide (terms ≤ n))

abbrev sameTerm := StandingCommitteeTerm.sameTerm

inductive Act where
  | promulgate | appointOrRemove (office : Personnel.Office) | awardHonor | issuePardon
  | announceEmergency | announceWarState | issueMobilization
  deriving DecidableEq, Repr

/-- 证据须针对该行为及其对象，并证明有权机关作出了适用的决定。第80条列出决定机关，具体事项上的权限须另查依据。 -/
def exercise (office : Personnel.Office) (act : Act) (issuer : OrgId)
    (applicableDecision : OrgId → Act → FactStatus) : FactStatus :=
  let listed := match act with
    | .appointOrRemove o => [Personnel.Office.premier,.vicePremier,.stateCouncillor,
        .minister,.commissionDirector,.auditorGeneral,.secretaryGeneral].contains o
    | _ => true
  (FactStatus.ofBool (office == .president && listed && (issuer == npcOrgId || issuer == npcscOrgId))).and
    (applicableDecision issuer act)
inductive ForeignAct where
  | representState | conductStateAffairs | receiveEnvoy | dispatchEnvoy | recallEnvoy
  | ratifyTreaty | abrogateTreaty | ratifyAgreement | abrogateAgreement
  deriving DecidableEq, Repr

/-- 第81条的代表身份、外国相对方及协定重要性均须针对具体对象核定，决定也须适用于该行为。 -/
def foreignPower (office : Personnel.Office) (act : ForeignAct)
    (committeeDecision plenipotentiary concludedWithForeignState important : FactStatus) :=
  (FactStatus.ofBool (office == .president)).and <| match act with
    | .representState | .conductStateAffairs | .receiveEnvoy => .established
    | .dispatchEnvoy | .recallEnvoy => committeeDecision.and plenipotentiary
    | .ratifyTreaty | .abrogateTreaty => committeeDecision.and concludedWithForeignState
    | .ratifyAgreement | .abrogateAgreement => FactStatus.all [committeeDecision,concludedWithForeignState,important]

/-- 第82条区分协助主席工作与受委托代行主席的部分职权。 -/
def assistsPresident (helper recipient : Personnel.Office) := helper == .vicePresident && recipient == .president

def entrustedExercise (office entrustingOffice : Personnel.Office) (entrusted withinPartialScope : FactStatus) :=
  FactStatus.all [.ofBool (office == .vicePresident && entrustingOffice == .president), entrusted, withinPartialScope]

/-- 第83条以新一届全国人大选出的主席、副主席就职作为上一届继续行使职权的终点。 -/
def continuesUntilInauguration (successorElectedByNextNpcAndInOffice : FactStatus) :=
  successorElectedByNextNpcAndInOffice.not

inductive VacancyStep where | viceSucceeds | electVice | electBoth | chairActsTemporarily
  deriving DecidableEq, Repr

/-- 第84条临时代行主席职位者为全国人大常委会委员长；末项输入指主席、副主席均缺位时的补选。 -/
def vacancyStep (step : VacancyStep) (presidentVacant viceVacant electionPending : FactStatus) :=
  match step with
  | .viceSucceeds => presidentVacant.and viceVacant.not
  | .electVice => viceVacant.and presidentVacant.not
  | .electBoth => presidentVacant.and viceVacant
  | .chairActsTemporarily => FactStatus.all [presidentVacant,viceVacant,electionPending]

/-! ## 原文及模型期望 -/

def eligibilityBinding : CnLaw.LawSource.ValueBinding Bound where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"2"⟩
  quotation := "有选举权和被选举权的年满四十五周岁的中华人民共和国公民可以被选为中华人民共和国主席、副主席。"
  expected := minimumAge

def termCeilingBinding : CnLaw.LawSource.ValueBinding (Option Nat) where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨79,0⟩,"3"⟩
  quotation := "中华人民共和国主席、副主席每届任期同全国人民代表大会每届任期相同。"
  expected := consecutiveCeiling .amended2018

/-! ## 模型回归 -/
example : candidate .established .established .established (some 45) = .established := by decide
example : candidate .established .negated .established (some 45) = .negated := by decide
example : consecutiveCeiling .amended2018 = none := by decide

end CnLaw.Semantics.Constitution.Presidency
