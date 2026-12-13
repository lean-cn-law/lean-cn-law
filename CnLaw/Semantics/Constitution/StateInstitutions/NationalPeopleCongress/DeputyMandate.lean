import CnLaw.Kernel.LawSource
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers

/-! 宪法第75至78条。各谓词核对明文规定的范围；个人身份、实际事件及适用的法定程序须有外部认定。 -/
namespace CnLaw.Semantics.Constitution.DeputyMandate
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

/-! ## 形式化模型 -/

inductive Conduct where | speech | vote | other deriving DecidableEq, Repr
def meetingProtection (deputy atNpcMeeting : FactStatus) (act : Conduct) :=
  FactStatus.all [deputy, atNpcMeeting, .ofBool (act != .other)]

inductive Duty where
  | observeConstitutionAndLaw | preserveStateSecrets | assistImplementation
  | contactElectingUnit | contactPeople | hearViewsAndRequests | conveyViewsAndRequests | striveToServe
  deriving DecidableEq, Repr

/-- 第76条“在生产、工作和社会活动中”的限定对应协助宪法和法律实施。 -/
def dutyApplies (d : Duty) (deputy inOwnProductionWorkOrSocialActivity : FactStatus) :=
  if d == .assistImplementation then deputy.and inOwnProductionWorkOrSocialActivity else deputy

def supervision (isDeputy electedByThisUnit : FactStatus) := isDeputy.and electedByThisUnit
def mayRecall (isDeputy electedByThisUnit applicableProcedureSatisfied : FactStatus) :=
  (supervision isDeputy electedByThisUnit).and applicableProcedureSatisfied

inductive StatutorySubject where | organization | workingProcedure | other deriving DecidableEq, Repr
/-- 第78条指向法律规定，须核对适用于具体组织安排或工作程序的法律条款。 -/
def statutoryBasis (organ : OrgId) (s : StatutorySubject) (applicableLaw : FactStatus) :=
  (FactStatus.ofBool ((organ == npcOrgId || organ == npcscOrgId) && s != .other)).and applicableLaw

/-! ## 原文及模型期望 -/

def speechVoteBinding : CnLaw.LawSource.ValueBinding (FactStatus → FactStatus → Conduct → FactStatus) where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨75,0⟩,"1"⟩
  quotation := "全国人民代表大会代表在全国人民代表大会各种会议上的发言和表决，不受法律追究。"
  expected := meetingProtection

end CnLaw.Semantics.Constitution.DeputyMandate
