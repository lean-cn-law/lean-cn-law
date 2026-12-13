import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Congress

/-! 2018年修正宪法第62条第1至3项及第64条。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.LegislativePowers

/-! ## 已核对法源 -/

@[legal_source] def source2018Art62p1Item1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（一）修改宪法；"

@[legal_source] def source2018Art62p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（二）监督宪法的实施；"

@[legal_source] def source2018Art62p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨62,0⟩,"1"⟩
  quotation := "（三）制定和修改刑事、民事、国家机构的和其他的基本法律；"

@[legal_source] def source2018Art64p1 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨64,0⟩,"1"⟩
  quotation := "宪法的修改，由全国人民代表大会常务委员会或者五分之一以上的全国人民代表大会代表提议，并由全国人民代表大会以全体代表的三分之二以上的多数通过。"

@[legal_source] def source2018Art64p2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨64,0⟩,"2"⟩
  quotation := "法律和其他议案由全国人民代表大会以全体代表的过半数通过。"

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_model] inductive Function where
  | amendConstitution | superviseImplementation | enactBasicLaw | amendBasicLaw
  deriving DecidableEq, Repr

/-- 此处识别本条明列的职权主体。第67条另行规定常委会的监督权；议案是否属于基本法律须另行认定。 -/
@[legal_model] def holder (_ : Function) := orgIdOfBody .npc

/-- 第64条的修宪提议与临时会议提议虽可复用比例计算，法律事件各异。首项输入指常委会实际提出修宪提议。 -/
@[legal_model] def amendmentProposal (committeeProposes : Bool) (deputies total : Nat) : Bool :=
  committeeProposes || (total > 0 && deputies ≤ total && 5 * deputies ≥ total)

@[legal_model] inductive Motion where
  | constitutionalAmendment | lawOrOtherBill
  deriving DecidableEq, Repr

@[legal_model] def adoptedByVote (motion : Motion) (actor : OrgId) (yes total : Nat) : Bool :=
  some actor == orgIdOfBody .npc && total > 0 && yes ≤ total &&
    match motion with
    | .constitutionalAmendment => 3 * yes ≥ 2 * total
    | .lawOrOtherBill => 2 * yes > total


/-! ## 法源与实质模型绑定 -/

@[legal_model] def legislativeFunctionsModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art62p1Item1, methods := [.literal]
      conclusion := "全国人大修改宪法、监督实施，并制定修改基本法律。"
      scopeNote := "基本法律性质和具体程序须另查。"
      supporting := [⟨source2018Art62p1Item2,.relatedProvision,"同一判断所涉独立条文。"⟩, ⟨source2018Art62p1Item3,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((holder))

@[legal_model] def amendmentProposalModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art64p1, methods := [.literal]
      conclusion := "常委会提出或五分之一以上代表提议修宪。"
      scopeNote := "分母为全体代表，提议与表决通过分开。" }
    ((amendmentProposal))

@[legal_model] def adoptionVoteModelBinding :=
  CnLaw.LegalModel.mk
    { source := source2018Art64p1, methods := [.literal]
      conclusion := "修宪须全体代表三分之二以上，法律及其他议案须全体代表过半数。"
      scopeNote := "只核验赞成票法定门槛，不等于会议出席条件或程序合法。"
      supporting := [⟨source2018Art64p2,.relatedProvision,"同一判断所涉独立条文。"⟩] }
    ((adoptedByVote))

end CnLaw.Semantics.Constitution.LegislativePowers
