import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Semantics.Constitutional.Legislation.Authority

/-!
# 形式化范围：宪法第67条第2、3项（2018年文本，2004年正文核对）。法律类别、闭会及基本原则抵触须外部核定。
-/
namespace CnLaw.Semantics.Constitution.CommitteeLegislation

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.Semantics.Legislation

/-! ## 共用立法动作类型 -/

@[legal_model] inductive Action where | enact | amend | supplement deriving DecidableEq, Repr

/-! ## 第2项：制定、修改其他法律 -/

@[legal_source] def source2018Art67p1Item2 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（二）制定和修改除应当由全国人民代表大会制定的法律以外的其他法律；"

/-- 第二项规定制定和修改应当由全国人大制定的法律以外的其他法律。 -/
@[legal_model] def otherLaw (actor : OrgId) (action : Action) (reservedToNpc : FactStatus) : FactStatus :=
  (FactStatus.ofBool (actor == npcscOrgId && action != .supplement)).and reservedToNpc.not

@[legal_model] def otherLawsModelBinding : LegalModel (OrgId → Action → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art67p1Item2, methods := [.literal]
     conclusion := "制定与修改应由全国人大制定以外的其他法律，不包括第三项的部分补充路径。"
     scopeNote := "只核验明列机关和法律类别；是否为全国人大保留须另核。"
     externalFacts := ["拟议法律是否应当由全国人大制定。"] }, otherLaw⟩

example : otherLaw npcscOrgId .enact .undetermined = .undetermined := by decide

/-! ## 第3项：闭会期间部分补充修改 -/

@[legal_source] def source2018Art67p1Item3 : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨67,0⟩,"1"⟩
  quotation := "（三）在全国人民代表大会闭会期间，对全国人民代表大会制定的法律进行部分补充和修改，但是不得同该法律的基本原则相抵触；"

/-- 第三项限于全国人大闭会期间对其制定的法律作部分补充和修改。是否抵触该法基本原则须另行认定。 -/
@[legal_model] def npcLawChange (actor : OrgId) (action : Action)
    (npcEnacted partialChange recess conflictsWithPrinciples : FactStatus) : FactStatus :=
  FactStatus.all [FactStatus.ofBool (actor == npcscOrgId && action != .enact),
    npcEnacted, partialChange, recess, conflictsWithPrinciples.not]

@[legal_model] def partialNpcLawAmendmentModelBinding : LegalModel (OrgId → Action → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := source2018Art67p1Item3, methods := [.literal]
     conclusion := "闭会期间只对全国人大制定的法律部分补充修改，且不得抵触其基本原则。"
     scopeNote := "四项事实均对应同一法案；不得以缺证认定不抵触。"
     externalFacts := ["全国人大制定、部分变更、闭会及基本原则抵触认定。"] }, npcLawChange⟩

/-- 对两个已知布尔输入复用立法法的计算。这里只证明计算一致，2023年立法法的时间效力另行判断。 -/
private theorem known_partial_bridge (r conflict : Bool) :
    npcLawChange npcscOrgId .amend .established .established (.ofBool r) (.ofBool conflict) =
      .ofBool (art10Authority .standingCommittee (.partialNpcAmendment r (!conflict))) := by
  cases r <;> cases conflict <;> rfl

example : npcLawChange npcscOrgId .amend .established .established .established .undetermined = .undetermined := by decide

end CnLaw.Semantics.Constitution.CommitteeLegislation
