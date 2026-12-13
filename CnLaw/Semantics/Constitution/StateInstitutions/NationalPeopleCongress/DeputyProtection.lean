import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-! 2018年修正宪法第74条。代表身份及逮捕或刑事审判事实由调用方核定；此处只判断本条所规定的保障。 法源：https://www.cac.gov.cn/2018-03/22/c_1122572643.htm -/
namespace CnLaw.Semantics.Constitution.DeputyProtection

open CnLaw.Organization

/-! ## 法源声明 -/

@[legal_source] def protectionSource : CnLaw.LawSource.SourceText where
  provision := ⟨.registered "cn_01_001","2018-03-11",⟨74,0⟩,"1"⟩
  quotation := "全国人民代表大会代表，非经全国人民代表大会会议主席团许可，在全国人民代表大会闭会期间非经全国人民代表大会常务委员会许可，不受逮捕或者刑事审判。"

/-! ## 形式化模型 -/

@[legal_model] inductive Session where
  | sitting | recess
  deriving DecidableEq, Repr

/-- 许可证据须针对本次措施及该名代表。 -/
@[legal_model] def protectionApplies (session : Session) (presidium standingCommittee : FactStatus) : FactStatus :=
  match session with
  | .sitting => presidium.not
  | .recess => standingCommittee.not

/-! ## 原文及模型期望 -/

@[legal_model] def protectionBinding :=
  CnLaw.LegalModel.mk
    { source := protectionSource, methods := [.literal]
      conclusion := "人大开会期间须主席团许可，闭会期间须常委会许可，否则代表不受逮捕或刑事审判。"
      scopeNote := "许可须针对该代表及措施；未知许可不作否定认定。" }
    ((protectionApplies))

end CnLaw.Semantics.Constitution.DeputyProtection
