import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国企业国有资产法》第70条、第71条、第72条 ·
委派股东代表与董监高国有资产损失赔偿责任、收入追缴、
重大损失免职与恶意串通交易无效

2008-10-28 第十一届全国人大常委会第五次会议通过，
2009-05-01 施行，全法共77条，施行以来未修正。
原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Economic.S042，S042 版本标注 .inForce）。

本专题只核三处，均属第八章法律责任：
第70条委派股东代表未按指示履职造成国有资产损失的赔偿责任，
并国家工作人员处分；第71条董监高七类行为之一造成损失的赔偿责任
（第1款）、因该行为取得收入的追缴或归企业（第2款）、
造成重大损失的依法免职（第3款）；第72条关联交易与国资转让中
恶意串通损害国资权益的交易无效。

既有登记第5、19、25、31、34、45、47、48、49、50、53、54、55、
56、73、76条不重证（第73条禁入阶梯已由其他专题覆盖，本专题只
处理第71条责任与第72条效力，不重证禁入）。

反隐藏冲突处理：范围外（主体不符）一律返回未定（undetermined），
不编码为责任否定；「造成国有资产损失」是赔偿责任的成立要件，
未造成损失时责任不成立，与主体未定严格区分。第71条第1款七类
行为中第七项为「其他违反法律、行政法规和企业章程执行职务行为」
的开放兜底，枚举仅作外部事实列示，不在模型内穷尽为封闭集合；
「并依法给予处分」以国家工作人员身份与责任成立为前提，属羁束
义务，与赔偿责任分列。第71条第2款收入追缴不以损失为要件，与
第1款赔偿责任相互独立。第72条交易无效是三要件的合取，任一要件
被否定即不触发（negated 主导 and），未定只在可能影响结果时传播。
三值语义按 Organization.FactStatus 强克莱尼语义（negated 主导 and、
established 主导 or），未定分支不臆断为否定或确立。
-/

namespace CnLaw.Semantics.Economic.StateOwnedAssets.LiabilityAndTransactionValidity
open CnLaw CnLaw.Organization

/-- 第70条委派股东代表责任：仅判断主体为委派股东代表时的责任，
主体不符（含未定）返回未定（本条不适用），不编码为责任否定。
三个条件——委派股东代表身份、未按指示履职、造成国有资产损失——
按法条为合取；「并依法给予处分」为羁束义务，以国家工作人员身份、
责任成立为前提，作为独立结果字段分列。 -/
@[legal_model] structure RepresentativeLiabilityResult where
  compensation : FactStatus
  disciplinarySanction : FactStatus

@[legal_source] def srcArt70 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 70, "1"⟩
  quotation := "履行出资人职责的机构委派的股东代表未按照委派机构的指示履行职责，造成国有资产损失的，依法承担赔偿责任"

@[legal_source] def srcArt70Discipline : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 70, "1"⟩
  quotation := "属于国家工作人员的，并依法给予处分。"

@[legal_model] def representativeLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      RepresentativeLiabilityResult) :=
  ⟨{ source := srcArt70
     methods := [.literal]
     supporting := [⟨srcArt70Discipline, .companionNorm,
       "国家工作人员并依法给予处分，以责任成立与国家工作人员身份为前提。"⟩]
     conclusion := "委派股东代表未按委派机构指示履行职责并造成国有资产损失时，依法承担赔偿责任；属国家工作人员的并依法给予处分。"
     scopeNote := "只核第70条责任成立要件与国家工作人员处分；指示内容、损失数额、处分种类不在模型内。主体不符时返回未定，不编码为不承担责任。"
     assumptions := ["以有限类型表示委派代表身份与履职状态的具体认定由外部事实核定。"]
     externalFacts := ["所核主体是否为履行出资人职责机构委派的股东代表",
       "是否未按照委派机构的指示履行职责",
       "是否造成国有资产损失",
       "责任主体是否属于国家工作人员"] },
   fun appointedRepresentative breachOfInstruction stateLoss stateFunctionary =>
     match appointedRepresentative with
     | .established =>
       let liability := breachOfInstruction.and stateLoss
       ⟨liability, liability.and stateFunctionary⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem representativeLiability_established_iff (a b c : FactStatus) :
    (representativeLiability.expected a b c .established).compensation =
        .established ↔ a = .established ∧ b = .established ∧
          c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem representativeLiability_discipline_needs_both (b c d : FactStatus) :
    (representativeLiability.expected .established b c d).disciplinarySanction =
        .established ↔ b = .established ∧ c = .established ∧
          d = .established := by
  cases b <;> cases c <;> cases d <;> decide

theorem representativeLiability_no_loss_no_compensation (b d : FactStatus) :
    (representativeLiability.expected .established b .negated d).compensation =
        .negated ∧
      (representativeLiability.expected .established b .negated d).disciplinarySanction =
        .negated := by
  cases b <;> cases d <;> decide

theorem representativeLiability_outside_scope_undetermined (b c d : FactStatus) :
    (representativeLiability.expected .negated b c d).compensation = .undetermined ∧
      (representativeLiability.expected .undetermined b c d).disciplinarySanction =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第71条第1款董监高赔偿责任：七类行为之一（含第七项开放兜底）
与造成国有资产损失合取；主体为董监高是明示入参，主体不符返回未定。
国家工作人员处分作为独立结果字段，以责任成立与身份为前提。 -/
@[legal_model] structure ManagerLiabilityResult where
  compensation : FactStatus
  disciplinarySanction : FactStatus

@[legal_source] def srcArt71p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 71, "1"⟩
  quotation := "国家出资企业的董事、监事、高级管理人员有下列行为之一，造成国有资产损失的，依法承担赔偿责任"

@[legal_source] def srcArt71p1Discipline : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 71, "1"⟩
  quotation := "属于国家工作人员的，并依法给予处分："

@[legal_model] def managerBreachLiability :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      ManagerLiabilityResult) :=
  ⟨{ source := srcArt71p1
     methods := [.literal]
     supporting := [⟨srcArt71p1Discipline, .companionNorm,
       "国家工作人员并依法给予处分，以责任成立与国家工作人员身份为前提。"⟩]
     conclusion := "董监高有第71条第1款所列行为之一并造成国有资产损失的，依法承担赔偿责任；属国家工作人员的并依法给予处分。"
     scopeNote := "只核责任成立要件与处分；七类行为的具体认定、损失数额、处分种类由外部核定。第七项开放兜底不在此穷尽。"
     assumptions := ["七类行为以外部事实的合取状态抽象为单一 FactStatus 入参。"]
     externalFacts := ["所核主体是否为国家出资企业董监高",
       "是否存在第71条第1款所列行为之一（含第七项开放兜底）",
       "是否造成国有资产损失",
       "责任主体是否属于国家工作人员"] },
   fun isManager listedMisconduct stateLoss stateFunctionary =>
     match isManager with
     | .established =>
       let liability := listedMisconduct.and stateLoss
       ⟨liability, liability.and stateFunctionary⟩
     | _ => ⟨.undetermined, .undetermined⟩⟩

theorem managerBreachLiability_established_iff (a b c : FactStatus) :
    (managerBreachLiability.expected a b c .established).compensation =
        .established ↔ a = .established ∧ b = .established ∧
          c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem managerBreachLiability_no_loss_no_compensation (b d : FactStatus) :
    (managerBreachLiability.expected .established b .negated d).compensation =
        .negated := by
  cases b <;> cases d <;> decide

theorem managerBreachLiability_misconduct_negated_blocks (c d : FactStatus) :
    (managerBreachLiability.expected .established .negated c d).compensation =
        .negated := by
  cases c <;> cases d <;> decide

theorem managerBreachLiability_outside_scope_undetermined (b c d : FactStatus) :
    (managerBreachLiability.expected .negated b c d).compensation = .undetermined ∧
      (managerBreachLiability.expected .undetermined b c d).disciplinarySanction =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第71条第2款收入追缴：因前款所列行为取得收入的，依法追缴或归
国家出资企业所有。此责任不以「造成损失」为要件，与第1款赔偿
责任独立成立；主体为董监高是明示入参，主体不符返回未定。 -/
@[legal_source] def srcArt71p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 71, "2"⟩
  quotation := "国家出资企业的董事、监事、高级管理人员因前款所列行为取得的收入，依法予以追缴或者归国家出资企业所有。"

@[legal_model] def illgottenIncomeRecovery :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt71p2
     methods := [.literal]
     conclusion := "董监高因第71条第1款所列行为取得的收入，依法予以追缴或者归国家出资企业所有；不以造成损失为前提。"
     scopeNote := "只核收入追缴或归企业的成立条件；收入数额、追缴程序不在模型内。与第1款赔偿责任独立。"
     externalFacts := ["所核主体是否为董监高",
       "是否因第71条第1款所列行为取得收入"] },
   fun isManager listedActIncome =>
     match isManager with
     | .established => listedActIncome
     | _ => .undetermined⟩

theorem illgottenIncomeRecovery_established_iff (a : FactStatus) :
    illgottenIncomeRecovery.expected .established a = .established ↔
      a = .established := by
  cases a <;> decide

theorem illgottenIncomeRecovery_independent_of_loss (a : FactStatus) :
    illgottenIncomeRecovery.expected .established a = a := by
  cases a <;> rfl

theorem illgottenIncomeRecovery_outside_scope_undetermined :
    illgottenIncomeRecovery.expected .negated .established = .undetermined ∧
      illgottenIncomeRecovery.expected .undetermined .established = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第71条第3款重大损失免职：履行出资人职责机构任命或建议任命的
董监高有第1款行为之一并造成国有资产重大损失的，由该机构依法
予以免职或提出免职建议。本款为羁束义务（「由……依法予以免职」），
以重大损失（而非第1款的一般损失）为门槛；主体由该机构任命为
明示入参，主体不符返回未定。 -/
@[legal_source] def srcArt71p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 71, "3"⟩
  quotation := "履行出资人职责的机构任命或者建议任命的董事、监事、高级管理人员有本条第一款所列行为之一，造成国有资产重大损失的，由履行出资人职责的机构依法予以免职或者提出免职建议。"

@[legal_model] def majorLossDismissal :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt71p3
     methods := [.literal]
     conclusion := "由出资人职责机构任命或建议任命的董监高有第1款行为之一并造成国有资产重大损失的，由该机构依法予以免职或提出免职建议。"
     scopeNote := "只核免职义务成立条件；重大损失的认定标准、免职程序不在模型内。以重大损失为门槛，与第1款一般损失的赔偿责任相区分。"
     externalFacts := ["所核董监高是否由履行出资人职责机构任命或建议任命",
       "是否有第71条第1款所列行为之一",
       "是否造成国有资产重大损失"] },
   fun appointedByInvestor listedAct majorLoss =>
     match appointedByInvestor with
     | .established => listedAct.and majorLoss
     | _ => .undetermined⟩

theorem majorLossDismissal_established_iff (a b : FactStatus) :
    majorLossDismissal.expected .established a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem majorLossDismissal_general_loss_insufficient :
    majorLossDismissal.expected .established .established .negated = .negated := by
  rfl

theorem majorLossDismissal_outside_scope_undetermined (a b : FactStatus) :
    majorLossDismissal.expected .negated a b = .undetermined ∧
      majorLossDismissal.expected .undetermined a b = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第72条恶意串通交易无效：在关联方交易、国有资产转让等交易中，
当事人恶意串通并损害国有资产权益的，该交易行为无效。三要件
（交易类型、恶意串通、损害国资权益）合取，任一被否定即不触发
（negated 主导 and）；任一未定且其余确立时结果未定。交易类型
含「等」的开放兜底，具体类型由外部核定，不在模型内封闭枚举。 -/
@[legal_source] def srcArt72 : LawSource.SourceText where
  provision := ⟨.registered "cn_05_042", "2009-05-01", 72, "1"⟩
  quotation := "在涉及关联方交易、国有资产转让等交易活动中，当事人恶意串通，损害国有资产权益的，该交易行为无效。"

@[legal_model] def collusionTransactionInvalid :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt72
     methods := [.literal]
     conclusion := "关联方交易、国有资产转让等交易中当事人恶意串通并损害国有资产权益的，该交易行为无效。"
     scopeNote := "只核交易无效的三要件合取；交易类型具体范围（含等字兜底）、串通与损害的认定、无效后果的清算由外部核定。"
     assumptions := ["交易类型以外部事实的合取状态抽象为单一 FactStatus 入参。"]
     externalFacts := ["交易所处类型是否为关联方交易、国有资产转让等情形",
       "当事人是否恶意串通",
       "是否损害国有资产权益"] },
   fun inScopeTransaction maliciousCollusion harmStateInterest =>
     (inScopeTransaction.and maliciousCollusion).and harmStateInterest⟩

theorem collusionTransactionInvalid_established_iff (a b c : FactStatus) :
    collusionTransactionInvalid.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem collusionTransactionInvalid_negated_dominates (b c : FactStatus) :
    collusionTransactionInvalid.expected .negated b c = .negated ∧
      collusionTransactionInvalid.expected .established .negated c = .negated ∧
        collusionTransactionInvalid.expected .established .established .negated = .negated := by
  cases b <;> cases c <;> decide

theorem collusionTransactionInvalid_undetermined_only_when_relevant (c : FactStatus) :
    collusionTransactionInvalid.expected .established .established .undetermined = .undetermined ∧
      collusionTransactionInvalid.expected .undetermined .negated c = .negated := by
  cases c <;> decide

end CnLaw.Semantics.Economic.StateOwnedAssets.LiabilityAndTransactionValidity
