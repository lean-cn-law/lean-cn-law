import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国招标投标法 — 评标与中标（第40—48条）

1999-08-30 第九届全国人大常委会第十一次会议通过；2017-12-27 第十二届全国人大常委会
第三十一次会议《关于修改〈中华人民共和国会计法〉等十一部法律的决定》第二次修正，
现行版本全法 68 条，2017-12-28 施行（主席令第八十六号）。

本专题为招标投标法第四章「开标、评标和中标」第40—48条，共九条。官方全文经中国人大网
（npc.gov.cn 全文，content_2036284）逐字核对，并与仓库固定镜像
CnLawNational.N.CivilCommercial.S015（Layer-1 骨架 68 条与 Layer-2 霍菲尔德规范层
115 款/132 规范，施行日 2017-12-28，锚点 lexifina/china-law@8cfb75cfc5）双向一致。

版本陷阱提示：本专题第40—48条自 1999 制定以来，2000 年成立后历次修正（2000 首次修正、
2017 第二次修正）均未触及本区间条文，条号无位移。第3、4条强制招标范围、第10—15条
招标方式与代理机构、第25—33条投标规则、第37条评标委员会组成、第49条以下罚则已有
或另属其他专题，本专题不重证。

本专题只核第40—48条九条：第40条评标标准与方法、书面评标报告与推荐、确定中标人及
授权、国务院特别规定；第41条中标条件二择一与低于成本除外；第42条否决所有投标与
重新招标；第43条不得就实质性内容谈判；第44条评标成员客观公正、禁止收受/接触/透露；
第45条中标通知书与效力、改变结果或放弃的责任；第46条三十日订立书面合同、禁止背离
实质内容另订协议、履约保证金；第47条十五日书面报告；第48条按合同履行、禁止转让
肢解、非主体非关键分包与资格、连带责任。

反隐藏冲突处理（严守 No-Hiding Rule）：
1. 第40条「按照招标文件确定的评标标准和方法」为羁束义务（应当），「参考标底」
   为设有标底时的羁束义务，二者按「是否设有标底」分列建模；「也可以授权评标委员会
   直接确定中标人」为裁量授权（可以），非必须授权，与「根据评标报告确定中标人」
   的常规路径分列；「国务院对特定招标项目有特别规定的，从其规定」为授权性兜底，
   建模为特别规定存在时优先适用（fail-closed 的门控），不臆断具体特别规定内容。
2. 第41条中标条件为二择一（or 主导）：综合评价标准最优，或满足实质要求且经评审
   投标价格最低；「投标价格低于成本的除外」为取反排除，对「低于成本」取反后方可
   落入第二分支，不静默允许低于成本中标。术语相对性：「成本」「实质性要求」限定
   招标投标法本专题，不与合同法/政府采购法异义术语共享全局谓词。
3. 第42条「可以否决所有投标」为裁量授权（可以），非羁束义务；「应当依照本法
   重新招标」为羁束义务，其触发以「依法必须进行招标的项目」且「所有投标被否决」
   两项合取为必要条件（fail-closed），不扩展到非依法必招项目。
4. 第43条「不得……进行谈判」为禁止规范，以「确定中标人前就实质性内容谈判」事实
   成立为触发（established→established 恒等映射），不用 .not 倒置。
5. 第44条「应当客观、公正地履行职务」为羁束义务；「不得私下接触」「不得收受财物
   或者其他好处」「不得透露……情况」为三项独立禁止规范，分别以被禁止事实成立为
   触发，不用 .not 倒置；「评审意见承担个人责任」为责任归属，非义务否定。
6. 第45条「应当向中标人发出中标通知书，并同时通知所有未中标的投标人」为羁束义务
   （发出+通知两项合取）；「中标通知书……具有法律效力」为效力确认（恒等）；
   「改变中标结果或放弃中标项目……承担法律责任」为责任触发，以改变/放弃事实成立
   为触发（or 主导），不用 .not 倒置。
7. 第46条「三十日内……订立书面合同」为羁束义务，三十日为外部期间；「不得再行
   订立背离合同实质性内容的其他协议」为禁止规范（恒等映射不倒置）；「招标文件
   要求中标人提交履约保证金的，中标人应当提交」为条件触发的羁束义务，以「招标文件
   要求」为必要条件（fail-closed），未要求时不臆断有提交义务。
8. 第47条「十五日内……提交书面报告」为羁束义务，其适用以「依法必须进行招标的
   项目」为必要条件（fail-closed），十五日为外部期间。
9. 第48条「应当按照合同约定履行义务、完成中标项目」为羁束义务；「不得向他人
   转让中标项目，也不得将中标项目肢解后分别向他人转让」为两项独立禁止规范；
   「按照合同约定或者经招标人同意，可以将部分非主体、非关键性工作分包」为裁量
   授权，其触发以「合同约定或招标人同意」（or 主导）且「非主体非关键」两项合取
   为必要条件（fail-closed）；「接受分包的人应当具备相应资格条件，并不得再次分包」
   为义务与禁止分列；「中标人就分包项目向招标人负责，接受分包的人承担连带责任」
   为责任归属，连带责任限定本专题术语。

三值语义一律复用 Organization.FactStatus 强克莱尼：
negated 主导 and、established 主导 or、not 保持 undetermined；
范围外返回未定（undetermined），不得编码为禁止或义务否定。
标底设置、谈判、收受财物、通知、改变结果、放弃、招标文件要求、期间经过、分包同意、
主体/关键性认定等事实均由外部核定，模型不臆断。
-/

namespace CnLaw.Semantics.CivilCommercial.Tendering.EvaluationAndAward
open CnLaw CnLaw.Organization

-- ============ 第40条 评标标准、报告、确定中标人与授权 ============

@[legal_source] def srcArt40criteria : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 40, "1"⟩
  quotation := "评标委员会应当按照招标文件确定的评标标准和方法，对投标文件进行评审和比较；设有标底的，应当参考标底。"

@[legal_source] def srcArt40report : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 40, "1"⟩
  quotation := "评标委员会完成评标后，应当向招标人提出书面评标报告，并推荐合格的中标候选人。"

@[legal_source] def srcArt40authorize : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 40, "2"⟩
  quotation := "招标人根据评标委员会提出的书面评标报告和推荐的中标候选人确定中标人。"

@[legal_source] def srcArt40delegate : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 40, "2"⟩
  quotation := "招标人也可以授权评标委员会直接确定中标人。"

@[legal_source] def srcArt40special : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 40, "3"⟩
  quotation := "国务院对特定招标项目的评标有特别规定的，从其规定。"

/-- 第40条第1款前段：按招标文件确定的评标标准和方法评审（羁束义务，恒等映射）。 -/
@[legal_model] def evaluationByCriteria : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt40criteria
     methods := [.literal]
     conclusion := "评标委员会应当按照招标文件确定的评标标准和方法，对投标文件进行评审和比较。"
     scopeNote := "『应当』为羁束义务；输入为『评标委员会已按招标文件确定的标准和方法完成评审』事实，恒等映射表达义务履行状态；不计算具体评分。"
     externalFacts := ["评标委员会是否按招标文件确定的评标标准和方法完成评审"] },
   fun fact => fact⟩

theorem evaluationByCriteria_identity (a : FactStatus) :
    evaluationByCriteria.expected a = a := by rfl

theorem evaluationByCriteria_binding :
    evaluationByCriteria.expected .undetermined = .undetermined := by decide

/-- 第40条第1款后段：设有标底时应当参考标底（条件触发羁束义务，fail-closed）。 -/
@[legal_model] def referenceToBasePrice : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt40criteria
     methods := [.literal]
     conclusion := "设有标底的，评标委员会应当参考标底。"
     scopeNote := "输入一为『是否设有标底』，输入二为『是否已参考标底』；两项合取，negated 主导。未设标底（输入一 negated）则本义务不适用（negated）；设标底但未参考（输入二 negated）则不生履行状态（fail-closed）；未核定保持未定。不臆断标底数值。"
     assumptions := ["本模型只判断义务适用与履行状态，不评价参考标底的实质权重。"]
     externalFacts := ["是否设有标底", "评标时是否参考标底"] },
   fun hasBase referenced => hasBase.and referenced⟩

theorem referenceToBasePrice_established_iff (a b : FactStatus) :
    referenceToBasePrice.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem referenceToBasePrice_fail_closed (a b : FactStatus) :
    referenceToBasePrice.expected .negated b = .negated ∧
      referenceToBasePrice.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem referenceToBasePrice_no_base_not_applicable (b : FactStatus) :
    referenceToBasePrice.expected .negated b = .negated := by
  cases b <;> decide

/-- 第40条第1款末段：完成评标后提出书面评标报告并推荐合格候选人（羁束义务，合取）。 -/
@[legal_model] def writtenReportAndRecommendation : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt40report
     methods := [.literal]
     conclusion := "评标委员会完成评标后，应当向招标人提出书面评标报告，并推荐合格的中标候选人。"
     scopeNote := "输入一为『已提出书面评标报告』，输入二为『已推荐合格的中标候选人』；两项合取，negated 主导；缺一则不生完整履行状态（fail-closed）。『完成评标后』为时点前提，已由外部核定进入本判断。"
     externalFacts := ["是否已提出书面评标报告", "是否已推荐合格的中标候选人"] },
   fun report recommended => report.and recommended⟩

theorem writtenReportAndRecommendation_established_iff (a b : FactStatus) :
    writtenReportAndRecommendation.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem writtenReportAndRecommendation_fail_closed (a b : FactStatus) :
    writtenReportAndRecommendation.expected .negated b = .negated ∧
      writtenReportAndRecommendation.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第40条第2款前段：招标人根据评标报告和推荐候选人确定中标人（羁束义务）。 -/
@[legal_model] def awardByCommittee : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt40authorize
     methods := [.literal]
     conclusion := "招标人根据评标委员会提出的书面评标报告和推荐的中标候选人确定中标人。"
     scopeNote := "『根据……确定』为羁束路径；输入为『招标人已根据评标报告和推荐候选人确定中标人』事实，恒等映射表达履行状态；不评价确定结果实质正当性。"
     externalFacts := ["招标人是否已根据评标报告和推荐候选人确定中标人"] },
   fun fact => fact⟩

theorem awardByCommittee_identity (a : FactStatus) :
    awardByCommittee.expected a = a := by rfl

theorem awardByCommittee_binding :
    awardByCommittee.expected .established = .established := by decide

/-- 第40条第2款后段：招标人可以授权评委直接确定中标人（裁量授权，非义务）。 -/
@[legal_model] def delegateAwardToCommittee : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt40delegate
     methods := [.literal]
     conclusion := "招标人也可以授权评标委员会直接确定中标人。"
     scopeNote := "『也可以』为裁量授权，非羁束义务；输入为『招标人已授权评标委员会直接确定中标人』事实，恒等映射表达授权状态；不把授权编码为必须授权，亦不臆断授权是否有效行使。"
     externalFacts := ["招标人是否授权评标委员会直接确定中标人"] },
   fun fact => fact⟩

theorem delegateAwardToCommittee_identity (a : FactStatus) :
    delegateAwardToCommittee.expected a = a := by rfl

theorem delegateAwardToCommittee_is_permission_not_duty :
    delegateAwardToCommittee.expected .undetermined = .undetermined := by decide

/-- 第40条第3款：国务院对特定项目评标有特别规定的从其规定（授权性兜底门控，fail-closed）。 -/
@[legal_model] def specialRulePrecedence : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt40special
     methods := [.literal, .systematic]
     conclusion := "国务院对特定招标项目的评标有特别规定的，从其规定。"
     scopeNote := "输入一为『是否属国务院有特别规定的特定招标项目』，输入二为『是否按该特别规定评标』；两项合取，negated 主导。不属特别规定范围（输入一 negated）则本特别门控不适用（negated）；属特别范围但未按特别规定（输入二 negated）则不生履行状态；未核定保持未定。具体特别规定内容由外部核定，不臆断。"
     assumptions := ["本模型表达特别规定优先适用的门控，不复制任何具体特别规定条文。"]
     externalFacts := ["项目是否属国务院特别规定的招标项目", "评标是否按该特别规定进行"] },
   fun hasSpecial followed => hasSpecial.and followed⟩

theorem specialRulePrecedence_established_iff (a b : FactStatus) :
    specialRulePrecedence.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem specialRulePrecedence_fail_closed (a b : FactStatus) :
    specialRulePrecedence.expected .negated b = .negated ∧
      specialRulePrecedence.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

-- ============ 第41条 中标条件与低于成本除外 ============

@[legal_source] def srcArt41 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 41, "1"⟩
  quotation := "中标人的投标应当符合下列条件之一：（一）能够最大限度地满足招标文件中规定的各项综合评价标准；（二）能够满足招标文件的实质性要求，并且经评审的投标价格最低；但是投标价格低于成本的除外。"

/-- 第41条：中标条件二择一（综合评价最优 or 满足实质要求且价格最低），or 主导。 -/
@[legal_model] def awardCondition : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt41
     methods := [.literal, .systematic]
     conclusion := "中标人的投标应当符合综合评价标准最优，或满足招标文件实质要求且经评审投标价格最低（低于成本的除外）两条件之一。"
     scopeNote := "输入一为『能够最大限度地满足各项综合评价标准』，输入二为『满足实质要求且经评审投标价格最低（已排除低于成本）』；两条件为二择一，or 主导（established 主导）。任一 established 即符合条件；二者皆 negated 才不符合（negated）；未核定保持未定。『低于成本的除外』已在输入二中通过外部核定排除，不静默允许低于成本中标。术语相对性：『成本』『实质性要求』限定招标投标法本专题。"
     assumptions := ["第二分支的『低于成本除外』由外部核定后并入输入二，本模型不计算成本数值。"]
     externalFacts := ["投标是否最大限度地满足各项综合评价标准", "投标是否满足实质要求且经评审价格最低且不低于成本"] },
   fun comprehensive lowestQualified => comprehensive.or lowestQualified⟩

theorem awardCondition_established_iff (a b : FactStatus) :
    awardCondition.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem awardCondition_both_negated (a b : FactStatus) :
    awardCondition.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem awardCondition_undetermined_branch :
    awardCondition.expected .undetermined .negated = .undetermined := by decide

theorem awardCondition_first_branch_sufficient :
    awardCondition.expected .established .undetermined = .established := by decide

/-- 第41条但书：投标价格低于成本的除外（取反排除，不静默允许低于成本中标）。 -/
@[legal_model] def belowCostExcluded : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt41
     methods := [.literal]
     conclusion := "投标价格低于成本的，不适用中标条件第二分支（经评审投标价格最低）。"
     scopeNote := "输入为『投标价格低于成本』事实；established（低于成本）→ 排除该分支适用（negated，不得据此中标）；negated（不低于成本）→ 不触发排除（established，即该分支不被本但书排除）；undetermined 保持未定。注意本模型返回『分支未被排除』而非『可中标』，中标仍须满足第41条其他要件。"
     externalFacts := ["投标价格是否低于成本"] },
   fun belowCost => belowCost.not⟩

theorem belowCostExcluded_when_below_cost :
    belowCostExcluded.expected .established = .negated := by decide

theorem belowCostExcluded_when_not_below_cost :
    belowCostExcluded.expected .negated = .established := by decide

theorem belowCostExcluded_undetermined :
    belowCostExcluded.expected .undetermined = .undetermined := by decide

-- ============ 第42条 否决所有投标与重新招标 ============

@[legal_source] def srcArt42reject : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 42, "1"⟩
  quotation := "评标委员会经评审，认为所有投标都不符合招标文件要求的，可以否决所有投标。"

@[legal_source] def srcArt42rebid : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 42, "2"⟩
  quotation := "依法必须进行招标的项目的所有投标被否决的，招标人应当依照本法重新招标。"

/-- 第42条第1款：所有投标不符合要求时评标委员会可以否决所有投标（裁量授权）。 -/
@[legal_model] def rejectAllBids : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt42reject
     methods := [.literal]
     conclusion := "评标委员会经评审认为所有投标都不符合招标文件要求的，可以否决所有投标。"
     scopeNote := "『可以』为裁量授权，非羁束义务；输入为『所有投标都不符合招标文件要求』事实，恒等映射表达否决授权是否成立；不把授权编码为必须否决，否决与否属裁量。"
     externalFacts := ["评标委员会是否经评审认为所有投标都不符合招标文件要求"] },
   fun fact => fact⟩

theorem rejectAllBids_identity (a : FactStatus) :
    rejectAllBids.expected a = a := by rfl

theorem rejectAllBids_is_permission_not_duty :
    rejectAllBids.expected .undetermined = .undetermined := by decide

/-- 第42条第2款：依法必招项目所有投标被否决应重新招标（羁束义务，合取门控）。 -/
@[legal_model] def rebidDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt42rebid
     methods := [.literal]
     conclusion := "依法必须进行招标的项目的所有投标被否决的，招标人应当依照本法重新招标。"
     scopeNote := "输入一为『是否属依法必须进行招标的项目』，输入二为『所有投标是否被否决』；两项合取，negated 主导。非依法必招（输入一 negated）则本义务不适用（negated），不扩展到自愿招标项目；依法必招但未被全部否决（输入二 negated）则不触发；未核定保持未定。『应当』为羁束义务。"
     externalFacts := ["项目是否属依法必须进行招标的项目", "所有投标是否被否决"] },
   fun mandatory rejected => mandatory.and rejected⟩

theorem rebidDuty_established_iff (a b : FactStatus) :
    rebidDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem rebidDuty_fail_closed (a b : FactStatus) :
    rebidDuty.expected .negated b = .negated ∧
      rebidDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem rebidDuty_non_mandatory_not_applicable (b : FactStatus) :
    rebidDuty.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第43条 不得就实质性内容谈判 ============

@[legal_source] def srcArt43 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 43, "1"⟩
  quotation := "在确定中标人前，招标人不得与投标人就投标价格、投标方案等实质性内容进行谈判。"

/-- 第43条：确定中标人前不得就实质性内容谈判（禁止规范，恒等映射不倒置）。 -/
@[legal_model] def preAwardNegotiationBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt43
     methods := [.literal]
     conclusion := "在确定中标人前，招标人不得与投标人就投标价格、投标方案等实质性内容进行谈判。"
     scopeNote := "禁止规范：输入为『确定中标人前招标人就实质性内容与投标人谈判』事实，established（存在该谈判）→ 禁止成立（established）；negated（无该谈判）→ 禁止不成立（negated）；undetermined 保持未定。不用 .not 取反，避免『无谈判反而禁止成立』语义倒置。『实质性内容』限定本专题。"
     externalFacts := ["确定中标人前是否存在就投标价格、投标方案等实质性内容的谈判"] },
   fun fact => fact⟩

theorem preAwardNegotiationBarred_identity (a : FactStatus) :
    preAwardNegotiationBarred.expected a = a := by rfl

theorem preAwardNegotiationBarred_negotiation_triggers :
    preAwardNegotiationBarred.expected .established = .established := by decide

theorem preAwardNegotiationBarred_no_negotiation :
    preAwardNegotiationBarred.expected .negated = .negated := by decide

-- ============ 第44条 评标成员义务与三项禁止 ============

@[legal_source] def srcArt44duty : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 44, "1"⟩
  quotation := "评标委员会成员应当客观、公正地履行职务，遵守职业道德，对所提出的评审意见承担个人责任。"

@[legal_source] def srcArt44contact : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 44, "2"⟩
  quotation := "评标委员会成员不得私下接触投标人，不得收受投标人的财物或者其他好处。"

@[legal_source] def srcArt44disclose : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 44, "3"⟩
  quotation := "评标委员会成员和参与评标的有关工作人员不得透露对投标文件的评审和比较、中标候选人的推荐情况以及与评标有关的其他情况。"

/-- 第44条第1款：客观公正履行职务（羁束义务，恒等映射）。 -/
@[legal_model] def objectiveImpartialDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt44duty
     methods := [.literal]
     conclusion := "评标委员会成员应当客观、公正地履行职务，遵守职业道德，对所提出的评审意见承担个人责任。"
     scopeNote := "『应当』为羁束义务；输入为『评标委员会成员已客观公正履行职务并遵守职业道德』事实，恒等映射表达履行状态；『对评审意见承担个人责任』为责任归属，含于同一规范，不单独编码为义务否定。"
     externalFacts := ["评标委员会成员是否客观公正履行职务并遵守职业道德"] },
   fun fact => fact⟩

theorem objectiveImpartialDuty_identity (a : FactStatus) :
    objectiveImpartialDuty.expected a = a := by rfl

theorem objectiveImpartialDuty_binding :
    objectiveImpartialDuty.expected .established = .established := by decide

/-- 第44条第2款前段：不得私下接触投标人（禁止规范，恒等映射）。 -/
@[legal_model] def privateContactBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt44contact
     methods := [.literal]
     conclusion := "评标委员会成员不得私下接触投标人。"
     scopeNote := "禁止规范：输入为『评标委员会成员私下接触投标人』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["评标委员会成员是否私下接触投标人"] },
   fun fact => fact⟩

theorem privateContactBarred_identity (a : FactStatus) :
    privateContactBarred.expected a = a := by rfl

theorem privateContactBarred_contact_triggers :
    privateContactBarred.expected .established = .established := by decide

/-- 第44条第2款后段：不得收受投标人财物或其他好处（禁止规范，恒等映射）。 -/
@[legal_model] def acceptingBribeBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt44contact
     methods := [.literal]
     conclusion := "评标委员会成员不得收受投标人的财物或者其他好处。"
     scopeNote := "禁止规范，与 privateContactBarred 分列：输入为『评标委员会成员收受投标人财物或其他好处』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["评标委员会成员是否收受投标人财物或其他好处"] },
   fun fact => fact⟩

theorem acceptingBribeBarred_identity (a : FactStatus) :
    acceptingBribeBarred.expected a = a := by rfl

theorem acceptingBribeBarred_bribe_triggers :
    acceptingBribeBarred.expected .established = .established := by decide

/-- 第44条第3款：不得透露评审、推荐及其他评标情况（禁止规范，恒等映射）。 -/
@[legal_model] def disclosureBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt44disclose
     methods := [.literal]
     conclusion := "评标委员会成员和参与评标的有关工作人员不得透露评审和比较、中标候选人推荐情况及其他评标情况。"
     scopeNote := "禁止规范：输入为『评标委员会成员或参与评标工作人员透露评标情况』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。适用主体含成员与有关工作人员。"
     externalFacts := ["是否有成员或工作人员透露评标相关情况"] },
   fun fact => fact⟩

theorem disclosureBarred_identity (a : FactStatus) :
    disclosureBarred.expected a = a := by rfl

theorem disclosureBarred_disclosure_triggers :
    disclosureBarred.expected .established = .established := by decide

-- ============ 第45条 中标通知书、效力与责任 ============

@[legal_source] def srcArt45notice : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 45, "1"⟩
  quotation := "中标人确定后，招标人应当向中标人发出中标通知书，并同时将中标结果通知所有未中标的投标人。"

@[legal_source] def srcArt45effect : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 45, "2"⟩
  quotation := "中标通知书对招标人和中标人具有法律效力。"

@[legal_source] def srcArt45liability : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 45, "2"⟩
  quotation := "中标通知书发出后，招标人改变中标结果的，或者中标人放弃中标项目的，应当依法承担法律责任。"

/-- 第45条第1款：向中标人发通知书并通知未中标人（羁束义务，合取）。 -/
@[legal_model] def noticeDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45notice
     methods := [.literal]
     conclusion := "中标人确定后，招标人应当向中标人发出中标通知书，并同时将中标结果通知所有未中标的投标人。"
     scopeNote := "输入一为『已向中标人发出中标通知书』，输入二为『已将中标结果通知所有未中标的投标人』；两项合取，negated 主导；缺一则不生完整履行状态（fail-closed）。『同时』为时间要求，已并入输入二外部核定。"
     externalFacts := ["是否已向中标人发出中标通知书", "是否已将中标结果通知所有未中标的投标人"] },
   fun toWinner toOthers => toWinner.and toOthers⟩

theorem noticeDuty_established_iff (a b : FactStatus) :
    noticeDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem noticeDuty_fail_closed (a b : FactStatus) :
    noticeDuty.expected .negated b = .negated ∧
      noticeDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第45条第2款前段：中标通知书对招标人和中标人具有法律效力（效力确认，恒等）。 -/
@[legal_model] def noticeLegalEffect : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt45effect
     methods := [.literal]
     conclusion := "中标通知书对招标人和中标人具有法律效力。"
     scopeNote := "效力确认规范：输入为『中标通知书已依法发出』事实，恒等映射表达效力状态；本模型确认效力存在，不展开效力具体内容（另属合同法专题）。"
     externalFacts := ["中标通知书是否已依法发出"] },
   fun fact => fact⟩

theorem noticeLegalEffect_identity (a : FactStatus) :
    noticeLegalEffect.expected a = a := by rfl

theorem noticeLegalEffect_established :
    noticeLegalEffect.expected .established = .established := by decide

/-- 第45条第2款后段：改变中标结果或放弃中标项目应承担法律责任（责任触发，or 主导）。 -/
@[legal_model] def awardChangeOrAbandonLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt45liability
     methods := [.literal]
     conclusion := "中标通知书发出后，招标人改变中标结果的，或者中标人放弃中标项目的，应当依法承担法律责任。"
     scopeNote := "输入一为『招标人改变中标结果』，输入二为『中标人放弃中标项目』；两项为择一触发，or 主导（established 主导）。任一 established 即触发法律责任；二者皆 negated 才不触发；未核定保持未定。『中标通知书发出后』为时点前提，已由外部核定。不用 .not 倒置。"
     externalFacts := ["中标通知书发出后招标人是否改变中标结果", "中标人是否放弃中标项目"] },
   fun changed abandoned => changed.or abandoned⟩

theorem awardChangeOrAbandonLiability_established_iff (a b : FactStatus) :
    awardChangeOrAbandonLiability.expected a b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem awardChangeOrAbandonLiability_none (a b : FactStatus) :
    awardChangeOrAbandonLiability.expected a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem awardChangeOrAbandonLiability_change_triggers :
    awardChangeOrAbandonLiability.expected .established .undetermined = .established := by decide

-- ============ 第46条 书面合同、禁止背离与履约保证金 ============

@[legal_source] def srcArt46contract : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 46, "1"⟩
  quotation := "招标人和中标人应当自中标通知书发出之日起三十日内，按照招标文件和中标人的投标文件订立书面合同。"

@[legal_source] def srcArt46deviate : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 46, "1"⟩
  quotation := "招标人和中标人不得再行订立背离合同实质性内容的其他协议。"

@[legal_source] def srcArt46bond : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 46, "2"⟩
  quotation := "招标文件要求中标人提交履约保证金的，中标人应当提交。"

/-- 第46条第1款前段：三十日内按招标文件和投标文件订立书面合同（羁束义务，合取）。 -/
@[legal_model] def writtenContractDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt46contract
     methods := [.literal]
     conclusion := "招标人和中标人应当自中标通知书发出之日起三十日内，按照招标文件和中标人的投标文件订立书面合同。"
     scopeNote := "输入一为『在三十日内』（期间经过状态），输入二为『按招标文件和中标人的投标文件订立书面合同』；两项合取，negated 主导。三十日为外部期间，起算点为中标通知书发出之日，由外部核定；不计算具体日历。术语相对性：『实质性内容』限定本专题。"
     assumptions := ["三十日期间是否已过由外部核定，本模型不内置日历。"]
     externalFacts := ["自中标通知书发出之日起三十日期间状态", "是否已按招标文件和投标文件订立书面合同"] },
   fun withinPeriod concluded => withinPeriod.and concluded⟩

theorem writtenContractDuty_established_iff (a b : FactStatus) :
    writtenContractDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem writtenContractDuty_fail_closed (a b : FactStatus) :
    writtenContractDuty.expected .negated b = .negated ∧
      writtenContractDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

/-- 第46条第1款后段：不得订立背离合同实质性内容的其他协议（禁止规范，恒等映射）。 -/
@[legal_model] def deviatingAgreementBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt46deviate
     methods := [.literal]
     conclusion := "招标人和中标人不得再行订立背离合同实质性内容的其他协议。"
     scopeNote := "禁止规范：输入为『招标人和中标人订立背离合同实质性内容的其他协议』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["是否订立背离合同实质性内容的其他协议"] },
   fun fact => fact⟩

theorem deviatingAgreementBarred_identity (a : FactStatus) :
    deviatingAgreementBarred.expected a = a := by rfl

theorem deviatingAgreementBarred_agreement_triggers :
    deviatingAgreementBarred.expected .established = .established := by decide

/-- 第46条第2款：招标文件要求提交履约保证金的应当提交（条件触发羁束义务，fail-closed）。 -/
@[legal_model] def performanceBondDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt46bond
     methods := [.literal]
     conclusion := "招标文件要求中标人提交履约保证金的，中标人应当提交。"
     scopeNote := "输入一为『招标文件是否要求提交履约保证金』，输入二为『中标人是否已提交』；两项合取，negated 主导。未要求（输入一 negated）则不生本义务（negated），不臆断有提交义务；已要求但未提交（输入二 negated）则不生履行状态；未核定保持未定。『应当』为羁束义务。"
     externalFacts := ["招标文件是否要求提交履约保证金", "中标人是否已提交履约保证金"] },
   fun required submitted => required.and submitted⟩

theorem performanceBondDuty_established_iff (a b : FactStatus) :
    performanceBondDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem performanceBondDuty_fail_closed (a b : FactStatus) :
    performanceBondDuty.expected .negated b = .negated ∧
      performanceBondDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem performanceBondDuty_no_requirement_not_applicable (b : FactStatus) :
    performanceBondDuty.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第47条 十五日书面报告 ============

@[legal_source] def srcArt47 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 47, "1"⟩
  quotation := "依法必须进行招标的项目，招标人应当自确定中标人之日起十五日内，向有关行政监督部门提交招标投标情况的书面报告。"

/-- 第47条：依法必招项目十五日内提交书面报告（羁束义务，合取门控）。 -/
@[legal_model] def fifteenDayReportDuty : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt47
     methods := [.literal]
     conclusion := "依法必须进行招标的项目，招标人应当自确定中标人之日起十五日内向有关行政监督部门提交招标投标情况的书面报告。"
     scopeNote := "输入一为『是否属依法必须进行招标的项目』，输入二为『是否已按期提交书面报告』；两项合取，negated 主导。非依法必招（输入一 negated）则本义务不适用（negated）；依法必招但未提交（输入二 negated）则不生履行状态；未核定保持未定。十五日为外部期间，起算点为确定中标人之日。"
     assumptions := ["十五日期间是否已过由外部核定，本模型不内置日历。"]
     externalFacts := ["项目是否属依法必须进行招标的项目", "招标人是否已在十五日内提交书面报告"] },
   fun mandatory submitted => mandatory.and submitted⟩

theorem fifteenDayReportDuty_established_iff (a b : FactStatus) :
    fifteenDayReportDuty.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem fifteenDayReportDuty_fail_closed (a b : FactStatus) :
    fifteenDayReportDuty.expected .negated b = .negated ∧
      fifteenDayReportDuty.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

theorem fifteenDayReportDuty_non_mandatory_not_applicable (b : FactStatus) :
    fifteenDayReportDuty.expected .negated b = .negated := by
  cases b <;> decide

-- ============ 第48条 履约、禁止转让肢解、分包与连带责任 ============

@[legal_source] def srcArt48perform : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "1"⟩
  quotation := "中标人应当按照合同约定履行义务，完成中标项目。"

@[legal_source] def srcArt48transfer : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "1"⟩
  quotation := "中标人不得向他人转让中标项目，也不得将中标项目肢解后分别向他人转让。"

@[legal_source] def srcArt48subcontract : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "2"⟩
  quotation := "中标人按照合同约定或者经招标人同意，可以将中标项目的部分非主体、非关键性工作分包给他人完成。"

@[legal_source] def srcArt48subqual : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "2"⟩
  quotation := "接受分包的人应当具备相应的资格条件，并不得再次分包。"

@[legal_source] def srcArt48joint : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "3"⟩
  quotation := "中标人应当就分包项目向招标人负责"

@[legal_source] def srcArt48joint2 : LawSource.SourceText where
  provision := ⟨.registered "cn_03_015", "2017-12-28", 48, "3"⟩
  quotation := "接受分包的人就分包项目承担连带责任。"

/-- 第48条第1款前段：按合同履行义务完成中标项目（羁束义务，恒等映射）。 -/
@[legal_model] def performContractDuty : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48perform
     methods := [.literal]
     conclusion := "中标人应当按照合同约定履行义务，完成中标项目。"
     scopeNote := "『应当』为羁束义务；输入为『中标人已按合同约定履行义务并完成中标项目』事实，恒等映射表达履行状态。"
     externalFacts := ["中标人是否按合同约定履行义务并完成中标项目"] },
   fun fact => fact⟩

theorem performContractDuty_identity (a : FactStatus) :
    performContractDuty.expected a = a := by rfl

theorem performContractDuty_binding :
    performContractDuty.expected .established = .established := by decide

/-- 第48条第1款后段：不得转让中标项目（禁止规范，恒等映射）。 -/
@[legal_model] def projectTransferBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48transfer
     methods := [.literal]
     conclusion := "中标人不得向他人转让中标项目。"
     scopeNote := "禁止规范，与肢解转让分列：输入为『中标人向他人转让中标项目』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["中标人是否向他人转让中标项目"] },
   fun fact => fact⟩

theorem projectTransferBarred_identity (a : FactStatus) :
    projectTransferBarred.expected a = a := by rfl

theorem projectTransferBarred_transfer_triggers :
    projectTransferBarred.expected .established = .established := by decide

/-- 第48条第1款后段：不得将中标项目肢解后分别转让（禁止规范，恒等映射）。 -/
@[legal_model] def projectDismemberBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48transfer
     methods := [.literal]
     conclusion := "中标人不得将中标项目肢解后分别向他人转让。"
     scopeNote := "禁止规范，与整体转让分列：输入为『中标人将中标项目肢解后分别向他人转让』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["中标人是否将中标项目肢解后分别转让"] },
   fun fact => fact⟩

theorem projectDismemberBarred_identity (a : FactStatus) :
    projectDismemberBarred.expected a = a := by rfl

theorem projectDismemberBarred_dismember_triggers :
    projectDismemberBarred.expected .established = .established := by decide

/-- 第48条第2款前段：按合同约定或经招标人同意可分包非主体非关键工作（裁量授权，合取门控）。 -/
@[legal_model] def subcontractPermission : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt48subcontract
     methods := [.literal, .systematic]
     conclusion := "中标人按照合同约定或者经招标人同意，可以将中标项目的部分非主体、非关键性工作分包给他人完成。"
     scopeNote := "输入一为『按合同约定或经招标人同意』（or 主导，二者具一即可），输入二为『拟分包工作为非主体、非关键性工作』，输入三为『已实际分包』；三者在授权成立判断上合取（negated 主导）：同意维度与范围维度均为必要条件（fail-closed），实际分包为授权行使状态。『可以』为裁量授权非羁束义务。术语相对性：『主体』『关键性』限定本专题，由外部核定。"
     assumptions := ["输入一已将『合同约定』与『招标人同意』按 or 归并，任一成立即为 established。"]
     externalFacts := ["是否按合同约定或经招标人同意", "拟分包工作是否为非主体非关键性工作", "是否已实际分包"] },
   fun consentOrContract nonKey performed => (consentOrContract.and nonKey).and performed⟩

theorem subcontractPermission_established_iff (a b c : FactStatus) :
    subcontractPermission.expected a b c = .established ↔
      a = .established ∧ b = .established ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem subcontractPermission_fail_closed_consent (b c : FactStatus) :
    subcontractPermission.expected .negated b c = .negated := by
  cases b <;> cases c <;> decide

theorem subcontractPermission_fail_closed_scope (a c : FactStatus) :
    subcontractPermission.expected a .negated c = .negated := by
  cases a <;> cases c <;> decide

theorem subcontractPermission_undetermined_scope :
    subcontractPermission.expected .established .undetermined .established = .undetermined := by decide

/-- 第48条第2款后段：接受分包人应具备相应资格条件（羁束义务，恒等映射）。 -/
@[legal_model] def subcontractorQualification : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48subqual
     methods := [.literal]
     conclusion := "接受分包的人应当具备相应的资格条件。"
     scopeNote := "『应当』为羁束义务；输入为『接受分包的人具备相应资格条件』事实，恒等映射表达资格状态；具体资格标准由外部核定。"
     externalFacts := ["接受分包的人是否具备相应资格条件"] },
   fun fact => fact⟩

theorem subcontractorQualification_identity (a : FactStatus) :
    subcontractorQualification.expected a = a := by rfl

theorem subcontractorQualification_binding :
    subcontractorQualification.expected .established = .established := by decide

/-- 第48条第2款后段：接受分包的人不得再次分包（禁止规范，恒等映射）。 -/
@[legal_model] def furtherSubcontractBarred : LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := srcArt48subqual
     methods := [.literal]
     conclusion := "接受分包的人不得再次分包。"
     scopeNote := "禁止规范，与资格条件分列：输入为『接受分包的人再次分包』事实，established→禁止成立，negated→禁止不成立，undetermined 保持未定；不用 .not 倒置。"
     externalFacts := ["接受分包的人是否再次分包"] },
   fun fact => fact⟩

theorem furtherSubcontractBarred_identity (a : FactStatus) :
    furtherSubcontractBarred.expected a = a := by rfl

theorem furtherSubcontractBarred_again_triggers :
    furtherSubcontractBarred.expected .established = .established := by decide

/-- 第48条第3款：中标人就分包向招标人负责、接受分包人承担连带责任（责任归属，合取）。 -/
@[legal_model] def subcontractJointLiability : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := srcArt48joint
     methods := [.literal]
     supporting := [⟨srcArt48joint2, .relatedProvision,
       "第48条第3款后句『接受分包的人就分包项目承担连带责任。』为同款配套责任规范，与本句合取构成分包责任归属。"⟩]
     conclusion := "中标人应当就分包项目向招标人负责，接受分包的人就分包项目承担连带责任。"
     scopeNote := "输入一为『中标人就分包项目向招标人负责』，输入二为『接受分包的人就分包项目承担连带责任』；两项合取，negated 主导。术语相对性：此处『连带责任』限定招标投标分包本专题，不与民法连带债务共享全局谓词。"
     externalFacts := ["中标人是否就分包项目向招标人负责", "接受分包的人是否就分包项目承担连带责任"] },
   fun primary joint => primary.and joint⟩

theorem subcontractJointLiability_established_iff (a b : FactStatus) :
    subcontractJointLiability.expected a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem subcontractJointLiability_fail_closed (a b : FactStatus) :
    subcontractJointLiability.expected .negated b = .negated ∧
      subcontractJointLiability.expected a .negated = .negated := by
  cases a <;> cases b <;> decide

end CnLaw.Semantics.CivilCommercial.Tendering.EvaluationAndAward
