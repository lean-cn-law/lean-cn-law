import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》InstitutionPrudential 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.InstitutionPrudential

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 60 条（4 条抽取记录） -/

/-- 第 60 条第 1 款抽取记录 0（i_103，kind=duty）。 -/
@[legal_model] def nvArt60P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 60) "1" "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：").literalModel
    "期货和衍生品法第 60 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 60 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt60P1R0Mapping : LegalModel.EnumerationMapping nvArt60P1R0Model :=
  nvArt60P1R0Model.mapSingleExplicit "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：" [.clause]

@[norm_projection] def nvArt60P1R0Projection : LegalModel.EnumerationProjection nvArt60P1R0Model :=
  nvArt60P1R0Mapping.statement .duty "设立期货公司的申请人"
    (decode := nvArt60P1R0Mapping.decodeExact "应当具备下列条件，并经国务院期货监督管理机构核准" "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：")
    (prerequisites := ["设立期货公司"])

/-- 第 60 条第 1 款抽取记录 1（i_103，kind=duty）。 -/
@[legal_model] def nvArt60P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 60) "1" "注册资本不低于人民币一亿元，且应当为实缴货币资本；").literalModel
    "期货和衍生品法第 60 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 60 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt60P1R1Mapping : LegalModel.EnumerationMapping nvArt60P1R1Model :=
  nvArt60P1R1Model.mapSingleExplicit "注册资本不低于人民币一亿元，且应当为实缴货币资本" [.clause]

@[norm_projection] def nvArt60P1R1Projection : LegalModel.EnumerationProjection nvArt60P1R1Model :=
  nvArt60P1R1Mapping.statement .duty "期货公司"
    (decode := nvArt60P1R1Mapping.decodeExact "注册资本不低于人民币一亿元，且应当为实缴货币资本" "注册资本不低于人民币一亿元，且应当为实缴货币资本")
    (prerequisites := ["设立期货公司"])
    (quantityConstraint := some "人民币一亿元")

/-- 第 60 条第 2 款抽取记录 0（i_104，kind=power）。 -/
@[legal_model] def nvArt60P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 60) "2" "国务院期货监督管理机构根据审慎监管原则和各项业务的风险程度，可以提高注册资本最低限额。").literalModel
    "期货和衍生品法第 60 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 60 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt60P2R0Mapping : LegalModel.EnumerationMapping nvArt60P2R0Model :=
  nvArt60P2R0Model.mapSingleExplicit "国务院期货监督管理机构根据审慎监管原则和各项业务的风险程度，可以提高注册资本最低限额" [.clause]

@[norm_projection] def nvArt60P2R0Projection : LegalModel.EnumerationProjection nvArt60P2R0Model :=
  nvArt60P2R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt60P2R0Mapping.decodeExact "可以提高注册资本最低限额" "国务院期货监督管理机构根据审慎监管原则和各项业务的风险程度，可以提高注册资本最低限额")
    (prerequisites := ["根据审慎监管原则和各项业务的风险程度"])

/-- 第 60 条第 3 款抽取记录 0（i_105，kind=procedure）。 -/
@[legal_model] def nvArt60P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 60) "3" "国务院期货监督管理机构应当自受理期货公司设立申请之日起六个月内依照法定条件、法定程序和审慎监管原则进行审查，作出核准或者不予核准的决定，并通知申请人；不予核准的，应当说明理由。").literalModel
    "期货和衍生品法第 60 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 60 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt60P3R0Mapping : LegalModel.EnumerationMapping nvArt60P3R0Model :=
  nvArt60P3R0Model.mapSingleExplicit "国务院期货监督管理机构应当自受理期货公司设立申请之日起六个月内依照法定条件、法定程序和审慎监管原则进行审查，作出核准或者不予核准的决定，并通知申请人；不予核准的，应当说明理由" [.clause]

@[norm_projection] def nvArt60P3R0Projection : LegalModel.EnumerationProjection nvArt60P3R0Model :=
  nvArt60P3R0Mapping.statement .procedure "国务院期货监督管理机构"
    (decode := nvArt60P3R0Mapping.decodeExact "应当自受理期货公司设立申请之日起六个月内依照法定条件、法定程序和审慎监管原则进行审查，作出核准或者不予核准的决定，并通知申请人；不予核准的，应当说明理由" "国务院期货监督管理机构应当自受理期货公司设立申请之日起六个月内依照法定条件、法定程序和审慎监管原则进行审查，作出核准或者不予核准的决定，并通知申请人；不予核准的，应当说明理由")
    (prerequisites := ["受理期货公司设立申请"])
    (proceduralTiming := some "自受理之日起六个月内")
    (quantityConstraint := some "六个月")

/-! ## 第 62 条（3 条抽取记录） -/

/-- 第 62 条第 1 款抽取记录 0（i_107，kind=procedure）。 -/
@[legal_model] def nvArt62P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 62) "1" "期货公司办理下列事项，应当经国务院期货监督管理机构核准：").literalModel
    "期货和衍生品法第 62 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 62 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt62P1R0Mapping : LegalModel.EnumerationMapping nvArt62P1R0Model :=
  nvArt62P1R0Model.mapSingleExplicit "期货公司办理下列事项，应当经国务院期货监督管理机构核准：" [.clause]

@[norm_projection] def nvArt62P1R0Projection : LegalModel.EnumerationProjection nvArt62P1R0Model :=
  nvArt62P1R0Mapping.statement .procedure "期货公司"
    (decode := nvArt62P1R0Mapping.decodeExact "办理合并、分立、停业、解散或者申请破产等事项应当经国务院期货监督管理机构核准" "期货公司办理下列事项，应当经国务院期货监督管理机构核准：")

/-- 第 62 条第 2 款抽取记录 0（i_108，kind=procedure）。 -/
@[legal_model] def nvArt62P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 62) "2" "前款第三项、第五项所列事项，国务院期货监督管理机构应当自受理申请之日起二十日内作出核准或者不予核准的决定；").literalModel
    "期货和衍生品法第 62 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 62 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt62P2R0Mapping : LegalModel.EnumerationMapping nvArt62P2R0Model :=
  nvArt62P2R0Model.mapSingleExplicit "前款第三项、第五项所列事项，国务院期货监督管理机构应当自受理申请之日起二十日内作出核准或者不予核准的决定" [.clause]

@[norm_projection] def nvArt62P2R0Projection : LegalModel.EnumerationProjection nvArt62P2R0Model :=
  nvArt62P2R0Mapping.statement .procedure "国务院期货监督管理机构"
    (decode := nvArt62P2R0Mapping.decodeExact "自受理申请之日起二十日内作出核准或者不予核准的决定" "前款第三项、第五项所列事项，国务院期货监督管理机构应当自受理申请之日起二十日内作出核准或者不予核准的决定")
    (prerequisites := ["前款第三项、第五项所列事项"])
    (proceduralTiming := some "自受理申请之日起二十日内")
    (quantityConstraint := some "二十日")

/-- 第 62 条第 2 款抽取记录 1（i_108，kind=procedure）。 -/
@[legal_model] def nvArt62P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 62) "2" "前款所列其他事项，国务院期货监督管理机构应当自受理申请之日起六十日内作出核准或者不予核准的决定。").literalModel
    "期货和衍生品法第 62 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 62 条第 2 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt62P2R1Mapping : LegalModel.EnumerationMapping nvArt62P2R1Model :=
  nvArt62P2R1Model.mapSingleExplicit "前款所列其他事项，国务院期货监督管理机构应当自受理申请之日起六十日内作出核准或者不予核准的决定" [.clause]

@[norm_projection] def nvArt62P2R1Projection : LegalModel.EnumerationProjection nvArt62P2R1Model :=
  nvArt62P2R1Mapping.statement .procedure "国务院期货监督管理机构"
    (decode := nvArt62P2R1Mapping.decodeExact "自受理申请之日起六十日内作出核准或者不予核准的决定" "前款所列其他事项，国务院期货监督管理机构应当自受理申请之日起六十日内作出核准或者不予核准的决定")
    (prerequisites := ["前款所列其他事项"])
    (proceduralTiming := some "自受理申请之日起六十日内")
    (quantityConstraint := some "六十日")

/-! ## 第 64 条（3 条抽取记录） -/

/-- 第 64 条第 1 款抽取记录 0（i_112，kind=duty）。 -/
@[legal_model] def nvArt64P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 64) "1" "期货公司的董事、监事、高级管理人员，应当正直诚实、品行良好，熟悉期货法律、行政法规，具有履行职责所需的经营管理能力。").literalModel
    "期货和衍生品法第 64 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 64 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt64P1R0Mapping : LegalModel.EnumerationMapping nvArt64P1R0Model :=
  nvArt64P1R0Model.mapSingleExplicit "期货公司的董事、监事、高级管理人员，应当正直诚实、品行良好，熟悉期货法律、行政法规，具有履行职责所需的经营管理能力" [.clause]

@[norm_projection] def nvArt64P1R0Projection : LegalModel.EnumerationProjection nvArt64P1R0Model :=
  nvArt64P1R0Mapping.statement .duty "期货公司的董事、监事、高级管理人员"
    (decode := nvArt64P1R0Mapping.decodeExact "应当正直诚实、品行良好，熟悉期货法律、行政法规，具有履行职责所需的经营管理能力" "期货公司的董事、监事、高级管理人员，应当正直诚实、品行良好，熟悉期货法律、行政法规，具有履行职责所需的经营管理能力")

/-- 第 64 条第 1 款抽取记录 1（i_112，kind=procedure）。 -/
@[legal_model] def nvArt64P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 64) "1" "期货公司任免董事、监事、高级管理人员，应当报国务院期货监督管理机构备案。").literalModel
    "期货和衍生品法第 64 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 64 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt64P1R1Mapping : LegalModel.EnumerationMapping nvArt64P1R1Model :=
  nvArt64P1R1Model.mapSingleExplicit "期货公司任免董事、监事、高级管理人员，应当报国务院期货监督管理机构备案" [.clause]

@[norm_projection] def nvArt64P1R1Projection : LegalModel.EnumerationProjection nvArt64P1R1Model :=
  nvArt64P1R1Mapping.statement .procedure "期货公司"
    (decode := nvArt64P1R1Mapping.decodeExact "任免董事、监事、高级管理人员应当报国务院期货监督管理机构备案" "期货公司任免董事、监事、高级管理人员，应当报国务院期货监督管理机构备案")

/-- 第 64 条第 2 款抽取记录 0（i_113，kind=prohibition）。 -/
@[legal_model] def nvArt64P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 64) "2" "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：").literalModel
    "期货和衍生品法第 64 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 64 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt64P2R0Mapping : LegalModel.EnumerationMapping nvArt64P2R0Model :=
  nvArt64P2R0Model.mapSingleExplicit "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：" [.clause]

@[norm_projection] def nvArt64P2R0Projection : LegalModel.EnumerationProjection nvArt64P2R0Model :=
  nvArt64P2R0Mapping.statement .prohibition "存在《中华人民共和国公司法》规定的不得担任公司董事、监事和高级管理人员的情形的人员等"
    (decode := nvArt64P2R0Mapping.decodeExact "不得担任期货公司的董事、监事、高级管理人员" "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：")
    (prerequisites := ["存在《中华人民共和国公司法》规定的不得担任公司董事、监事和高级管理人员的情形", "因违法行为或者违纪行为被解除职务的期货经营机构的董事、监事、高级管理人员，或者期货交易场所、期货结算机构的负责人，自被解除职务之日起未逾五年", "因违法行为或者违纪行为被吊销执业证书或者被取消资格的注册会计师、律师或者其他期货服务机构的专业人员，自被吊销执业证书或者被取消资格之日起未逾五年"])
    (quantityConstraint := some "五年")

/-! ## 第 66 条（2 条抽取记录） -/

/-- 第 66 条第 1 款抽取记录 0（i_117，kind=duty）。 -/
@[legal_model] def nvArt66P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 66) "1" "期货经营机构接受交易者委托为其进行期货交易，应当签订书面委托合同，以自己的名义为交易者进行期货交易，交易结果由交易者承担。").literalModel
    "期货和衍生品法第 66 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 66 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt66P1R0Mapping : LegalModel.EnumerationMapping nvArt66P1R0Model :=
  nvArt66P1R0Model.mapSingleExplicit "期货经营机构接受交易者委托为其进行期货交易，应当签订书面委托合同，以自己的名义为交易者进行期货交易，交易结果由交易者承担" [.clause]

@[norm_projection] def nvArt66P1R0Projection : LegalModel.EnumerationProjection nvArt66P1R0Model :=
  nvArt66P1R0Mapping.statement .duty "期货经营机构"
    (decode := nvArt66P1R0Mapping.decodeExact "应当签订书面委托合同，以自己的名义为交易者进行期货交易，交易结果由交易者承担" "期货经营机构接受交易者委托为其进行期货交易，应当签订书面委托合同，以自己的名义为交易者进行期货交易，交易结果由交易者承担")
    (prerequisites := ["接受交易者委托为其进行期货交易"])

/-- 第 66 条第 2 款抽取记录 0（i_118，kind=prohibition）。 -/
@[legal_model] def nvArt66P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 66) "2" "期货经营机构从事经纪业务，不得接受交易者的全权委托。").literalModel
    "期货和衍生品法第 66 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 66 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt66P2R0Mapping : LegalModel.EnumerationMapping nvArt66P2R0Model :=
  nvArt66P2R0Model.mapSingleExplicit "期货经营机构从事经纪业务，不得接受交易者的全权委托" [.clause]

@[norm_projection] def nvArt66P2R0Projection : LegalModel.EnumerationProjection nvArt66P2R0Model :=
  nvArt66P2R0Mapping.statement .prohibition "期货经营机构"
    (decode := nvArt66P2R0Mapping.decodeExact "不得接受交易者的全权委托" "期货经营机构从事经纪业务，不得接受交易者的全权委托")
    (prerequisites := ["从事经纪业务"])


/-- 第 60 条第 1 款完整原文范围映射（art60p1）。 -/
@[legal_model] def nvScopeArt60P1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 60) "1" "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：\n（一）有符合法律、行政法规规定的公司章程；\n（二）主要股东及实际控制人具有良好的财务状况和诚信记录，净资产不低于国务院期货监督管理机构规定的标准，最近三年无重大违法违规记录；\n（三）注册资本不低于人民币一亿元，且应当为实缴货币资本；\n（四）从事期货业务的人员符合本法规定的条件，董事、监事和高级管理人员具备相应的任职条件；\n（五）有良好的公司治理结构、健全的风险管理制度和完善的内部控制制度；\n（六）有合格的经营场所、业务设施和信息技术系统；\n（七）法律、行政法规和国务院期货监督管理机构规定的其他条件。").literalModel
    "期货和衍生品法第 60 条第 1 款（来源 art60p1）完整原文范围逐字映射。"
    "仅用于核对第 60 条第 1 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt60P1Mapping : LegalModel.EnumerationMapping nvScopeArt60P1Model :=
  nvScopeArt60P1Model.mapSingleExplicit "设立期货公司，应当具备下列条件，并经国务院期货监督管理机构核准：\n（一）有符合法律、行政法规规定的公司章程；\n（二）主要股东及实际控制人具有良好的财务状况和诚信记录，净资产不低于国务院期货监督管理机构规定的标准，最近三年无重大违法违规记录；\n（三）注册资本不低于人民币一亿元，且应当为实缴货币资本；\n（四）从事期货业务的人员符合本法规定的条件，董事、监事和高级管理人员具备相应的任职条件；\n（五）有良好的公司治理结构、健全的风险管理制度和完善的内部控制制度；\n（六）有合格的经营场所、业务设施和信息技术系统；\n（七）法律、行政法规和国务院期货监督管理机构规定的其他条件。" [.clause]


/-- 第 64 条第 2 款完整原文范围映射（art64p2）。 -/
@[legal_model] def nvScopeArt64P2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 64) "2" "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：\n（一）存在《中华人民共和国公司法》规定的不得担任公司董事、监事和高级管理人员的情形；\n（二）因违法行为或者违纪行为被解除职务的期货经营机构的董事、监事、高级管理人员，或者期货交易场所、期货结算机构的负责人，自被解除职务之日起未逾五年；\n（三）因违法行为或者违纪行为被吊销执业证书或者被取消资格的注册会计师、律师或者其他期货服务机构的专业人员，自被吊销执业证书或者被取消资格之日起未逾五年。").literalModel
    "期货和衍生品法第 64 条第 2 款（来源 art64p2）完整原文范围逐字映射。"
    "仅用于核对第 64 条第 2 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt64P2Mapping : LegalModel.EnumerationMapping nvScopeArt64P2Model :=
  nvScopeArt64P2Model.mapSingleExplicit "有下列情形之一的，不得担任期货公司的董事、监事、高级管理人员：\n（一）存在《中华人民共和国公司法》规定的不得担任公司董事、监事和高级管理人员的情形；\n（二）因违法行为或者违纪行为被解除职务的期货经营机构的董事、监事、高级管理人员，或者期货交易场所、期货结算机构的负责人，自被解除职务之日起未逾五年；\n（三）因违法行为或者违纪行为被吊销执业证书或者被取消资格的注册会计师、律师或者其他期货服务机构的专业人员，自被吊销执业证书或者被取消资格之日起未逾五年。" [.clause]


/-- 第 62 条第 1 款完整原文范围映射（unit1）。 -/
@[legal_model] def nvScopeArt62P1UnitModel : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 62) "1" "期货公司办理下列事项，应当经国务院期货监督管理机构核准：\n（一）合并、分立、停业、解散或者申请破产；\n（二）变更主要股东或者公司的实际控制人；\n（三）变更注册资本且调整股权结构；\n（四）变更业务范围；\n（五）国务院期货监督管理机构规定的其他重大事项。").literalModel
    "期货和衍生品法第 62 条第 1 款（含各项）官方原文范围逐字映射。"
    "仅用于核对第 62 条第 1 款原文的逐字字符覆盖；其中未抽取为独立 Norm 记录的原则句与列举项不因此获得实体规则，实体规则由 InstitutionPrudential 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt62P1UnitMapping : LegalModel.EnumerationMapping nvScopeArt62P1UnitModel :=
  nvScopeArt62P1UnitModel.mapSingleExplicit "期货公司办理下列事项，应当经国务院期货监督管理机构核准：\n（一）合并、分立、停业、解散或者申请破产；\n（二）变更主要股东或者公司的实际控制人；\n（三）变更注册资本且调整股权结构；\n（四）变更业务范围；\n（五）国务院期货监督管理机构规定的其他重大事项。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.InstitutionPrudential
