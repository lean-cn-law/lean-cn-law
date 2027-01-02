import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》CrossBorder 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.CrossBorder

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 118 条（1 条抽取记录） -/

/-- 第 118 条第 1 款抽取记录 0（i_208，kind=duty）。 -/
@[legal_model] def nvArt118P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 118) "1" "境外期货交易场所向境内单位或者个人提供直接接入该交易场所交易系统进行交易服务的，应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外。").literalModel
    "期货和衍生品法第 118 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；CrossBorder.access_application_violation_iff 仅核验申请义务及例外，待审不代表已获准经营。"
    [.clause]

@[legal_model] def nvArt118P1R0Mapping : LegalModel.EnumerationMapping nvArt118P1R0Model :=
  nvArt118P1R0Model.mapSingleExplicit "境外期货交易场所向境内单位或者个人提供直接接入该交易场所交易系统进行交易服务的，应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外" [.clause]

@[norm_projection] def nvArt118P1R0Projection : LegalModel.EnumerationProjection nvArt118P1R0Model :=
  nvArt118P1R0Mapping.statement .duty "境外期货交易场所"
    (decode := nvArt118P1R0Mapping.decodeExact "向国务院期货监督管理机构申请注册，接受监督管理" "境外期货交易场所向境内单位或者个人提供直接接入该交易场所交易系统进行交易服务的，应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外")
    (prerequisites := ["向境内单位或者个人提供直接接入该交易场所交易系统进行交易服务"])
    (exceptions := ["国务院期货监督管理机构另有规定的除外"])

/-! ## 第 120 条（2 条抽取记录） -/

/-- 第 120 条第 1 款抽取记录 0（i_210，kind=duty）。 -/
@[legal_model] def nvArt120P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 120) "1" "境内单位或者个人从事境外期货交易，应当委托具有境外期货经纪业务资格的境内期货经营机构进行，国务院另有规定的除外。").literalModel
    "期货和衍生品法第 120 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 120 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt120P1R0Mapping : LegalModel.EnumerationMapping nvArt120P1R0Model :=
  nvArt120P1R0Model.mapSingleExplicit "境内单位或者个人从事境外期货交易，应当委托具有境外期货经纪业务资格的境内期货经营机构进行，国务院另有规定的除外" [.clause]

@[norm_projection] def nvArt120P1R0Projection : LegalModel.EnumerationProjection nvArt120P1R0Model :=
  nvArt120P1R0Mapping.statement .duty "境内单位或者个人"
    (decode := nvArt120P1R0Mapping.decodeExact "委托具有境外期货经纪业务资格的境内期货经营机构进行" "境内单位或者个人从事境外期货交易，应当委托具有境外期货经纪业务资格的境内期货经营机构进行，国务院另有规定的除外")
    (prerequisites := ["从事境外期货交易"])
    (exceptions := ["国务院另有规定的除外"])

/-- 第 120 条第 2 款抽取记录 0（i_211，kind=duty）。 -/
@[legal_model] def nvArt120P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 120) "2" "境内期货经营机构转委托境外期货经营机构从事境外期货交易的，该境外期货经营机构应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外。").literalModel
    "期货和衍生品法第 120 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；CrossBorder.sub_entrust_application_violation_iff 仅核验境外机构的申请义务及例外。"
    [.clause]

@[legal_model] def nvArt120P2R0Mapping : LegalModel.EnumerationMapping nvArt120P2R0Model :=
  nvArt120P2R0Model.mapSingleExplicit "境内期货经营机构转委托境外期货经营机构从事境外期货交易的，该境外期货经营机构应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外" [.clause]

@[norm_projection] def nvArt120P2R0Projection : LegalModel.EnumerationProjection nvArt120P2R0Model :=
  nvArt120P2R0Mapping.statement .duty "境外期货经营机构"
    (decode := nvArt120P2R0Mapping.decodeExact "向国务院期货监督管理机构申请注册，接受监督管理" "境内期货经营机构转委托境外期货经营机构从事境外期货交易的，该境外期货经营机构应当向国务院期货监督管理机构申请注册，接受国务院期货监督管理机构的监督管理，国务院期货监督管理机构另有规定的除外")
    (prerequisites := ["境内期货经营机构转委托境外期货经营机构从事境外期货交易"])
    (exceptions := ["国务院期货监督管理机构另有规定的除外"])

/-! ## 第 121 条（2 条抽取记录） -/

/-- 第 121 条第 1 款抽取记录 0（i_212，kind=duty）。 -/
@[legal_model] def nvArt121P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 121) "1" "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案。").literalModel
    "期货和衍生品法第 121 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 121 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt121P1R0Mapping : LegalModel.EnumerationMapping nvArt121P1R0Model :=
  nvArt121P1R0Model.mapSingleExplicit "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案" [.clause]

@[norm_projection] def nvArt121P1R0Projection : LegalModel.EnumerationProjection nvArt121P1R0Model :=
  nvArt121P1R0Mapping.statement .duty "境外期货交易场所"
    (decode := nvArt121P1R0Mapping.decodeExact "在境内设立代表机构应当向国务院期货监督管理机构备案" "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案")
    (prerequisites := ["在境内设立代表机构"])

/-- 第 121 条第 2 款抽取记录 0（i_213，kind=prohibition）。 -/
@[legal_model] def nvArt121P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 121) "2" "境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动。").literalModel
    "期货和衍生品法第 121 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 121 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt121P2R0Mapping : LegalModel.EnumerationMapping nvArt121P2R0Model :=
  nvArt121P2R0Model.mapSingleExplicit "境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动" [.clause]

@[norm_projection] def nvArt121P2R0Projection : LegalModel.EnumerationProjection nvArt121P2R0Model :=
  nvArt121P2R0Mapping.statement .prohibition "境外期货交易场所代表机构及其工作人员"
    (decode := nvArt121P2R0Mapping.decodeExact "不得从事或者变相从事任何经营活动" "境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动")

/-! ## 第 122 条（3 条抽取记录） -/

/-- 第 122 条第 1 款抽取记录 0（i_214，kind=duty）。 -/
@[legal_model] def nvArt122P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 122) "1" "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定。").literalModel
    "期货和衍生品法第 122 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 122 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt122P1R0Mapping : LegalModel.EnumerationMapping nvArt122P1R0Model :=
  nvArt122P1R0Model.mapSingleExplicit "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定" [.clause]

@[norm_projection] def nvArt122P1R0Projection : LegalModel.EnumerationProjection nvArt122P1R0Model :=
  nvArt122P1R0Mapping.statement .duty "境外机构"
    (decode := nvArt122P1R0Mapping.decodeExact "在境内从事期货市场营销、推介及招揽活动应当经国务院期货监督管理机构批准" "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定")
    (prerequisites := ["在境内从事期货市场营销、推介及招揽活动"])

/-- 第 122 条第 2 款抽取记录 0（i_215，kind=duty）。 -/
@[legal_model] def nvArt122P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 122) "2" "境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准。").literalModel
    "期货和衍生品法第 122 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 122 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt122P2R0Mapping : LegalModel.EnumerationMapping nvArt122P2R0Model :=
  nvArt122P2R0Model.mapSingleExplicit "境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准" [.clause]

@[norm_projection] def nvArt122P2R0Projection : LegalModel.EnumerationProjection nvArt122P2R0Model :=
  nvArt122P2R0Mapping.statement .duty "境内机构"
    (decode := nvArt122P2R0Mapping.decodeExact "为境外机构在境内从事期货市场营销、推介及招揽活动应当经国务院期货监督管理机构批准" "境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准")
    (prerequisites := ["为境外机构在境内从事期货市场营销、推介及招揽活动"])

/-- 第 122 条第 3 款抽取记录 0（i_216，kind=prohibition）。 -/
@[legal_model] def nvArt122P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 122) "3" "任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动。").literalModel
    "期货和衍生品法第 122 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 122 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt122P3R0Mapping : LegalModel.EnumerationMapping nvArt122P3R0Model :=
  nvArt122P3R0Model.mapSingleExplicit "任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动" [.clause]

@[norm_projection] def nvArt122P3R0Projection : LegalModel.EnumerationProjection nvArt122P3R0Model :=
  nvArt122P3R0Mapping.statement .prohibition "任何单位或者个人"
    (decode := nvArt122P3R0Mapping.decodeExact "不得从事违反前两款规定的期货市场营销、推介及招揽活动" "任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动")

/-! ## 第 124 条（5 条抽取记录） -/

/-- 第 124 条第 1 款抽取记录 0（i_219，kind=power）。 -/
@[legal_model] def nvArt124P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 124) "1" "国务院期货监督管理机构可以按照与境外期货监督管理机构达成的监管合作安排，接受境外期货监督管理机构的请求，依照本法规定的职责和程序为其进行调查取证。").literalModel
    "期货和衍生品法第 124 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 124 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt124P1R0Mapping : LegalModel.EnumerationMapping nvArt124P1R0Model :=
  nvArt124P1R0Model.mapSingleExplicit "国务院期货监督管理机构可以按照与境外期货监督管理机构达成的监管合作安排，接受境外期货监督管理机构的请求，依照本法规定的职责和程序为其进行调查取证" [.clause]

@[norm_projection] def nvArt124P1R0Projection : LegalModel.EnumerationProjection nvArt124P1R0Model :=
  nvArt124P1R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt124P1R0Mapping.decodeExact "可以按照与境外期货监督管理机构达成的监管合作安排，接受境外期货监督管理机构的请求，依照本法规定的职责和程序为其进行调查取证" "国务院期货监督管理机构可以按照与境外期货监督管理机构达成的监管合作安排，接受境外期货监督管理机构的请求，依照本法规定的职责和程序为其进行调查取证")
    (prerequisites := ["按照与境外期货监督管理机构达成的监管合作安排", "接受境外期货监督管理机构的请求"])

/-- 第 124 条第 1 款抽取记录 1（i_219，kind=duty）。 -/
@[legal_model] def nvArt124P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 124) "1" "境外期货监督管理机构应当提供有关案件材料，并说明其正在就被调查当事人涉嫌违反请求方当地期货法律法规的行为进行调查。").literalModel
    "期货和衍生品法第 124 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 124 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt124P1R1Mapping : LegalModel.EnumerationMapping nvArt124P1R1Model :=
  nvArt124P1R1Model.mapSingleExplicit "境外期货监督管理机构应当提供有关案件材料，并说明其正在就被调查当事人涉嫌违反请求方当地期货法律法规的行为进行调查" [.clause]

@[norm_projection] def nvArt124P1R1Projection : LegalModel.EnumerationProjection nvArt124P1R1Model :=
  nvArt124P1R1Mapping.statement .duty "境外期货监督管理机构"
    (decode := nvArt124P1R1Mapping.decodeExact "应当提供有关案件材料，并说明其正在就被调查当事人涉嫌违反请求方当地期货法律法规的行为进行调查" "境外期货监督管理机构应当提供有关案件材料，并说明其正在就被调查当事人涉嫌违反请求方当地期货法律法规的行为进行调查")
    (prerequisites := ["请求国务院期货监督管理机构协助调查取证"])

/-- 第 124 条第 1 款抽取记录 2（i_219，kind=prohibition）。 -/
@[legal_model] def nvArt124P1R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 124) "1" "境外期货监督管理机构不得在中华人民共和国境内直接进行调查取证等活动。").literalModel
    "期货和衍生品法第 124 条第 1 款抽取记录 2 的规范原文逐字映射。"
    "仅用于核对第 124 条第 1 款抽取记录 2 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt124P1R2Mapping : LegalModel.EnumerationMapping nvArt124P1R2Model :=
  nvArt124P1R2Model.mapSingleExplicit "境外期货监督管理机构不得在中华人民共和国境内直接进行调查取证等活动" [.clause]

@[norm_projection] def nvArt124P1R2Projection : LegalModel.EnumerationProjection nvArt124P1R2Model :=
  nvArt124P1R2Mapping.statement .prohibition "境外期货监督管理机构"
    (decode := nvArt124P1R2Mapping.decodeExact "不得在中华人民共和国境内直接进行调查取证等活动" "境外期货监督管理机构不得在中华人民共和国境内直接进行调查取证等活动")

/-- 第 124 条第 2 款抽取记录 0（i_220，kind=prohibition）。 -/
@[legal_model] def nvArt124P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 124) "2" "未经国务院期货监督管理机构和国务院有关主管部门同意，任何单位和个人不得擅自向境外监督管理机构提供与期货业务活动有关的文件和资料。").literalModel
    "期货和衍生品法第 124 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 124 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt124P2R0Mapping : LegalModel.EnumerationMapping nvArt124P2R0Model :=
  nvArt124P2R0Model.mapSingleExplicit "未经国务院期货监督管理机构和国务院有关主管部门同意，任何单位和个人不得擅自向境外监督管理机构提供与期货业务活动有关的文件和资料" [.clause]

@[norm_projection] def nvArt124P2R0Projection : LegalModel.EnumerationProjection nvArt124P2R0Model :=
  nvArt124P2R0Mapping.statement .prohibition "任何单位和个人"
    (decode := nvArt124P2R0Mapping.decodeExact "不得擅自向境外监督管理机构提供与期货业务活动有关的文件和资料" "未经国务院期货监督管理机构和国务院有关主管部门同意，任何单位和个人不得擅自向境外监督管理机构提供与期货业务活动有关的文件和资料")
    (prerequisites := ["未经国务院期货监督管理机构和国务院有关主管部门同意"])

/-- 第 124 条第 3 款抽取记录 0（i_221，kind=power）。 -/
@[legal_model] def nvArt124P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 124) "3" "国务院期货监督管理机构可以依照与境外期货监督管理机构达成的监管合作安排，请求境外期货监督管理机构进行调查取证。").literalModel
    "期货和衍生品法第 124 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 124 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt124P3R0Mapping : LegalModel.EnumerationMapping nvArt124P3R0Model :=
  nvArt124P3R0Model.mapSingleExplicit "国务院期货监督管理机构可以依照与境外期货监督管理机构达成的监管合作安排，请求境外期货监督管理机构进行调查取证" [.clause]

@[norm_projection] def nvArt124P3R0Projection : LegalModel.EnumerationProjection nvArt124P3R0Model :=
  nvArt124P3R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt124P3R0Mapping.decodeExact "可以依照与境外期货监督管理机构达成的监管合作安排，请求境外期货监督管理机构进行调查取证" "国务院期货监督管理机构可以依照与境外期货监督管理机构达成的监管合作安排，请求境外期货监督管理机构进行调查取证")
    (prerequisites := ["依照与境外期货监督管理机构达成的监管合作安排"])


/-- 第 121 条第 0 款完整原文范围映射（art121）。 -/
@[legal_model] def nvScopeArt121P0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 121) "0" "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案。\n境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动。").literalModel
    "期货和衍生品法第 121 条第 0 款（来源 art121）完整原文范围逐字映射。"
    "仅用于核对第 121 条第 0 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt121P0Mapping : LegalModel.EnumerationMapping nvScopeArt121P0Model :=
  nvScopeArt121P0Model.mapSingleExplicit "境外期货交易场所在境内设立代表机构的，应当向国务院期货监督管理机构备案。\n境外期货交易场所代表机构及其工作人员，不得从事或者变相从事任何经营活动。" [.clause]


/-- 第 122 条第 0 款完整原文范围映射（art122）。 -/
@[legal_model] def nvScopeArt122P0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 122) "0" "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定。\n境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准。\n任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动。").literalModel
    "期货和衍生品法第 122 条第 0 款（来源 art122）完整原文范围逐字映射。"
    "仅用于核对第 122 条第 0 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 CrossBorder 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt122P0Mapping : LegalModel.EnumerationMapping nvScopeArt122P0Model :=
  nvScopeArt122P0Model.mapSingleExplicit "境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准，适用本法的相关规定。\n境内机构为境外机构在境内从事期货市场营销、推介及招揽活动，应当经国务院期货监督管理机构批准。\n任何单位或者个人不得从事违反前两款规定的期货市场营销、推介及招揽活动。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.CrossBorder
