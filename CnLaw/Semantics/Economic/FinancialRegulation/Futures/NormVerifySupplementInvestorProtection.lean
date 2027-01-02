import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》InvestorProtection 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.InvestorProtection

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 49 条（2 条抽取记录） -/

/-- 第 49 条第 1 款抽取记录 0（i_87，kind=definition）。 -/
@[legal_model] def nvArt49P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 49) "1" "期货交易者是指依照本法从事期货交易，承担交易结果的自然人、法人和非法人组织。").literalModel
    "期货和衍生品法第 49 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 49 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt49P1R0Mapping : LegalModel.EnumerationMapping nvArt49P1R0Model :=
  nvArt49P1R0Model.mapSingleExplicit "期货交易者是指依照本法从事期货交易，承担交易结果的自然人、法人和非法人组织" [.clause]

@[norm_projection] def nvArt49P1R0Projection : LegalModel.EnumerationProjection nvArt49P1R0Model :=
  nvArt49P1R0Mapping.statement .composition "期货交易者"
    (decode := nvArt49P1R0Mapping.decodeExact "指依照本法从事期货交易，承担交易结果的自然人、法人和非法人组织" "期货交易者是指依照本法从事期货交易，承担交易结果的自然人、法人和非法人组织")

/-- 第 49 条第 2 款抽取记录 0（i_88，kind=duty）。 -/
@[legal_model] def nvArt49P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 49) "2" "期货交易者从事期货交易，除国务院期货监督管理机构另有规定外，应当委托期货经营机构进行。").literalModel
    "期货和衍生品法第 49 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 49 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt49P2R0Mapping : LegalModel.EnumerationMapping nvArt49P2R0Model :=
  nvArt49P2R0Model.mapSingleExplicit "期货交易者从事期货交易，除国务院期货监督管理机构另有规定外，应当委托期货经营机构进行" [.clause]

@[norm_projection] def nvArt49P2R0Projection : LegalModel.EnumerationProjection nvArt49P2R0Model :=
  nvArt49P2R0Mapping.statement .duty "期货交易者"
    (decode := nvArt49P2R0Mapping.decodeExact "应当委托期货经营机构进行期货交易" "期货交易者从事期货交易，除国务院期货监督管理机构另有规定外，应当委托期货经营机构进行")
    (prerequisites := ["从事期货交易"])
    (exceptions := ["国务院期货监督管理机构另有规定"])

/-! ## 第 50 条（4 条抽取记录） -/

/-- 第 50 条第 1 款抽取记录 0（i_89，kind=duty）。 -/
@[legal_model] def nvArt50P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 50) "1" "期货经营机构向交易者提供服务时，应当按照规定充分了解交易者的基本情况、财产状况、金融资产状况、交易知识和经验、专业能力等相关信息；如实说明服务的重要内容，充分揭示交易风险；提供与交易者上述状况相匹配的服务。").literalModel
    "期货和衍生品法第 50 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 50 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt50P1R0Mapping : LegalModel.EnumerationMapping nvArt50P1R0Model :=
  nvArt50P1R0Model.mapSingleExplicit "期货经营机构向交易者提供服务时，应当按照规定充分了解交易者的基本情况、财产状况、金融资产状况、交易知识和经验、专业能力等相关信息；如实说明服务的重要内容，充分揭示交易风险；提供与交易者上述状况相匹配的服务" [.clause]

@[norm_projection] def nvArt50P1R0Projection : LegalModel.EnumerationProjection nvArt50P1R0Model :=
  nvArt50P1R0Mapping.statement .duty "期货经营机构"
    (decode := nvArt50P1R0Mapping.decodeExact "按照规定充分了解交易者的基本情况、财产状况、金融资产状况、交易知识和经验、专业能力等相关信息；如实说明服务的重要内容，充分揭示交易风险；提供与交易者上述状况相匹配的服务" "期货经营机构向交易者提供服务时，应当按照规定充分了解交易者的基本情况、财产状况、金融资产状况、交易知识和经验、专业能力等相关信息；如实说明服务的重要内容，充分揭示交易风险；提供与交易者上述状况相匹配的服务")
    (prerequisites := ["向交易者提供服务时"])

/-- 第 50 条第 2 款抽取记录 0（i_90，kind=duty）。 -/
@[legal_model] def nvArt50P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 50) "2" "交易者在参与期货交易和接受服务时，应当按照期货经营机构明示的要求提供前款所列真实信息。").literalModel
    "期货和衍生品法第 50 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 50 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt50P2R0Mapping : LegalModel.EnumerationMapping nvArt50P2R0Model :=
  nvArt50P2R0Model.mapSingleExplicit "交易者在参与期货交易和接受服务时，应当按照期货经营机构明示的要求提供前款所列真实信息" [.clause]

@[norm_projection] def nvArt50P2R0Projection : LegalModel.EnumerationProjection nvArt50P2R0Model :=
  nvArt50P2R0Mapping.statement .duty "交易者"
    (decode := nvArt50P2R0Mapping.decodeExact "应当按照期货经营机构明示的要求提供前款所列真实信息" "交易者在参与期货交易和接受服务时，应当按照期货经营机构明示的要求提供前款所列真实信息")
    (prerequisites := ["参与期货交易和接受服务时"])

/-- 第 50 条第 2 款抽取记录 1（i_90，kind=duty）。 -/
@[legal_model] def nvArt50P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 50) "2" "拒绝提供或者未按照要求提供信息的，期货经营机构应当告知其后果，并按照规定拒绝提供服务。").literalModel
    "期货和衍生品法第 50 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 50 条第 2 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt50P2R1Mapping : LegalModel.EnumerationMapping nvArt50P2R1Model :=
  nvArt50P2R1Model.mapSingleExplicit "拒绝提供或者未按照要求提供信息的，期货经营机构应当告知其后果，并按照规定拒绝提供服务" [.clause]

@[norm_projection] def nvArt50P2R1Projection : LegalModel.EnumerationProjection nvArt50P2R1Model :=
  nvArt50P2R1Mapping.statement .duty "期货经营机构"
    (decode := nvArt50P2R1Mapping.decodeExact "应当告知其后果，并按照规定拒绝提供服务" "拒绝提供或者未按照要求提供信息的，期货经营机构应当告知其后果，并按照规定拒绝提供服务")
    (prerequisites := ["交易者拒绝提供或者未按照要求提供信息"])

/-- 第 50 条第 3 款抽取记录 0（i_91，kind=penalty）。 -/
@[legal_model] def nvArt50P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 50) "3" "期货经营机构违反第一款规定导致交易者损失的，应当承担相应的赔偿责任。").literalModel
    "期货和衍生品法第 50 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 50 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt50P3R0Mapping : LegalModel.EnumerationMapping nvArt50P3R0Model :=
  nvArt50P3R0Model.mapSingleExplicit "期货经营机构违反第一款规定导致交易者损失的，应当承担相应的赔偿责任" [.clause]

@[norm_projection] def nvArt50P3R0Projection : LegalModel.EnumerationProjection nvArt50P3R0Model :=
  nvArt50P3R0Mapping.statement .penalty "期货经营机构"
    (decode := nvArt50P3R0Mapping.decodeExact "应当承担相应的赔偿责任" "期货经营机构违反第一款规定导致交易者损失的，应当承担相应的赔偿责任")
    (prerequisites := ["违反第一款规定导致交易者损失"])

/-! ## 第 51 条（3 条抽取记录） -/

/-- 第 51 条第 1 款抽取记录 0（i_92，kind=definition）。 -/
@[legal_model] def nvArt51P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 51) "1" "根据财产状况、金融资产状况、交易知识和经验、专业能力等因素，交易者可以分为普通交易者和专业交易者。专业交易者的标准由国务院期货监督管理机构规定。").literalModel
    "期货和衍生品法第 51 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 51 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt51P1R0Mapping : LegalModel.EnumerationMapping nvArt51P1R0Model :=
  nvArt51P1R0Model.mapSingleExplicit "根据财产状况、金融资产状况、交易知识和经验、专业能力等因素，交易者可以分为普通交易者和专业交易者。专业交易者的标准由国务院期货监督管理机构规定" [.clause]

@[norm_projection] def nvArt51P1R0Projection : LegalModel.EnumerationProjection nvArt51P1R0Model :=
  nvArt51P1R0Mapping.statement .composition "交易者"
    (decode := nvArt51P1R0Mapping.decodeExact "根据财产状况、金融资产状况、交易知识和经验、专业能力等因素，交易者可以分为普通交易者和专业交易者。专业交易者的标准由国务院期货监督管理机构规定。" "根据财产状况、金融资产状况、交易知识和经验、专业能力等因素，交易者可以分为普通交易者和专业交易者。专业交易者的标准由国务院期货监督管理机构规定")

/-- 第 51 条第 2 款抽取记录 0（i_93，kind=duty）。 -/
@[legal_model] def nvArt51P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 51) "2" "普通交易者与期货经营机构发生纠纷的，期货经营机构应当证明其行为符合法律、行政法规以及国务院期货监督管理机构的规定，不存在误导、欺诈等情形。").literalModel
    "期货和衍生品法第 51 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 51 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt51P2R0Mapping : LegalModel.EnumerationMapping nvArt51P2R0Model :=
  nvArt51P2R0Model.mapSingleExplicit "普通交易者与期货经营机构发生纠纷的，期货经营机构应当证明其行为符合法律、行政法规以及国务院期货监督管理机构的规定，不存在误导、欺诈等情形" [.clause]

@[norm_projection] def nvArt51P2R0Projection : LegalModel.EnumerationProjection nvArt51P2R0Model :=
  nvArt51P2R0Mapping.statement .duty "期货经营机构"
    (decode := nvArt51P2R0Mapping.decodeExact "应当证明其行为符合法律、行政法规以及国务院期货监督管理机构的规定，不存在误导、欺诈等情形" "普通交易者与期货经营机构发生纠纷的，期货经营机构应当证明其行为符合法律、行政法规以及国务院期货监督管理机构的规定，不存在误导、欺诈等情形")
    (prerequisites := ["普通交易者与期货经营机构发生纠纷"])

/-- 第 51 条第 2 款抽取记录 1（i_93，kind=penalty）。 -/
@[legal_model] def nvArt51P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 51) "2" "期货经营机构不能证明的，应当承担相应的赔偿责任。").literalModel
    "期货和衍生品法第 51 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅核对原文与抽取字段；InvestorProtection.proof_failure_consequence_iff 核验举证不能后果，交易行为致损事实由 trading_harm_iff 另核。"
    [.clause]

@[legal_model] def nvArt51P2R1Mapping : LegalModel.EnumerationMapping nvArt51P2R1Model :=
  nvArt51P2R1Model.mapSingleExplicit "期货经营机构不能证明的，应当承担相应的赔偿责任" [.clause]

@[norm_projection] def nvArt51P2R1Projection : LegalModel.EnumerationProjection nvArt51P2R1Model :=
  nvArt51P2R1Mapping.statement .penalty "期货经营机构"
    (decode := nvArt51P2R1Mapping.decodeExact "应当承担相应的赔偿责任" "期货经营机构不能证明的，应当承担相应的赔偿责任")
    (prerequisites := ["不能证明其行为符合规定且不存在误导、欺诈等情形"])

/-! ## 第 53 条（1 条抽取记录） -/

/-- 第 53 条第 1 款抽取记录 0（i_95，kind=prohibition）。 -/
@[legal_model] def nvArt53P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 53) "1" "期货经营机构、期货交易场所、期货结算机构的从业人员，国务院期货监督管理机构、期货业协会的工作人员，以及法律、行政法规和国务院期货监督管理机构规定禁止参与期货交易的其他人员，不得进行期货交易。").literalModel
    "期货和衍生品法第 53 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 53 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt53P1R0Mapping : LegalModel.EnumerationMapping nvArt53P1R0Model :=
  nvArt53P1R0Model.mapSingleExplicit "期货经营机构、期货交易场所、期货结算机构的从业人员，国务院期货监督管理机构、期货业协会的工作人员，以及法律、行政法规和国务院期货监督管理机构规定禁止参与期货交易的其他人员，不得进行期货交易" [.clause]

@[norm_projection] def nvArt53P1R0Projection : LegalModel.EnumerationProjection nvArt53P1R0Model :=
  nvArt53P1R0Mapping.statement .prohibition "期货经营机构、期货交易场所、期货结算机构的从业人员，国务院期货监督管理机构、期货业协会的工作人员，以及法律、行政法规和国务院期货监督管理机构规定禁止参与期货交易的其他人员"
    (decode := nvArt53P1R0Mapping.decodeExact "不得进行期货交易" "期货经营机构、期货交易场所、期货结算机构的从业人员，国务院期货监督管理机构、期货业协会的工作人员，以及法律、行政法规和国务院期货监督管理机构规定禁止参与期货交易的其他人员，不得进行期货交易")

/-! ## 第 56 条（2 条抽取记录） -/

/-- 第 56 条第 1 款抽取记录 0（i_99，kind=permission）。 -/
@[legal_model] def nvArt56P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 56) "1" "交易者与期货经营机构等发生纠纷的，双方可以向行业协会等申请调解。").literalModel
    "期货和衍生品法第 56 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 56 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt56P1R0Mapping : LegalModel.EnumerationMapping nvArt56P1R0Model :=
  nvArt56P1R0Model.mapSingleExplicit "交易者与期货经营机构等发生纠纷的，双方可以向行业协会等申请调解" [.clause]

@[norm_projection] def nvArt56P1R0Projection : LegalModel.EnumerationProjection nvArt56P1R0Model :=
  nvArt56P1R0Mapping.statement .permission "交易者与期货经营机构等"
    (decode := nvArt56P1R0Mapping.decodeExact "可以向行业协会等申请调解" "交易者与期货经营机构等发生纠纷的，双方可以向行业协会等申请调解")
    (prerequisites := ["发生纠纷"])

/-- 第 56 条第 1 款抽取记录 1（i_99，kind=prohibition）。 -/
@[legal_model] def nvArt56P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 56) "1" "普通交易者与期货经营机构发生期货业务纠纷并提出调解请求的，期货经营机构不得拒绝。").literalModel
    "期货和衍生品法第 56 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 56 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt56P1R1Mapping : LegalModel.EnumerationMapping nvArt56P1R1Model :=
  nvArt56P1R1Model.mapSingleExplicit "普通交易者与期货经营机构发生期货业务纠纷并提出调解请求的，期货经营机构不得拒绝" [.clause]

@[norm_projection] def nvArt56P1R1Projection : LegalModel.EnumerationProjection nvArt56P1R1Model :=
  nvArt56P1R1Mapping.statement .prohibition "期货经营机构"
    (decode := nvArt56P1R1Mapping.decodeExact "不得拒绝调解请求" "普通交易者与期货经营机构发生期货业务纠纷并提出调解请求的，期货经营机构不得拒绝")
    (prerequisites := ["普通交易者与期货经营机构发生期货业务纠纷并提出调解请求"])

/-! ## 第 78 条（1 条抽取记录） -/

/-- 第 78 条第 1 款抽取记录 0（i_139，kind=prohibition）。 -/
@[legal_model] def nvArt78P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 78) "1" "禁止期货经营机构从事下列损害交易者利益的行为：").literalModel
    "期货和衍生品法第 78 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 78 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt78P1R0Mapping : LegalModel.EnumerationMapping nvArt78P1R0Model :=
  nvArt78P1R0Model.mapSingleExplicit "禁止期货经营机构从事下列损害交易者利益的行为：" [.clause]

@[norm_projection] def nvArt78P1R0Projection : LegalModel.EnumerationProjection nvArt78P1R0Model :=
  nvArt78P1R0Mapping.statement .prohibition "期货经营机构"
    (decode := nvArt78P1R0Mapping.decodeExact "从事下列损害交易者利益的行为：向交易者作出保证其资产本金不受损失或者取得最低收益承诺；与交易者约定分享利益、共担风险；违背交易者委托进行期货交易；隐瞒重要事项或者使用其他不正当手段，诱骗交易者交易；以虚假或者不确定的重大信息为依据向交易者提供交易建议；向交易者提供虚假成交回报；未将交易者交易指令下达到期货交易场所；挪用交易者保证金；未依照规定在期货保证金存管机构开立保证金账户，或者违规划转交易者保证金；利用为交易者提供服务的便利，获取不正当利益或者转嫁风险；其他损害交易者权益的行为" "禁止期货经营机构从事下列损害交易者利益的行为：")


/-- 第 78 条第 1 款完整原文范围映射（art78）。 -/
@[legal_model] def nvScopeArt78P1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 78) "1" "禁止期货经营机构从事下列损害交易者利益的行为：\n（一）向交易者作出保证其资产本金不受损失或者取得最低收益承诺；\n（二）与交易者约定分享利益、共担风险；\n（三）违背交易者委托进行期货交易；\n（四）隐瞒重要事项或者使用其他不正当手段，诱骗交易者交易；\n（五）以虚假或者不确定的重大信息为依据向交易者提供交易建议；\n（六）向交易者提供虚假成交回报；\n（七）未将交易者交易指令下达到期货交易场所；\n（八）挪用交易者保证金；\n（九）未依照规定在期货保证金存管机构开立保证金账户，或者违规划转交易者保证金；\n（十）利用为交易者提供服务的便利，获取不正当利益或者转嫁风险；\n（十一）其他损害交易者权益的行为。").literalModel
    "期货和衍生品法第 78 条第 1 款（来源 art78）完整原文范围逐字映射。"
    "仅用于核对第 78 条第 1 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 InvestorProtection 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt78P1Mapping : LegalModel.EnumerationMapping nvScopeArt78P1Model :=
  nvScopeArt78P1Model.mapSingleExplicit "禁止期货经营机构从事下列损害交易者利益的行为：\n（一）向交易者作出保证其资产本金不受损失或者取得最低收益承诺；\n（二）与交易者约定分享利益、共担风险；\n（三）违背交易者委托进行期货交易；\n（四）隐瞒重要事项或者使用其他不正当手段，诱骗交易者交易；\n（五）以虚假或者不确定的重大信息为依据向交易者提供交易建议；\n（六）向交易者提供虚假成交回报；\n（七）未将交易者交易指令下达到期货交易场所；\n（八）挪用交易者保证金；\n（九）未依照规定在期货保证金存管机构开立保证金账户，或者违规划转交易者保证金；\n（十）利用为交易者提供服务的便利，获取不正当利益或者转嫁风险；\n（十一）其他损害交易者权益的行为。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.InvestorProtection
