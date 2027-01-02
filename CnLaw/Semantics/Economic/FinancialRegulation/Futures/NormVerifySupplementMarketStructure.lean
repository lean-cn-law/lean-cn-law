import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》MarketStructure 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.MarketStructure

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 3 条（6 条抽取记录） -/

/-- 第 3 条第 1 款抽取记录 0（i_3，kind=definition）。 -/
@[legal_model] def nvArt3P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "1" "本法所称期货交易，是指以期货合约或者标准化期权合约为交易标的的交易活动。").literalModel
    "期货和衍生品法第 3 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P1R0Mapping : LegalModel.EnumerationMapping nvArt3P1R0Model :=
  nvArt3P1R0Model.mapSingleExplicit "本法所称期货交易，是指以期货合约或者标准化期权合约为交易标的的交易活动" [.clause]

@[norm_projection] def nvArt3P1R0Projection : LegalModel.EnumerationProjection nvArt3P1R0Model :=
  nvArt3P1R0Mapping.statement .composition "本法"
    (decode := nvArt3P1R0Mapping.decodeExact "界定期货交易为以期货合约或者标准化期权合约为交易标的的交易活动" "本法所称期货交易，是指以期货合约或者标准化期权合约为交易标的的交易活动")

/-- 第 3 条第 2 款抽取记录 0（i_4，kind=definition）。 -/
@[legal_model] def nvArt3P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "2" "本法所称衍生品交易，是指期货交易以外的，以互换合约、远期合约和非标准化期权合约及其组合为交易标的的交易活动。").literalModel
    "期货和衍生品法第 3 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P2R0Mapping : LegalModel.EnumerationMapping nvArt3P2R0Model :=
  nvArt3P2R0Model.mapSingleExplicit "本法所称衍生品交易，是指期货交易以外的，以互换合约、远期合约和非标准化期权合约及其组合为交易标的的交易活动" [.clause]

@[norm_projection] def nvArt3P2R0Projection : LegalModel.EnumerationProjection nvArt3P2R0Model :=
  nvArt3P2R0Mapping.statement .composition "本法"
    (decode := nvArt3P2R0Mapping.decodeExact "界定衍生品交易为期货交易以外的，以互换合约、远期合约和非标准化期权合约及其组合为交易标的的交易活动" "本法所称衍生品交易，是指期货交易以外的，以互换合约、远期合约和非标准化期权合约及其组合为交易标的的交易活动")
    (exceptions := ["期货交易以外"])

/-- 第 3 条第 3 款抽取记录 0（i_5，kind=definition）。 -/
@[legal_model] def nvArt3P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "3" "本法所称期货合约，是指期货交易场所统一制定的、约定在将来某一特定的时间和地点交割一定数量标的物的标准化合约。").literalModel
    "期货和衍生品法第 3 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P3R0Mapping : LegalModel.EnumerationMapping nvArt3P3R0Model :=
  nvArt3P3R0Model.mapSingleExplicit "本法所称期货合约，是指期货交易场所统一制定的、约定在将来某一特定的时间和地点交割一定数量标的物的标准化合约" [.clause]

@[norm_projection] def nvArt3P3R0Projection : LegalModel.EnumerationProjection nvArt3P3R0Model :=
  nvArt3P3R0Mapping.statement .composition "本法"
    (decode := nvArt3P3R0Mapping.decodeExact "界定期货合约为期货交易场所统一制定的、约定在将来某一特定的时间和地点交割一定数量标的物的标准化合约" "本法所称期货合约，是指期货交易场所统一制定的、约定在将来某一特定的时间和地点交割一定数量标的物的标准化合约")

/-- 第 3 条第 4 款抽取记录 0（i_6，kind=definition）。 -/
@[legal_model] def nvArt3P4R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "4" "本法所称期权合约，是指约定买方有权在将来某一时间以特定价格买入或者卖出约定标的物（包括期货合约）的标准化或非标准化合约。").literalModel
    "期货和衍生品法第 3 条第 4 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 4 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P4R0Mapping : LegalModel.EnumerationMapping nvArt3P4R0Model :=
  nvArt3P4R0Model.mapSingleExplicit "本法所称期权合约，是指约定买方有权在将来某一时间以特定价格买入或者卖出约定标的物（包括期货合约）的标准化或非标准化合约" [.clause]

@[norm_projection] def nvArt3P4R0Projection : LegalModel.EnumerationProjection nvArt3P4R0Model :=
  nvArt3P4R0Mapping.statement .composition "本法"
    (decode := nvArt3P4R0Mapping.decodeExact "界定期权合约为约定买方有权在将来某一时间以特定价格买入或者卖出约定标的物（包括期货合约）的标准化或非标准化合约" "本法所称期权合约，是指约定买方有权在将来某一时间以特定价格买入或者卖出约定标的物（包括期货合约）的标准化或非标准化合约")

/-- 第 3 条第 5 款抽取记录 0（i_7，kind=definition）。 -/
@[legal_model] def nvArt3P5R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "5" "本法所称互换合约，是指约定在将来某一特定时间内相互交换特定标的物的金融合约。").literalModel
    "期货和衍生品法第 3 条第 5 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 5 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P5R0Mapping : LegalModel.EnumerationMapping nvArt3P5R0Model :=
  nvArt3P5R0Model.mapSingleExplicit "本法所称互换合约，是指约定在将来某一特定时间内相互交换特定标的物的金融合约" [.clause]

@[norm_projection] def nvArt3P5R0Projection : LegalModel.EnumerationProjection nvArt3P5R0Model :=
  nvArt3P5R0Mapping.statement .composition "本法"
    (decode := nvArt3P5R0Mapping.decodeExact "界定互换合约为约定在将来某一特定时间内相互交换特定标的物的金融合约" "本法所称互换合约，是指约定在将来某一特定时间内相互交换特定标的物的金融合约")

/-- 第 3 条第 6 款抽取记录 0（i_8，kind=definition）。 -/
@[legal_model] def nvArt3P6R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 3) "6" "本法所称远期合约，是指期货合约以外的，约定在将来某一特定的时间和地点交割一定数量标的物的金融合约。").literalModel
    "期货和衍生品法第 3 条第 6 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 3 条第 6 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt3P6R0Mapping : LegalModel.EnumerationMapping nvArt3P6R0Model :=
  nvArt3P6R0Model.mapSingleExplicit "本法所称远期合约，是指期货合约以外的，约定在将来某一特定的时间和地点交割一定数量标的物的金融合约" [.clause]

@[norm_projection] def nvArt3P6R0Projection : LegalModel.EnumerationProjection nvArt3P6R0Model :=
  nvArt3P6R0Mapping.statement .composition "本法"
    (decode := nvArt3P6R0Mapping.decodeExact "界定远期合约为期货合约以外的，约定在将来某一特定的时间和地点交割一定数量标的物的金融合约" "本法所称远期合约，是指期货合约以外的，约定在将来某一特定的时间和地点交割一定数量标的物的金融合约")
    (exceptions := ["期货合约以外"])

/-! ## 第 4 条（4 条抽取记录） -/

/-- 第 4 条第 1 款抽取记录 0（i_9，kind=purpose）。 -/
@[legal_model] def nvArt4P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 4) "1" "国家支持期货市场健康发展，发挥发现价格、管理风险、配置资源的功能。").literalModel
    "期货和衍生品法第 4 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 4 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt4P1R0Mapping : LegalModel.EnumerationMapping nvArt4P1R0Model :=
  nvArt4P1R0Model.mapSingleExplicit "国家支持期货市场健康发展，发挥发现价格、管理风险、配置资源的功能" [.clause]

@[norm_projection] def nvArt4P1R0Projection : LegalModel.EnumerationProjection nvArt4P1R0Model :=
  nvArt4P1R0Mapping.statement .purpose "国家"
    (decode := nvArt4P1R0Mapping.decodeExact "支持期货市场健康发展，发挥发现价格、管理风险、配置资源的功能" "国家支持期货市场健康发展，发挥发现价格、管理风险、配置资源的功能")

/-- 第 4 条第 2 款抽取记录 0（i_10，kind=purpose）。 -/
@[legal_model] def nvArt4P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 4) "2" "国家鼓励利用期货市场和衍生品市场从事套期保值等风险管理活动。").literalModel
    "期货和衍生品法第 4 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 4 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt4P2R0Mapping : LegalModel.EnumerationMapping nvArt4P2R0Model :=
  nvArt4P2R0Model.mapSingleExplicit "国家鼓励利用期货市场和衍生品市场从事套期保值等风险管理活动" [.clause]

@[norm_projection] def nvArt4P2R0Projection : LegalModel.EnumerationProjection nvArt4P2R0Model :=
  nvArt4P2R0Mapping.statement .purpose "国家"
    (decode := nvArt4P2R0Mapping.decodeExact "鼓励利用期货市场和衍生品市场从事套期保值等风险管理活动" "国家鼓励利用期货市场和衍生品市场从事套期保值等风险管理活动")

/-- 第 4 条第 3 款抽取记录 0（i_11，kind=purpose）。 -/
@[legal_model] def nvArt4P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 4) "3" "国家采取措施推动农产品期货市场和衍生品市场发展，引导国内农产品生产经营。").literalModel
    "期货和衍生品法第 4 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 4 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt4P3R0Mapping : LegalModel.EnumerationMapping nvArt4P3R0Model :=
  nvArt4P3R0Model.mapSingleExplicit "国家采取措施推动农产品期货市场和衍生品市场发展，引导国内农产品生产经营" [.clause]

@[norm_projection] def nvArt4P3R0Projection : LegalModel.EnumerationProjection nvArt4P3R0Model :=
  nvArt4P3R0Mapping.statement .purpose "国家"
    (decode := nvArt4P3R0Mapping.decodeExact "采取措施推动农产品期货市场和衍生品市场发展，引导国内农产品生产经营" "国家采取措施推动农产品期货市场和衍生品市场发展，引导国内农产品生产经营")

/-- 第 4 条第 4 款抽取记录 0（i_12，kind=definition）。 -/
@[legal_model] def nvArt4P4R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 4) "4" "本法所称套期保值，是指交易者为管理因其资产、负债等价值变化产生的风险而达成与上述资产、负债等基本吻合的期货交易和衍生品交易的活动。").literalModel
    "期货和衍生品法第 4 条第 4 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 4 条第 4 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt4P4R0Mapping : LegalModel.EnumerationMapping nvArt4P4R0Model :=
  nvArt4P4R0Model.mapSingleExplicit "本法所称套期保值，是指交易者为管理因其资产、负债等价值变化产生的风险而达成与上述资产、负债等基本吻合的期货交易和衍生品交易的活动" [.clause]

@[norm_projection] def nvArt4P4R0Projection : LegalModel.EnumerationProjection nvArt4P4R0Model :=
  nvArt4P4R0Mapping.statement .composition "本法"
    (decode := nvArt4P4R0Mapping.decodeExact "界定套期保值为交易者为管理因其资产、负债等价值变化产生的风险而达成与上述资产、负债等基本吻合的期货交易和衍生品交易的活动" "本法所称套期保值，是指交易者为管理因其资产、负债等价值变化产生的风险而达成与上述资产、负债等基本吻合的期货交易和衍生品交易的活动")

/-! ## 第 11 条（3 条抽取记录） -/

/-- 第 11 条第 1 款抽取记录 0（i_20，kind=duty）。 -/
@[legal_model] def nvArt11P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 11) "1" "期货交易应当在依法设立的期货交易所或者国务院期货监督管理机构依法批准组织开展期货交易的其他期货交易场所（以下统称期货交易场所），采用公开的集中交易方式或者国务院期货监督管理机构批准的其他方式进行。").literalModel
    "期货和衍生品法第 11 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 11 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt11P1R0Mapping : LegalModel.EnumerationMapping nvArt11P1R0Model :=
  nvArt11P1R0Model.mapSingleExplicit "期货交易应当在依法设立的期货交易所或者国务院期货监督管理机构依法批准组织开展期货交易的其他期货交易场所（以下统称期货交易场所），采用公开的集中交易方式或者国务院期货监督管理机构批准的其他方式进行" [.clause]

@[norm_projection] def nvArt11P1R0Projection : LegalModel.EnumerationProjection nvArt11P1R0Model :=
  nvArt11P1R0Mapping.statement .duty "期货交易参与者"
    (decode := nvArt11P1R0Mapping.decodeExact "在依法设立的期货交易所或者国务院期货监督管理机构依法批准组织开展期货交易的其他期货交易场所，采用公开的集中交易方式或者国务院期货监督管理机构批准的其他方式进行" "期货交易应当在依法设立的期货交易所或者国务院期货监督管理机构依法批准组织开展期货交易的其他期货交易场所（以下统称期货交易场所），采用公开的集中交易方式或者国务院期货监督管理机构批准的其他方式进行")

/-- 第 11 条第 2 款抽取记录 0（i_21，kind=prohibition）。 -/
@[legal_model] def nvArt11P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 11) "2" "禁止在期货交易场所之外进行期货交易。").literalModel
    "期货和衍生品法第 11 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 11 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt11P2R0Mapping : LegalModel.EnumerationMapping nvArt11P2R0Model :=
  nvArt11P2R0Model.mapSingleExplicit "禁止在期货交易场所之外进行期货交易" [.clause]

@[norm_projection] def nvArt11P2R0Projection : LegalModel.EnumerationProjection nvArt11P2R0Model :=
  nvArt11P2R0Mapping.statement .prohibition "任何单位和个人"
    (decode := nvArt11P2R0Mapping.decodeExact "禁止在期货交易场所之外进行期货交易" "禁止在期货交易场所之外进行期货交易")

/-- 第 11 条第 3 款抽取记录 0（i_22，kind=permission）。 -/
@[legal_model] def nvArt11P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 11) "3" "衍生品交易，可以采用协议交易或者国务院规定的其他交易方式进行。").literalModel
    "期货和衍生品法第 11 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 11 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt11P3R0Mapping : LegalModel.EnumerationMapping nvArt11P3R0Model :=
  nvArt11P3R0Model.mapSingleExplicit "衍生品交易，可以采用协议交易或者国务院规定的其他交易方式进行" [.clause]

@[norm_projection] def nvArt11P3R0Projection : LegalModel.EnumerationProjection nvArt11P3R0Model :=
  nvArt11P3R0Mapping.statement .permission "衍生品交易参与者"
    (decode := nvArt11P3R0Mapping.decodeExact "可以采用协议交易或者国务院规定的其他交易方式进行" "衍生品交易，可以采用协议交易或者国务院规定的其他交易方式进行")

/-! ## 第 30 条（2 条抽取记录） -/

/-- 第 30 条第 1 款抽取记录 0（i_55，kind=permission）。 -/
@[legal_model] def nvArt30P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 30) "1" "依法设立的场所，经国务院授权的部门或者国务院期货监督管理机构审批，可以组织开展衍生品交易。").literalModel
    "期货和衍生品法第 30 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 30 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt30P1R0Mapping : LegalModel.EnumerationMapping nvArt30P1R0Model :=
  nvArt30P1R0Model.mapSingleExplicit "依法设立的场所，经国务院授权的部门或者国务院期货监督管理机构审批，可以组织开展衍生品交易" [.clause]

@[norm_projection] def nvArt30P1R0Projection : LegalModel.EnumerationProjection nvArt30P1R0Model :=
  nvArt30P1R0Mapping.statement .permission "依法设立的场所"
    (decode := nvArt30P1R0Mapping.decodeExact "可以组织开展衍生品交易" "依法设立的场所，经国务院授权的部门或者国务院期货监督管理机构审批，可以组织开展衍生品交易")
    (prerequisites := ["经国务院授权的部门或者国务院期货监督管理机构审批"])

/-- 第 30 条第 2 款抽取记录 0（i_56，kind=duty）。 -/
@[legal_model] def nvArt30P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 30) "2" "组织开展衍生品交易的场所制定的交易规则，应当公平保护交易参与各方合法权益和防范市场风险，并报国务院授权的部门或者国务院期货监督管理机构批准。").literalModel
    "期货和衍生品法第 30 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 30 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt30P2R0Mapping : LegalModel.EnumerationMapping nvArt30P2R0Model :=
  nvArt30P2R0Model.mapSingleExplicit "组织开展衍生品交易的场所制定的交易规则，应当公平保护交易参与各方合法权益和防范市场风险，并报国务院授权的部门或者国务院期货监督管理机构批准" [.clause]

@[norm_projection] def nvArt30P2R0Projection : LegalModel.EnumerationProjection nvArt30P2R0Model :=
  nvArt30P2R0Mapping.statement .duty "组织开展衍生品交易的场所"
    (decode := nvArt30P2R0Mapping.decodeExact "制定的交易规则应当公平保护交易参与各方合法权益和防范市场风险，并报国务院授权的部门或者国务院期货监督管理机构批准" "组织开展衍生品交易的场所制定的交易规则，应当公平保护交易参与各方合法权益和防范市场风险，并报国务院授权的部门或者国务院期货监督管理机构批准")

/-! ## 第 32 条（1 条抽取记录） -/

/-- 第 32 条第 1 款抽取记录 0（i_58，kind=definition）。 -/
@[legal_model] def nvArt32P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 32) "1" "衍生品交易采用主协议方式的，主协议、主协议项下的全部补充协议以及交易双方就各项具体交易作出的约定等，共同构成交易双方之间一个完整的单一协议，具有法律约束力。").literalModel
    "期货和衍生品法第 32 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 32 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt32P1R0Mapping : LegalModel.EnumerationMapping nvArt32P1R0Model :=
  nvArt32P1R0Model.mapSingleExplicit "衍生品交易采用主协议方式的，主协议、主协议项下的全部补充协议以及交易双方就各项具体交易作出的约定等，共同构成交易双方之间一个完整的单一协议，具有法律约束力" [.clause]

@[norm_projection] def nvArt32P1R0Projection : LegalModel.EnumerationProjection nvArt32P1R0Model :=
  nvArt32P1R0Mapping.statement .composition "衍生品交易双方"
    (decode := nvArt32P1R0Mapping.decodeExact "主协议、主协议项下的全部补充协议以及交易双方就各项具体交易作出的约定等，共同构成交易双方之间一个完整的单一协议，具有法律约束力" "衍生品交易采用主协议方式的，主协议、主协议项下的全部补充协议以及交易双方就各项具体交易作出的约定等，共同构成交易双方之间一个完整的单一协议，具有法律约束力")
    (prerequisites := ["衍生品交易采用主协议方式"])

/-! ## 第 35 条（2 条抽取记录） -/

/-- 第 35 条第 1 款抽取记录 0（i_61，kind=permission）。 -/
@[legal_model] def nvArt35P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 35) "1" "依法采用主协议方式从事衍生品交易的，发生约定的情形时，可以依照协议约定终止交易，并按净额对协议项下的全部交易盈亏进行结算。").literalModel
    "期货和衍生品法第 35 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 35 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt35P1R0Mapping : LegalModel.EnumerationMapping nvArt35P1R0Model :=
  nvArt35P1R0Model.mapSingleExplicit "依法采用主协议方式从事衍生品交易的，发生约定的情形时，可以依照协议约定终止交易，并按净额对协议项下的全部交易盈亏进行结算" [.clause]

@[norm_projection] def nvArt35P1R0Projection : LegalModel.EnumerationProjection nvArt35P1R0Model :=
  nvArt35P1R0Mapping.statement .permission "依法采用主协议方式从事衍生品交易的交易方"
    (decode := nvArt35P1R0Mapping.decodeExact "可以依照协议约定终止交易，并按净额对协议项下的全部交易盈亏进行结算" "依法采用主协议方式从事衍生品交易的，发生约定的情形时，可以依照协议约定终止交易，并按净额对协议项下的全部交易盈亏进行结算")
    (prerequisites := ["发生约定的情形"])

/-- 第 35 条第 2 款抽取记录 0（i_62，kind=effect）。 -/
@[legal_model] def nvArt35P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 35) "2" "依照前款规定进行的净额结算，不因交易任何一方依法进入破产程序而中止、无效或者撤销。").literalModel
    "期货和衍生品法第 35 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 35 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt35P2R0Mapping : LegalModel.EnumerationMapping nvArt35P2R0Model :=
  nvArt35P2R0Model.mapSingleExplicit "依照前款规定进行的净额结算，不因交易任何一方依法进入破产程序而中止、无效或者撤销" [.clause]

@[norm_projection] def nvArt35P2R0Projection : LegalModel.EnumerationProjection nvArt35P2R0Model :=
  nvArt35P2R0Mapping.statement .effect "依照前款规定进行的净额结算"
    (decode := nvArt35P2R0Mapping.decodeExact "不因交易任何一方依法进入破产程序而中止、无效或者撤销" "依照前款规定进行的净额结算，不因交易任何一方依法进入破产程序而中止、无效或者撤销")
    (prerequisites := ["交易任何一方依法进入破产程序"])

/-! ## 第 37 条（4 条抽取记录） -/

/-- 第 37 条第 1 款抽取记录 0（i_64，kind=permission）。 -/
@[legal_model] def nvArt37P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 37) "1" "衍生品交易，由国务院授权的部门或者国务院期货监督管理机构批准的结算机构作为中央对手方进行集中结算的，可以依法进行终止净额结算").literalModel
    "期货和衍生品法第 37 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 37 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt37P1R0Mapping : LegalModel.EnumerationMapping nvArt37P1R0Model :=
  nvArt37P1R0Model.mapSingleExplicit "衍生品交易，由国务院授权的部门或者国务院期货监督管理机构批准的结算机构作为中央对手方进行集中结算的，可以依法进行终止净额结算" [.clause]

@[norm_projection] def nvArt37P1R0Projection : LegalModel.EnumerationProjection nvArt37P1R0Model :=
  nvArt37P1R0Mapping.statement .permission "经批准的结算机构"
    (decode := nvArt37P1R0Mapping.decodeExact "作为中央对手方进行集中结算时，可以依法进行终止净额结算" "衍生品交易，由国务院授权的部门或者国务院期货监督管理机构批准的结算机构作为中央对手方进行集中结算的，可以依法进行终止净额结算")
    (prerequisites := ["衍生品交易由国务院授权的部门或者国务院期货监督管理机构批准的结算机构作为中央对手方进行集中结算"])

/-- 第 37 条第 1 款抽取记录 1（i_64，kind=duty）。 -/
@[legal_model] def nvArt37P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 37) "1" "结算财产应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行").literalModel
    "期货和衍生品法第 37 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅核对原文与抽取字段；MarketStructure 的 seizure_barred_iff 中第三项为真表示禁止查封等措施。"
    [.clause]

@[legal_model] def nvArt37P1R1Mapping : LegalModel.EnumerationMapping nvArt37P1R1Model :=
  nvArt37P1R1Model.mapSingleExplicit "结算财产应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行" [.clause]

@[norm_projection] def nvArt37P1R1Projection : LegalModel.EnumerationProjection nvArt37P1R1Model :=
  nvArt37P1R1Mapping.statement .duty "结算财产"
    (decode := nvArt37P1R1Mapping.decodeExact "应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行" "结算财产应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行")
    (prerequisites := ["衍生品交易由经批准的结算机构作为中央对手方进行集中结算"])

/-- 第 37 条第 1 款抽取记录 2（i_64，kind=prohibition）。 -/
@[legal_model] def nvArt37P1R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 37) "1" "在结算和交割完成前，任何人不得动用").literalModel
    "期货和衍生品法第 37 条第 1 款抽取记录 2 的规范原文逐字映射。"
    "仅核对原文与抽取字段；MarketStructure 的 use_before_completion_barred_iff 中第四项为真表示完成前禁止动用。"
    [.clause]

@[legal_model] def nvArt37P1R2Mapping : LegalModel.EnumerationMapping nvArt37P1R2Model :=
  nvArt37P1R2Model.mapSingleExplicit "在结算和交割完成前，任何人不得动用" [.clause]

@[norm_projection] def nvArt37P1R2Projection : LegalModel.EnumerationProjection nvArt37P1R2Model :=
  nvArt37P1R2Mapping.statement .prohibition "任何人"
    (decode := nvArt37P1R2Mapping.decodeExact "不得动用结算财产" "在结算和交割完成前，任何人不得动用")
    (prerequisites := ["在结算和交割完成前"])
    (proceduralTiming := some "在结算和交割完成前")

/-- 第 37 条第 2 款抽取记录 0（i_65，kind=effect）。 -/
@[legal_model] def nvArt37P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 37) "2" "依法进行的集中结算，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。").literalModel
    "期货和衍生品法第 37 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 37 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 MarketStructure 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt37P2R0Mapping : LegalModel.EnumerationMapping nvArt37P2R0Model :=
  nvArt37P2R0Model.mapSingleExplicit "依法进行的集中结算，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销" [.clause]

@[norm_projection] def nvArt37P2R0Projection : LegalModel.EnumerationProjection nvArt37P2R0Model :=
  nvArt37P2R0Mapping.statement .effect "依法进行的集中结算"
    (decode := nvArt37P2R0Mapping.decodeExact "不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销" "依法进行的集中结算，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销")
    (prerequisites := ["参与结算的任何一方依法进入破产程序"])

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.MarketStructure
