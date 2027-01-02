import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》TradingRules 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.TradingRules

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 18 条（2 条抽取记录） -/

/-- 第 18 条第 1 款抽取记录 0（i_36，kind=duty）。 -/
@[legal_model] def nvArt18P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 18) "1" "交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户。").literalModel
    "期货和衍生品法第 18 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 18 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt18P1R0Mapping : LegalModel.EnumerationMapping nvArt18P1R0Model :=
  nvArt18P1R0Model.mapSingleExplicit "交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户" [.clause]

@[norm_projection] def nvArt18P1R0Projection : LegalModel.EnumerationProjection nvArt18P1R0Model :=
  nvArt18P1R0Mapping.statement .duty "交易者"
    (decode := nvArt18P1R0Mapping.decodeExact "持有证明身份的合法证件，以本人名义申请开立账户" "交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户")
    (prerequisites := ["进行期货交易"])

/-- 第 18 条第 2 款抽取记录 0（i_37，kind=prohibition）。 -/
@[legal_model] def nvArt18P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 18) "2" "任何单位和个人不得违反规定，出借自己的期货账户或者借用他人的期货账户从事期货交易。").literalModel
    "期货和衍生品法第 18 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 18 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt18P2R0Mapping : LegalModel.EnumerationMapping nvArt18P2R0Model :=
  nvArt18P2R0Model.mapSingleExplicit "任何单位和个人不得违反规定，出借自己的期货账户或者借用他人的期货账户从事期货交易" [.clause]

@[norm_projection] def nvArt18P2R0Projection : LegalModel.EnumerationProjection nvArt18P2R0Model :=
  nvArt18P2R0Mapping.statement .prohibition "任何单位和个人"
    (decode := nvArt18P2R0Mapping.decodeExact "违反规定，出借自己的期货账户或者借用他人的期货账户从事期货交易" "任何单位和个人不得违反规定，出借自己的期货账户或者借用他人的期货账户从事期货交易")

/-! ## 第 20 条（2 条抽取记录） -/

/-- 第 20 条第 1 款抽取记录 0（i_39，kind=permission）。 -/
@[legal_model] def nvArt20P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 20) "1" "交易者委托期货经营机构进行交易的，可以通过书面、电话、自助终端、网络等方式下达交易指令。").literalModel
    "期货和衍生品法第 20 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 20 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt20P1R0Mapping : LegalModel.EnumerationMapping nvArt20P1R0Model :=
  nvArt20P1R0Model.mapSingleExplicit "交易者委托期货经营机构进行交易的，可以通过书面、电话、自助终端、网络等方式下达交易指令" [.clause]

@[norm_projection] def nvArt20P1R0Projection : LegalModel.EnumerationProjection nvArt20P1R0Model :=
  nvArt20P1R0Mapping.statement .permission "交易者"
    (decode := nvArt20P1R0Mapping.decodeExact "通过书面、电话、自助终端、网络等方式下达交易指令" "交易者委托期货经营机构进行交易的，可以通过书面、电话、自助终端、网络等方式下达交易指令")
    (prerequisites := ["委托期货经营机构进行交易"])

/-- 第 20 条第 1 款抽取记录 1（i_39，kind=duty）。 -/
@[legal_model] def nvArt20P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 20) "1" "交易指令应当明确、具体、全面。").literalModel
    "期货和衍生品法第 20 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 20 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt20P1R1Mapping : LegalModel.EnumerationMapping nvArt20P1R1Model :=
  nvArt20P1R1Model.mapSingleExplicit "交易指令应当明确、具体、全面" [.clause]

@[norm_projection] def nvArt20P1R1Projection : LegalModel.EnumerationProjection nvArt20P1R1Model :=
  nvArt20P1R1Mapping.statement .duty "交易指令"
    (decode := nvArt20P1R1Mapping.decodeExact "应当明确、具体、全面" "交易指令应当明确、具体、全面")

/-! ## 第 21 条（2 条抽取记录） -/

/-- 第 21 条第 1 款抽取记录 0（i_40，kind=duty）。 -/
@[legal_model] def nvArt21P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 21) "1" "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院期货监督管理机构的规定，并向期货交易场所报告").literalModel
    "期货和衍生品法第 21 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 21 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt21P1R0Mapping : LegalModel.EnumerationMapping nvArt21P1R0Model :=
  nvArt21P1R0Model.mapSingleExplicit "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院期货监督管理机构的规定，并向期货交易场所报告" [.clause]

@[norm_projection] def nvArt21P1R0Projection : LegalModel.EnumerationProjection nvArt21P1R0Model :=
  nvArt21P1R0Mapping.statement .duty "通过计算机程序自动生成或者下达交易指令进行程序化交易的主体"
    (decode := nvArt21P1R0Mapping.decodeExact "应当符合国务院期货监督管理机构的规定，并向期货交易场所报告" "通过计算机程序自动生成或者下达交易指令进行程序化交易的，应当符合国务院期货监督管理机构的规定，并向期货交易场所报告")

/-- 第 21 条第 1 款抽取记录 1（i_40，kind=prohibition）。 -/
@[legal_model] def nvArt21P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 21) "1" "不得影响期货交易场所系统安全或者正常交易秩序。").literalModel
    "期货和衍生品法第 21 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 21 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt21P1R1Mapping : LegalModel.EnumerationMapping nvArt21P1R1Model :=
  nvArt21P1R1Model.mapSingleExplicit "不得影响期货交易场所系统安全或者正常交易秩序" [.clause]

@[norm_projection] def nvArt21P1R1Projection : LegalModel.EnumerationProjection nvArt21P1R1Model :=
  nvArt21P1R1Mapping.statement .prohibition "通过计算机程序自动生成或者下达交易指令进行程序化交易的主体"
    (decode := nvArt21P1R1Mapping.decodeExact "影响期货交易场所系统安全或者正常交易秩序" "不得影响期货交易场所系统安全或者正常交易秩序")

/-! ## 第 22 条（5 条抽取记录） -/

/-- 第 22 条第 1 款抽取记录 0（i_41，kind=other）。 -/
@[legal_model] def nvArt22P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "1" "期货交易实行保证金制度，期货结算机构向结算参与人收取保证金，结算参与人向交易者收取保证金。保证金用于结算和履约保障。").literalModel
    "期货和衍生品法第 22 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 22 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt22P1R0Mapping : LegalModel.EnumerationMapping nvArt22P1R0Model :=
  nvArt22P1R0Model.mapSingleExplicit "期货交易实行保证金制度，期货结算机构向结算参与人收取保证金，结算参与人向交易者收取保证金。保证金用于结算和履约保障" [.clause]

@[norm_projection] def nvArt22P1R0Projection : LegalModel.EnumerationProjection nvArt22P1R0Model :=
  nvArt22P1R0Mapping.statement .other "期货结算机构、结算参与人"
    (decode := nvArt22P1R0Mapping.decodeExact "期货交易实行保证金制度，期货结算机构向结算参与人收取保证金，结算参与人向交易者收取保证金。保证金用于结算和履约保障" "期货交易实行保证金制度，期货结算机构向结算参与人收取保证金，结算参与人向交易者收取保证金。保证金用于结算和履约保障")

/-- 第 22 条第 2 款抽取记录 0（i_42，kind=permission）。 -/
@[legal_model] def nvArt22P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "2" "以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行。").literalModel
    "期货和衍生品法第 22 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 22 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt22P2R0Mapping : LegalModel.EnumerationMapping nvArt22P2R0Model :=
  nvArt22P2R0Model.mapSingleExplicit "以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行" [.clause]

@[norm_projection] def nvArt22P2R0Projection : LegalModel.EnumerationProjection nvArt22P2R0Model :=
  nvArt22P2R0Mapping.statement .permission "以有价证券等作为保证金的当事人"
    (decode := nvArt22P2R0Mapping.decodeExact "可以依法通过质押等具有履约保障功能的方式提供保证金" "以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行")
    (prerequisites := ["以有价证券等作为保证金"])

/-- 第 22 条第 3 款抽取记录 0（i_43，kind=duty）。 -/
@[legal_model] def nvArt22P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "3" "期货结算机构、结算参与人收取的保证金的形式、比例等应当符合国务院期货监督管理机构的规定。").literalModel
    "期货和衍生品法第 22 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 22 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt22P3R0Mapping : LegalModel.EnumerationMapping nvArt22P3R0Model :=
  nvArt22P3R0Model.mapSingleExplicit "期货结算机构、结算参与人收取的保证金的形式、比例等应当符合国务院期货监督管理机构的规定" [.clause]

@[norm_projection] def nvArt22P3R0Projection : LegalModel.EnumerationProjection nvArt22P3R0Model :=
  nvArt22P3R0Mapping.statement .duty "期货结算机构、结算参与人"
    (decode := nvArt22P3R0Mapping.decodeExact "收取的保证金的形式、比例等应当符合国务院期货监督管理机构的规定" "期货结算机构、结算参与人收取的保证金的形式、比例等应当符合国务院期货监督管理机构的规定")

/-- 第 22 条第 4 款抽取记录 0（i_44，kind=duty）。 -/
@[legal_model] def nvArt22P4R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "4" "交易者进行标准化期权合约交易的，卖方应当缴纳保证金，买方应当支付权利金。").literalModel
    "期货和衍生品法第 22 条第 4 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 22 条第 4 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt22P4R0Mapping : LegalModel.EnumerationMapping nvArt22P4R0Model :=
  nvArt22P4R0Model.mapSingleExplicit "交易者进行标准化期权合约交易的，卖方应当缴纳保证金，买方应当支付权利金" [.clause]

@[norm_projection] def nvArt22P4R0Projection : LegalModel.EnumerationProjection nvArt22P4R0Model :=
  nvArt22P4R0Mapping.statement .duty "卖方"
    (decode := nvArt22P4R0Mapping.decodeExact "应当缴纳保证金" "交易者进行标准化期权合约交易的，卖方应当缴纳保证金，买方应当支付权利金")
    (prerequisites := ["交易者进行标准化期权合约交易"])

/-- 第 22 条第 5 款抽取记录 0（i_45，kind=definition）。 -/
@[legal_model] def nvArt22P5R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "5" "前款所称权利金是指买方支付的用于购买标准化期权合约的资金。").literalModel
    "期货和衍生品法第 22 条第 5 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 22 条第 5 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt22P5R0Mapping : LegalModel.EnumerationMapping nvArt22P5R0Model :=
  nvArt22P5R0Model.mapSingleExplicit "前款所称权利金是指买方支付的用于购买标准化期权合约的资金" [.clause]

@[norm_projection] def nvArt22P5R0Projection : LegalModel.EnumerationProjection nvArt22P5R0Model :=
  nvArt22P5R0Mapping.statement .composition "本法"
    (decode := nvArt22P5R0Mapping.decodeExact "界定权利金为买方支付的用于购买标准化期权合约的资金" "前款所称权利金是指买方支付的用于购买标准化期权合约的资金")
    (territorialScope := some "标准化期权合约")

/-! ## 第 23 条（3 条抽取记录） -/

/-- 第 23 条第 1 款抽取记录 0（i_46，kind=other）。 -/
@[legal_model] def nvArt23P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 23) "1" "期货交易实行持仓限额制度，防范合约持仓过度集中的风险。").literalModel
    "期货和衍生品法第 23 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 23 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt23P1R0Mapping : LegalModel.EnumerationMapping nvArt23P1R0Model :=
  nvArt23P1R0Model.mapSingleExplicit "期货交易实行持仓限额制度，防范合约持仓过度集中的风险" [.clause]

@[norm_projection] def nvArt23P1R0Projection : LegalModel.EnumerationProjection nvArt23P1R0Model :=
  nvArt23P1R0Mapping.statement .other "期货交易"
    (decode := nvArt23P1R0Mapping.decodeExact "实行持仓限额制度，防范合约持仓过度集中的风险" "期货交易实行持仓限额制度，防范合约持仓过度集中的风险")

/-- 第 23 条第 2 款抽取记录 0（i_47，kind=permission）。 -/
@[legal_model] def nvArt23P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 23) "2" "从事套期保值等风险管理活动的，可以申请持仓限额豁免。").literalModel
    "期货和衍生品法第 23 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 23 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt23P2R0Mapping : LegalModel.EnumerationMapping nvArt23P2R0Model :=
  nvArt23P2R0Model.mapSingleExplicit "从事套期保值等风险管理活动的，可以申请持仓限额豁免" [.clause]

@[norm_projection] def nvArt23P2R0Projection : LegalModel.EnumerationProjection nvArt23P2R0Model :=
  nvArt23P2R0Mapping.statement .permission "从事套期保值等风险管理活动的交易者"
    (decode := nvArt23P2R0Mapping.decodeExact "可以申请持仓限额豁免" "从事套期保值等风险管理活动的，可以申请持仓限额豁免")

/-- 第 23 条第 3 款抽取记录 0（i_48，kind=power）。 -/
@[legal_model] def nvArt23P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 23) "3" "持仓限额、套期保值的管理办法由国务院期货监督管理机构制定。").literalModel
    "期货和衍生品法第 23 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 23 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt23P3R0Mapping : LegalModel.EnumerationMapping nvArt23P3R0Model :=
  nvArt23P3R0Model.mapSingleExplicit "持仓限额、套期保值的管理办法由国务院期货监督管理机构制定" [.clause]

@[norm_projection] def nvArt23P3R0Projection : LegalModel.EnumerationProjection nvArt23P3R0Model :=
  nvArt23P3R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt23P3R0Mapping.decodeExact "制定持仓限额、套期保值的管理办法" "持仓限额、套期保值的管理办法由国务院期货监督管理机构制定")

/-! ## 第 24 条（1 条抽取记录） -/

/-- 第 24 条第 1 款抽取记录 0（i_49，kind=duty）。 -/
@[legal_model] def nvArt24P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 24) "1" "交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系。").literalModel
    "期货和衍生品法第 24 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 24 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt24P1R0Mapping : LegalModel.EnumerationMapping nvArt24P1R0Model :=
  nvArt24P1R0Model.mapSingleExplicit "交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系" [.clause]

@[norm_projection] def nvArt24P1R0Projection : LegalModel.EnumerationProjection nvArt24P1R0Model :=
  nvArt24P1R0Mapping.statement .duty "交易者"
    (decode := nvArt24P1R0Mapping.decodeExact "应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系" "交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系")

/-! ## 第 28 条（1 条抽取记录） -/

/-- 第 28 条第 1 款抽取记录 0（i_53，kind=prohibition）。 -/
@[legal_model] def nvArt28P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 28) "1" "任何单位和个人不得违规使用信贷资金、财政资金进行期货交易。").literalModel
    "期货和衍生品法第 28 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 28 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt28P1R0Mapping : LegalModel.EnumerationMapping nvArt28P1R0Model :=
  nvArt28P1R0Model.mapSingleExplicit "任何单位和个人不得违规使用信贷资金、财政资金进行期货交易" [.clause]

@[norm_projection] def nvArt28P1R0Projection : LegalModel.EnumerationProjection nvArt28P1R0Model :=
  nvArt28P1R0Mapping.statement .prohibition "任何单位和个人"
    (decode := nvArt28P1R0Mapping.decodeExact "不得违规使用信贷资金、财政资金进行期货交易" "任何单位和个人不得违规使用信贷资金、财政资金进行期货交易")


/-- 第 18 条第 1 款完整原文范围映射（art18p1）。 -/
@[legal_model] def nvScopeArt18P1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 18) "1" "期货交易实行账户实名制。交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户。").literalModel
    "期货和衍生品法第 18 条第 1 款（来源 art18p1）完整原文范围逐字映射。"
    "仅用于核对第 18 条第 1 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt18P1Mapping : LegalModel.EnumerationMapping nvScopeArt18P1Model :=
  nvScopeArt18P1Model.mapSingleExplicit "期货交易实行账户实名制。交易者进行期货交易的，应当持有证明身份的合法证件，以本人名义申请开立账户。" [.clause]


/-- 第 22 条第 2 款完整原文范围映射（art22p2）。 -/
@[legal_model] def nvScopeArt22P2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 22) "2" "保证金的形式包括现金，国债、股票、基金份额、标准仓单等流动性强的有价证券，以及国务院期货监督管理机构规定的其他财产。以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行。").literalModel
    "期货和衍生品法第 22 条第 2 款（来源 art22p2）完整原文范围逐字映射。"
    "仅用于核对第 22 条第 2 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt22P2Mapping : LegalModel.EnumerationMapping nvScopeArt22P2Model :=
  nvScopeArt22P2Model.mapSingleExplicit "保证金的形式包括现金，国债、股票、基金份额、标准仓单等流动性强的有价证券，以及国务院期货监督管理机构规定的其他财产。以有价证券等作为保证金的，可以依法通过质押等具有履约保障功能的方式进行。" [.clause]


/-- 第 24 条第 1 款完整原文范围映射（art24）。 -/
@[legal_model] def nvScopeArt24P1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 24) "1" "期货交易实行交易者实际控制关系报备管理制度。交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系。").literalModel
    "期货和衍生品法第 24 条第 1 款（来源 art24）完整原文范围逐字映射。"
    "仅用于核对第 24 条第 1 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 TradingRules 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt24P1Mapping : LegalModel.EnumerationMapping nvScopeArt24P1Model :=
  nvScopeArt24P1Model.mapSingleExplicit "期货交易实行交易者实际控制关系报备管理制度。交易者应当按照国务院期货监督管理机构的规定向期货经营机构或者期货交易场所报备实际控制关系。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.TradingRules
