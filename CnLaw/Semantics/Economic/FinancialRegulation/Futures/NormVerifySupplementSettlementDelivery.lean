import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》SettlementDelivery 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.SettlementDelivery

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 39 条（4 条抽取记录） -/

/-- 第 39 条第 1 款抽取记录 0（i_67，kind=procedure）。 -/
@[legal_model] def nvArt39P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 39) "1" "期货交易实行当日无负债结算制度。").literalModel
    "期货和衍生品法第 39 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 39 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt39P1R0Mapping : LegalModel.EnumerationMapping nvArt39P1R0Model :=
  nvArt39P1R0Model.mapSingleExplicit "期货交易实行当日无负债结算制度" [.clause]

@[norm_projection] def nvArt39P1R0Projection : LegalModel.EnumerationProjection nvArt39P1R0Model :=
  nvArt39P1R0Mapping.statement .procedure "期货交易"
    (decode := nvArt39P1R0Mapping.decodeExact "实行当日无负债结算制度" "期货交易实行当日无负债结算制度")
    (proceduralTiming := some "当日")

/-- 第 39 条第 1 款抽取记录 1（i_67，kind=duty）。 -/
@[legal_model] def nvArt39P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 39) "1" "在期货交易场所规定的时间，期货结算机构应当在当日按照结算价对结算参与人进行结算").literalModel
    "期货和衍生品法第 39 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 39 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt39P1R1Mapping : LegalModel.EnumerationMapping nvArt39P1R1Model :=
  nvArt39P1R1Model.mapSingleExplicit "在期货交易场所规定的时间，期货结算机构应当在当日按照结算价对结算参与人进行结算" [.clause]

@[norm_projection] def nvArt39P1R1Projection : LegalModel.EnumerationProjection nvArt39P1R1Model :=
  nvArt39P1R1Mapping.statement .duty "期货结算机构"
    (decode := nvArt39P1R1Mapping.decodeExact "应当在当日按照结算价对结算参与人进行结算" "在期货交易场所规定的时间，期货结算机构应当在当日按照结算价对结算参与人进行结算")
    (prerequisites := ["在期货交易场所规定的时间"])
    (proceduralTiming := some "当日")

/-- 第 39 条第 1 款抽取记录 2（i_67，kind=duty）。 -/
@[legal_model] def nvArt39P1R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 39) "1" "结算参与人应当根据期货结算机构的结算结果对交易者进行结算。").literalModel
    "期货和衍生品法第 39 条第 1 款抽取记录 2 的规范原文逐字映射。"
    "仅用于核对第 39 条第 1 款抽取记录 2 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt39P1R2Mapping : LegalModel.EnumerationMapping nvArt39P1R2Model :=
  nvArt39P1R2Model.mapSingleExplicit "结算参与人应当根据期货结算机构的结算结果对交易者进行结算" [.clause]

@[norm_projection] def nvArt39P1R2Projection : LegalModel.EnumerationProjection nvArt39P1R2Model :=
  nvArt39P1R2Mapping.statement .duty "结算参与人"
    (decode := nvArt39P1R2Mapping.decodeExact "应当根据期货结算机构的结算结果对交易者进行结算" "结算参与人应当根据期货结算机构的结算结果对交易者进行结算")

/-- 第 39 条第 1 款抽取记录 3（i_67，kind=duty）。 -/
@[legal_model] def nvArt39P1R3Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 39) "1" "结算结果应当在当日及时通知结算参与人和交易者。").literalModel
    "期货和衍生品法第 39 条第 1 款抽取记录 3 的规范原文逐字映射。"
    "仅用于核对第 39 条第 1 款抽取记录 3 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt39P1R3Mapping : LegalModel.EnumerationMapping nvArt39P1R3Model :=
  nvArt39P1R3Model.mapSingleExplicit "结算结果应当在当日及时通知结算参与人和交易者" [.clause]

@[norm_projection] def nvArt39P1R3Projection : LegalModel.EnumerationProjection nvArt39P1R3Model :=
  nvArt39P1R3Mapping.statement .duty "期货结算机构"
    (decode := nvArt39P1R3Mapping.decodeExact "应当在当日及时通知结算参与人和交易者结算结果" "结算结果应当在当日及时通知结算参与人和交易者")
    (proceduralTiming := some "当日")

/-! ## 第 41 条（5 条抽取记录） -/

/-- 第 41 条第 1 款抽取记录 0（i_69，kind=duty）。 -/
@[legal_model] def nvArt41P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 41) "1" "结算参与人的保证金不符合期货结算机构业务规则规定标准的，期货结算机构应当按照业务规则的规定通知结算参与人在规定时间内追加保证金或者自行平仓").literalModel
    "期货和衍生品法第 41 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 41 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt41P1R0Mapping : LegalModel.EnumerationMapping nvArt41P1R0Model :=
  nvArt41P1R0Model.mapSingleExplicit "结算参与人的保证金不符合期货结算机构业务规则规定标准的，期货结算机构应当按照业务规则的规定通知结算参与人在规定时间内追加保证金或者自行平仓" [.clause]

@[norm_projection] def nvArt41P1R0Projection : LegalModel.EnumerationProjection nvArt41P1R0Model :=
  nvArt41P1R0Mapping.statement .duty "期货结算机构"
    (decode := nvArt41P1R0Mapping.decodeExact "应当按照业务规则的规定通知结算参与人在规定时间内追加保证金或者自行平仓" "结算参与人的保证金不符合期货结算机构业务规则规定标准的，期货结算机构应当按照业务规则的规定通知结算参与人在规定时间内追加保证金或者自行平仓")
    (prerequisites := ["结算参与人的保证金不符合期货结算机构业务规则规定标准"])
    (proceduralTiming := some "规定时间内")

/-- 第 41 条第 1 款抽取记录 1（i_69，kind=power）。 -/
@[legal_model] def nvArt41P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 41) "1" "结算参与人未在规定时间内追加保证金或者自行平仓的，通知期货交易场所强行平仓。").literalModel
    "期货和衍生品法第 41 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.margin_call_iff 区分已给予期限和规定期限届满仍未补正。"
    [.clause]

@[legal_model] def nvArt41P1R1Mapping : LegalModel.EnumerationMapping nvArt41P1R1Model :=
  nvArt41P1R1Model.mapSingleExplicit "结算参与人未在规定时间内追加保证金或者自行平仓的，通知期货交易场所强行平仓" [.clause]

@[norm_projection] def nvArt41P1R1Projection : LegalModel.EnumerationProjection nvArt41P1R1Model :=
  nvArt41P1R1Mapping.statement .authority "期货结算机构"
    (decode := nvArt41P1R1Mapping.decodeExact "通知期货交易场所强行平仓" "结算参与人未在规定时间内追加保证金或者自行平仓的，通知期货交易场所强行平仓")
    (prerequisites := ["结算参与人未在规定时间内追加保证金或者自行平仓"])

/-- 第 41 条第 2 款抽取记录 0（i_70，kind=duty）。 -/
@[legal_model] def nvArt41P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 41) "2" "交易者的保证金不符合结算参与人与交易者约定标准的，结算参与人应当按照约定通知交易者在约定时间内追加保证金或者自行平仓").literalModel
    "期货和衍生品法第 41 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 41 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt41P2R0Mapping : LegalModel.EnumerationMapping nvArt41P2R0Model :=
  nvArt41P2R0Model.mapSingleExplicit "交易者的保证金不符合结算参与人与交易者约定标准的，结算参与人应当按照约定通知交易者在约定时间内追加保证金或者自行平仓" [.clause]

@[norm_projection] def nvArt41P2R0Projection : LegalModel.EnumerationProjection nvArt41P2R0Model :=
  nvArt41P2R0Mapping.statement .duty "结算参与人"
    (decode := nvArt41P2R0Mapping.decodeExact "应当按照约定通知交易者在约定时间内追加保证金或者自行平仓" "交易者的保证金不符合结算参与人与交易者约定标准的，结算参与人应当按照约定通知交易者在约定时间内追加保证金或者自行平仓")
    (prerequisites := ["交易者的保证金不符合结算参与人与交易者约定标准"])
    (proceduralTiming := some "约定时间内")

/-- 第 41 条第 2 款抽取记录 1（i_70，kind=power）。 -/
@[legal_model] def nvArt41P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 41) "2" "交易者未在约定时间内追加保证金或者自行平仓的，按照约定强行平仓。").literalModel
    "期货和衍生品法第 41 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.margin_call_iff 在交易者路径按约定期限判断是否届期未补正。"
    [.clause]

@[legal_model] def nvArt41P2R1Mapping : LegalModel.EnumerationMapping nvArt41P2R1Model :=
  nvArt41P2R1Model.mapSingleExplicit "交易者未在约定时间内追加保证金或者自行平仓的，按照约定强行平仓" [.clause]

@[norm_projection] def nvArt41P2R1Projection : LegalModel.EnumerationProjection nvArt41P2R1Model :=
  nvArt41P2R1Mapping.statement .authority "结算参与人"
    (decode := nvArt41P2R1Mapping.decodeExact "按照约定强行平仓" "交易者未在约定时间内追加保证金或者自行平仓的，按照约定强行平仓")
    (prerequisites := ["交易者未在约定时间内追加保证金或者自行平仓"])

/-- 第 41 条第 3 款抽取记录 0（i_71，kind=permission）。 -/
@[legal_model] def nvArt41P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 41) "3" "以有价证券等作为保证金，期货结算机构、结算参与人按照前两款规定强行平仓的，可以对有价证券等进行处置。").literalModel
    "期货和衍生品法第 41 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 41 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt41P3R0Mapping : LegalModel.EnumerationMapping nvArt41P3R0Model :=
  nvArt41P3R0Model.mapSingleExplicit "以有价证券等作为保证金，期货结算机构、结算参与人按照前两款规定强行平仓的，可以对有价证券等进行处置" [.clause]

@[norm_projection] def nvArt41P3R0Projection : LegalModel.EnumerationProjection nvArt41P3R0Model :=
  nvArt41P3R0Mapping.statement .permission "期货结算机构、结算参与人"
    (decode := nvArt41P3R0Mapping.decodeExact "可以对有价证券等进行处置" "以有价证券等作为保证金，期货结算机构、结算参与人按照前两款规定强行平仓的，可以对有价证券等进行处置")
    (prerequisites := ["以有价证券等作为保证金", "按照前两款规定强行平仓"])

/-! ## 第 42 条（5 条抽取记录） -/

/-- 第 42 条第 1 款抽取记录 0（i_72，kind=power）。 -/
@[legal_model] def nvArt42P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 42) "1" "结算参与人在结算过程中违约的，期货结算机构按照业务规则动用结算参与人的保证金、结算担保金以及结算机构的风险准备金、自有资金等完成结算").literalModel
    "期货和衍生品法第 42 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；动用依业务规则，SettlementDelivery.defaultModel 中的顺序为计算情景假设。"
    [.clause]

@[legal_model] def nvArt42P1R0Mapping : LegalModel.EnumerationMapping nvArt42P1R0Model :=
  nvArt42P1R0Model.mapSingleExplicit "结算参与人在结算过程中违约的，期货结算机构按照业务规则动用结算参与人的保证金、结算担保金以及结算机构的风险准备金、自有资金等完成结算" [.clause]

@[norm_projection] def nvArt42P1R0Projection : LegalModel.EnumerationProjection nvArt42P1R0Model :=
  nvArt42P1R0Mapping.statement .authority "期货结算机构"
    (decode := nvArt42P1R0Mapping.decodeExact "按照业务规则动用结算参与人的保证金、结算担保金以及结算机构的风险准备金、自有资金等完成结算" "结算参与人在结算过程中违约的，期货结算机构按照业务规则动用结算参与人的保证金、结算担保金以及结算机构的风险准备金、自有资金等完成结算")
    (prerequisites := ["结算参与人在结算过程中违约"])

/-- 第 42 条第 1 款抽取记录 1（i_72，kind=permission）。 -/
@[legal_model] def nvArt42P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 42) "1" "期货结算机构以其风险准备金、自有资金等完成结算的，可以依法对该结算参与人进行追偿。").literalModel
    "期货和衍生品法第 42 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 42 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt42P1R1Mapping : LegalModel.EnumerationMapping nvArt42P1R1Model :=
  nvArt42P1R1Model.mapSingleExplicit "期货结算机构以其风险准备金、自有资金等完成结算的，可以依法对该结算参与人进行追偿" [.clause]

@[norm_projection] def nvArt42P1R1Projection : LegalModel.EnumerationProjection nvArt42P1R1Model :=
  nvArt42P1R1Mapping.statement .permission "期货结算机构"
    (decode := nvArt42P1R1Mapping.decodeExact "可以依法对该结算参与人进行追偿" "期货结算机构以其风险准备金、自有资金等完成结算的，可以依法对该结算参与人进行追偿")
    (prerequisites := ["期货结算机构以其风险准备金、自有资金等完成结算"])

/-- 第 42 条第 2 款抽取记录 0（i_73，kind=power）。 -/
@[legal_model] def nvArt42P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 42) "2" "交易者在结算过程中违约的，其委托的结算参与人按照合同约定动用该交易者的保证金以及结算参与人的风险准备金和自有资金完成结算").literalModel
    "期货和衍生品法第 42 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 42 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt42P2R0Mapping : LegalModel.EnumerationMapping nvArt42P2R0Model :=
  nvArt42P2R0Model.mapSingleExplicit "交易者在结算过程中违约的，其委托的结算参与人按照合同约定动用该交易者的保证金以及结算参与人的风险准备金和自有资金完成结算" [.clause]

@[norm_projection] def nvArt42P2R0Projection : LegalModel.EnumerationProjection nvArt42P2R0Model :=
  nvArt42P2R0Mapping.statement .authority "结算参与人"
    (decode := nvArt42P2R0Mapping.decodeExact "按照合同约定动用该交易者的保证金以及结算参与人的风险准备金和自有资金完成结算" "交易者在结算过程中违约的，其委托的结算参与人按照合同约定动用该交易者的保证金以及结算参与人的风险准备金和自有资金完成结算")
    (prerequisites := ["交易者在结算过程中违约"])

/-- 第 42 条第 2 款抽取记录 1（i_73，kind=permission）。 -/
@[legal_model] def nvArt42P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 42) "2" "结算参与人以其风险准备金和自有资金完成结算的，可以依法对该交易者进行追偿。").literalModel
    "期货和衍生品法第 42 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 42 条第 2 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt42P2R1Mapping : LegalModel.EnumerationMapping nvArt42P2R1Model :=
  nvArt42P2R1Model.mapSingleExplicit "结算参与人以其风险准备金和自有资金完成结算的，可以依法对该交易者进行追偿" [.clause]

@[norm_projection] def nvArt42P2R1Projection : LegalModel.EnumerationProjection nvArt42P2R1Model :=
  nvArt42P2R1Mapping.statement .permission "结算参与人"
    (decode := nvArt42P2R1Mapping.decodeExact "可以依法对该交易者进行追偿" "结算参与人以其风险准备金和自有资金完成结算的，可以依法对该交易者进行追偿")
    (prerequisites := ["结算参与人以其风险准备金和自有资金完成结算"])

/-- 第 42 条第 3 款抽取记录 0（i_74，kind=definition）。 -/
@[legal_model] def nvArt42P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 42) "3" "本法所称结算担保金，是指结算参与人以自有资金向期货结算机构缴纳的，用于担保履约的资金。").literalModel
    "期货和衍生品法第 42 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 42 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt42P3R0Mapping : LegalModel.EnumerationMapping nvArt42P3R0Model :=
  nvArt42P3R0Model.mapSingleExplicit "本法所称结算担保金，是指结算参与人以自有资金向期货结算机构缴纳的，用于担保履约的资金" [.clause]

@[norm_projection] def nvArt42P3R0Projection : LegalModel.EnumerationProjection nvArt42P3R0Model :=
  nvArt42P3R0Mapping.statement .composition "本法"
    (decode := nvArt42P3R0Mapping.decodeExact "界定结算担保金为结算参与人以自有资金向期货结算机构缴纳的用于担保履约的资金" "本法所称结算担保金，是指结算参与人以自有资金向期货结算机构缴纳的，用于担保履约的资金")

/-! ## 第 43 条（3 条抽取记录） -/

/-- 第 43 条第 1 款抽取记录 0（i_75，kind=duty）。 -/
@[legal_model] def nvArt43P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 43) "1" "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行。").literalModel
    "期货和衍生品法第 43 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.priority_iff 对应第一款依业务规则收取和提取的资产。"
    [.clause]

@[legal_model] def nvArt43P1R0Mapping : LegalModel.EnumerationMapping nvArt43P1R0Model :=
  nvArt43P1R0Model.mapSingleExplicit "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行" [.clause]

@[norm_projection] def nvArt43P1R0Projection : LegalModel.EnumerationProjection nvArt43P1R0Model :=
  nvArt43P1R0Mapping.statement .duty "期货结算机构"
    (decode := nvArt43P1R0Mapping.decodeExact "收取和提取的保证金、权利金、结算担保金、风险准备金等资产应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行" "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行")

/-- 第 43 条第 2 款抽取记录 0（i_76，kind=prohibition）。 -/
@[legal_model] def nvArt43P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 43) "2" "在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产。").literalModel
    "期货和衍生品法第 43 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.use_before_completion_barred_iff 单独核验第二款两类财产及完成前禁令。"
    [.clause]

@[legal_model] def nvArt43P2R0Mapping : LegalModel.EnumerationMapping nvArt43P2R0Model :=
  nvArt43P2R0Model.mapSingleExplicit "在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产" [.clause]

@[norm_projection] def nvArt43P2R0Projection : LegalModel.EnumerationProjection nvArt43P2R0Model :=
  nvArt43P2R0Mapping.statement .prohibition "任何人"
    (decode := nvArt43P2R0Mapping.decodeExact "不得动用用于担保履约和交割的保证金、进入交割环节的交割财产" "在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产")
    (prerequisites := ["在结算和交割完成之前"])
    (proceduralTiming := some "在结算和交割完成之前")

/-- 第 43 条第 3 款抽取记录 0（i_77，kind=effect）。 -/
@[legal_model] def nvArt43P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 43) "3" "依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。").literalModel
    "期货和衍生品法第 43 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.bankruptcy_protection_iff 对应依法进行的结算和交割。"
    [.clause]

@[legal_model] def nvArt43P3R0Mapping : LegalModel.EnumerationMapping nvArt43P3R0Model :=
  nvArt43P3R0Model.mapSingleExplicit "依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销" [.clause]

@[norm_projection] def nvArt43P3R0Projection : LegalModel.EnumerationProjection nvArt43P3R0Model :=
  nvArt43P3R0Mapping.statement .effect "依法进行的结算和交割"
    (decode := nvArt43P3R0Mapping.decodeExact "不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销" "依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销")
    (prerequisites := ["参与结算的任何一方依法进入破产程序"])

/-! ## 第 44 条（4 条抽取记录） -/

/-- 第 44 条第 1 款抽取记录 0（i_78，kind=duty）。 -/
@[legal_model] def nvArt44P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 44) "1" "期货合约到期时，交易者应当通过实物交割或者现金交割，了结到期未平仓合约。").literalModel
    "期货和衍生品法第 44 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 44 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt44P1R0Mapping : LegalModel.EnumerationMapping nvArt44P1R0Model :=
  nvArt44P1R0Model.mapSingleExplicit "期货合约到期时，交易者应当通过实物交割或者现金交割，了结到期未平仓合约" [.clause]

@[norm_projection] def nvArt44P1R0Projection : LegalModel.EnumerationProjection nvArt44P1R0Model :=
  nvArt44P1R0Mapping.statement .duty "交易者"
    (decode := nvArt44P1R0Mapping.decodeExact "应当通过实物交割或者现金交割，了结到期未平仓合约" "期货合约到期时，交易者应当通过实物交割或者现金交割，了结到期未平仓合约")
    (prerequisites := ["期货合约到期"])
    (proceduralTiming := some "期货合约到期时")

/-- 第 44 条第 2 款抽取记录 0（i_79，kind=right）。 -/
@[legal_model] def nvArt44P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 44) "2" "在标准化期权合约规定的时间，合约的买方有权以约定的价格买入或者卖出标的物，或者按照约定进行现金差价结算").literalModel
    "期货和衍生品法第 44 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 44 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt44P2R0Mapping : LegalModel.EnumerationMapping nvArt44P2R0Model :=
  nvArt44P2R0Model.mapSingleExplicit "在标准化期权合约规定的时间，合约的买方有权以约定的价格买入或者卖出标的物，或者按照约定进行现金差价结算" [.clause]

@[norm_projection] def nvArt44P2R0Projection : LegalModel.EnumerationProjection nvArt44P2R0Model :=
  nvArt44P2R0Mapping.statement .right "合约的买方"
    (decode := nvArt44P2R0Mapping.decodeExact "有权以约定的价格买入或者卖出标的物，或者按照约定进行现金差价结算" "在标准化期权合约规定的时间，合约的买方有权以约定的价格买入或者卖出标的物，或者按照约定进行现金差价结算")
    (prerequisites := ["在标准化期权合约规定的时间"])
    (proceduralTiming := some "标准化期权合约规定的时间")

/-- 第 44 条第 2 款抽取记录 1（i_79，kind=duty）。 -/
@[legal_model] def nvArt44P2R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 44) "2" "合约的卖方应当按照约定履行相应的义务。").literalModel
    "期货和衍生品法第 44 条第 2 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 44 条第 2 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt44P2R1Mapping : LegalModel.EnumerationMapping nvArt44P2R1Model :=
  nvArt44P2R1Model.mapSingleExplicit "合约的卖方应当按照约定履行相应的义务" [.clause]

@[norm_projection] def nvArt44P2R1Projection : LegalModel.EnumerationProjection nvArt44P2R1Model :=
  nvArt44P2R1Mapping.statement .duty "合约的卖方"
    (decode := nvArt44P2R1Mapping.decodeExact "应当按照约定履行相应的义务" "合约的卖方应当按照约定履行相应的义务")

/-- 第 44 条第 2 款抽取记录 2（i_79，kind=power）。 -/
@[legal_model] def nvArt44P2R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 44) "2" "标准化期权合约的行权，由期货结算机构组织进行。").literalModel
    "期货和衍生品法第 44 条第 2 款抽取记录 2 的规范原文逐字映射。"
    "仅用于核对第 44 条第 2 款抽取记录 2 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt44P2R2Mapping : LegalModel.EnumerationMapping nvArt44P2R2Model :=
  nvArt44P2R2Model.mapSingleExplicit "标准化期权合约的行权，由期货结算机构组织进行" [.clause]

@[norm_projection] def nvArt44P2R2Projection : LegalModel.EnumerationProjection nvArt44P2R2Model :=
  nvArt44P2R2Mapping.statement .authority "期货结算机构"
    (decode := nvArt44P2R2Mapping.decodeExact "组织标准化期权合约的行权" "标准化期权合约的行权，由期货结算机构组织进行")

/-! ## 第 45 条（3 条抽取记录） -/

/-- 第 45 条第 1 款抽取记录 0（i_80，kind=power）。 -/
@[legal_model] def nvArt45P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 45) "1" "期货合约采取实物交割的，由期货结算机构负责组织货款与标准仓单等合约标的物权利凭证的交付。").literalModel
    "期货和衍生品法第 45 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 45 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt45P1R0Mapping : LegalModel.EnumerationMapping nvArt45P1R0Model :=
  nvArt45P1R0Model.mapSingleExplicit "期货合约采取实物交割的，由期货结算机构负责组织货款与标准仓单等合约标的物权利凭证的交付" [.clause]

@[norm_projection] def nvArt45P1R0Projection : LegalModel.EnumerationProjection nvArt45P1R0Model :=
  nvArt45P1R0Mapping.statement .authority "期货结算机构"
    (decode := nvArt45P1R0Mapping.decodeExact "负责组织货款与标准仓单等合约标的物权利凭证的交付" "期货合约采取实物交割的，由期货结算机构负责组织货款与标准仓单等合约标的物权利凭证的交付")
    (prerequisites := ["期货合约采取实物交割"])

/-- 第 45 条第 2 款抽取记录 0（i_81，kind=power）。 -/
@[legal_model] def nvArt45P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 45) "2" "期货合约采取现金交割的，由期货结算机构以交割结算价为基础，划付持仓双方的盈亏款项。").literalModel
    "期货和衍生品法第 45 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 45 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt45P2R0Mapping : LegalModel.EnumerationMapping nvArt45P2R0Model :=
  nvArt45P2R0Model.mapSingleExplicit "期货合约采取现金交割的，由期货结算机构以交割结算价为基础，划付持仓双方的盈亏款项" [.clause]

@[norm_projection] def nvArt45P2R0Projection : LegalModel.EnumerationProjection nvArt45P2R0Model :=
  nvArt45P2R0Mapping.statement .authority "期货结算机构"
    (decode := nvArt45P2R0Mapping.decodeExact "以交割结算价为基础，划付持仓双方的盈亏款项" "期货合约采取现金交割的，由期货结算机构以交割结算价为基础，划付持仓双方的盈亏款项")
    (prerequisites := ["期货合约采取现金交割"])

/-- 第 45 条第 3 款抽取记录 0（i_82，kind=definition）。 -/
@[legal_model] def nvArt45P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 45) "3" "本法所称标准仓单，是指交割库开具并经期货交易场所登记的标准化提货凭证。").literalModel
    "期货和衍生品法第 45 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 45 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt45P3R0Mapping : LegalModel.EnumerationMapping nvArt45P3R0Model :=
  nvArt45P3R0Model.mapSingleExplicit "本法所称标准仓单，是指交割库开具并经期货交易场所登记的标准化提货凭证" [.clause]

@[norm_projection] def nvArt45P3R0Projection : LegalModel.EnumerationProjection nvArt45P3R0Model :=
  nvArt45P3R0Mapping.statement .composition "本法"
    (decode := nvArt45P3R0Mapping.decodeExact "界定标准仓单为交割库开具并经期货交易场所登记的标准化提货凭证" "本法所称标准仓单，是指交割库开具并经期货交易场所登记的标准化提货凭证")

/-! ## 第 47 条（2 条抽取记录） -/

/-- 第 47 条第 1 款抽取记录 0（i_84，kind=power）。 -/
@[legal_model] def nvArt47P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 47) "1" "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置。").literalModel
    "期货和衍生品法第 47 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.institution_disposal_iff 核验结算机构对违约参与人名下凭证的处置权。"
    [.clause]

@[legal_model] def nvArt47P1R0Mapping : LegalModel.EnumerationMapping nvArt47P1R0Model :=
  nvArt47P1R0Model.mapSingleExplicit "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置" [.clause]

@[norm_projection] def nvArt47P1R0Projection : LegalModel.EnumerationProjection nvArt47P1R0Model :=
  nvArt47P1R0Mapping.statement .authority "期货结算机构"
    (decode := nvArt47P1R0Mapping.decodeExact "有权对结算参与人的标准仓单等合约标的物权利凭证进行处置" "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置")
    (prerequisites := ["结算参与人在交割过程中违约"])

/-- 第 47 条第 2 款抽取记录 0（i_85，kind=power）。 -/
@[legal_model] def nvArt47P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 47) "2" "交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置。").literalModel
    "期货和衍生品法第 47 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅核对原文与抽取字段；SettlementDelivery.participant_disposal_iff 核验参与人对违约交易者名下凭证的处置权。"
    [.clause]

@[legal_model] def nvArt47P2R0Mapping : LegalModel.EnumerationMapping nvArt47P2R0Model :=
  nvArt47P2R0Model.mapSingleExplicit "交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置" [.clause]

@[norm_projection] def nvArt47P2R0Projection : LegalModel.EnumerationProjection nvArt47P2R0Model :=
  nvArt47P2R0Mapping.statement .authority "结算参与人"
    (decode := nvArt47P2R0Mapping.decodeExact "有权对交易者的标准仓单等合约标的物权利凭证进行处置" "交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置")
    (prerequisites := ["交易者在交割过程中违约"])


/-- 第 43 条整条原文范围映射（段号 0），与逐款投影并存。 -/
@[legal_model] def nvScopeArt43P0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 43) "0" "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行。\n在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产。\n依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。").literalModel
    "期货和衍生品法第 43 条完整原文范围逐字映射，实质模型分款引用 art43p1、art43p2、art43p3。"
    "仅用于核对第 43 条第 0 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt43P0Mapping : LegalModel.EnumerationMapping nvScopeArt43P0Model :=
  nvScopeArt43P0Model.mapSingleExplicit "期货结算机构依照其业务规则收取和提取的保证金、权利金、结算担保金、风险准备金等资产，应当优先用于结算和交割，不得被查封、冻结、扣押或者强制执行。\n在结算和交割完成之前，任何人不得动用用于担保履约和交割的保证金、进入交割环节的交割财产。\n依法进行的结算和交割，不因参与结算的任何一方依法进入破产程序而中止、无效或者撤销。" [.clause]


/-- 第 47 条整条原文范围映射（段号 0），与逐款投影并存。 -/
@[legal_model] def nvScopeArt47P0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 47) "0" "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置。\n交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置。").literalModel
    "期货和衍生品法第 47 条完整原文范围逐字映射，实质模型分款引用 art47p1、art47p2。"
    "仅用于核对第 47 条第 0 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 SettlementDelivery 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt47P0Mapping : LegalModel.EnumerationMapping nvScopeArt47P0Model :=
  nvScopeArt47P0Model.mapSingleExplicit "结算参与人在交割过程中违约的，期货结算机构有权对结算参与人的标准仓单等合约标的物权利凭证进行处置。\n交易者在交割过程中违约的，结算参与人有权对交易者的标准仓单等合约标的物权利凭证进行处置。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.SettlementDelivery
