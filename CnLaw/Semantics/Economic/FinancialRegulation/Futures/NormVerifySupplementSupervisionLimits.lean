import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》SupervisionLimits 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.SupervisionLimits

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 106 条（2 条抽取记录） -/

/-- 第 106 条第 1 款抽取记录 0（i_190，kind=power）。 -/
@[legal_model] def nvArt106P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 106) "1" "国务院期货监督管理机构依法履行职责，有权采取下列措施：").literalModel
    "期货和衍生品法第 106 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 106 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt106P1R0Mapping : LegalModel.EnumerationMapping nvArt106P1R0Model :=
  nvArt106P1R0Model.mapSingleExplicit "国务院期货监督管理机构依法履行职责，有权采取下列措施：" [.clause]

@[norm_projection] def nvArt106P1R0Projection : LegalModel.EnumerationProjection nvArt106P1R0Model :=
  nvArt106P1R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt106P1R0Mapping.decodeExact "依法履行职责，有权采取下列措施：（一）对期货经营机构、期货交易场所、期货结算机构进行现场检查，并要求其报送有关的财务会计、业务活动、内部控制等资料；（二）进入涉嫌违法行为发生场所调查取证；（三）询问当事人和与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明，或者要求其按照指定的方式报送与被调查事件有关的文件和资料；（四）查阅、复制与被调查事件有关的财产权登记、通讯记录等文件和资料；（五）查阅、复制当事人和与被调查事件有关的单位和个人的期货交易记录、财务会计资料及其他相关文件和资料；对可能被转移、隐匿或者毁损的文件资料，可以予以封存、扣押；（六）查询当事人和与被调查事件有关的单" "国务院期货监督管理机构依法履行职责，有权采取下列措施：")
    (quantityConstraint := some "冻结、查封期限为六个月；每次延长期限不得超过三个月，最长期限不得超过二年；限制交易时间不得超过三个月，案情复杂的可以延长三个月")

/-- 第 106 条第 2 款抽取记录 0（i_191，kind=power）。 -/
@[legal_model] def nvArt106P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 106) "2" "为防范期货市场风险，维护市场秩序，国务院期货监督管理机构可以采取责令改正、监管谈话、出具警示函等措施。").literalModel
    "期货和衍生品法第 106 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 106 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt106P2R0Mapping : LegalModel.EnumerationMapping nvArt106P2R0Model :=
  nvArt106P2R0Model.mapSingleExplicit "为防范期货市场风险，维护市场秩序，国务院期货监督管理机构可以采取责令改正、监管谈话、出具警示函等措施" [.clause]

@[norm_projection] def nvArt106P2R0Projection : LegalModel.EnumerationProjection nvArt106P2R0Model :=
  nvArt106P2R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt106P2R0Mapping.decodeExact "可以采取责令改正、监管谈话、出具警示函等措施" "为防范期货市场风险，维护市场秩序，国务院期货监督管理机构可以采取责令改正、监管谈话、出具警示函等措施")
    (prerequisites := ["为防范期货市场风险，维护市场秩序"])

/-! ## 第 107 条（2 条抽取记录） -/

/-- 第 107 条第 1 款抽取记录 0（i_192，kind=duty）。 -/
@[legal_model] def nvArt107P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 107) "1" "国务院期货监督管理机构依法履行职责，进行监督检查或者调查，其监督检查、调查的人员不得少于二人，并应当出示执法证件和检查、调查、查询等相关执法文书。").literalModel
    "期货和衍生品法第 107 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 107 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt107P1R0Mapping : LegalModel.EnumerationMapping nvArt107P1R0Model :=
  nvArt107P1R0Model.mapSingleExplicit "国务院期货监督管理机构依法履行职责，进行监督检查或者调查，其监督检查、调查的人员不得少于二人，并应当出示执法证件和检查、调查、查询等相关执法文书" [.clause]

@[norm_projection] def nvArt107P1R0Projection : LegalModel.EnumerationProjection nvArt107P1R0Model :=
  nvArt107P1R0Mapping.statement .duty "国务院期货监督管理机构监督检查、调查的人员"
    (decode := nvArt107P1R0Mapping.decodeExact "不得少于二人，并应当出示执法证件和检查、调查、查询等相关执法文书" "国务院期货监督管理机构依法履行职责，进行监督检查或者调查，其监督检查、调查的人员不得少于二人，并应当出示执法证件和检查、调查、查询等相关执法文书")
    (prerequisites := ["依法履行职责，进行监督检查或者调查"])

/-- 第 107 条第 1 款抽取记录 1（i_192，kind=right）。 -/
@[legal_model] def nvArt107P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 107) "1" "监督检查、调查的人员少于二人或者未出示执法证件和有关执法文书的，被检查、调查的单位或者个人有权拒绝。").literalModel
    "期货和衍生品法第 107 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 107 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt107P1R1Mapping : LegalModel.EnumerationMapping nvArt107P1R1Model :=
  nvArt107P1R1Model.mapSingleExplicit "监督检查、调查的人员少于二人或者未出示执法证件和有关执法文书的，被检查、调查的单位或者个人有权拒绝" [.clause]

@[norm_projection] def nvArt107P1R1Projection : LegalModel.EnumerationProjection nvArt107P1R1Model :=
  nvArt107P1R1Mapping.statement .right "被检查、调查的单位或者个人"
    (decode := nvArt107P1R1Mapping.decodeExact "有权拒绝" "监督检查、调查的人员少于二人或者未出示执法证件和有关执法文书的，被检查、调查的单位或者个人有权拒绝")
    (prerequisites := ["监督检查、调查的人员少于二人或者未出示执法证件和有关执法文书"])

/-! ## 第 117 条（4 条抽取记录） -/

/-- 第 117 条第 1 款抽取记录 0（i_207，kind=duty）。 -/
@[legal_model] def nvArt117P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 117) "1" "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等应当按照规定妥善保存与业务经营相关的资料和信息，").literalModel
    "期货和衍生品法第 117 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 117 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt117P1R0Mapping : LegalModel.EnumerationMapping nvArt117P1R0Model :=
  nvArt117P1R0Model.mapSingleExplicit "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等应当按照规定妥善保存与业务经营相关的资料和信息，" [.clause]

@[norm_projection] def nvArt117P1R0Projection : LegalModel.EnumerationProjection nvArt117P1R0Model :=
  nvArt117P1R0Mapping.statement .duty "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等"
    (decode := nvArt117P1R0Mapping.decodeExact "按照规定妥善保存与业务经营相关的资料和信息" "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等应当按照规定妥善保存与业务经营相关的资料和信息，")

/-- 第 117 条第 1 款抽取记录 1（i_207，kind=prohibition）。 -/
@[legal_model] def nvArt117P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 117) "1" "任何人不得泄露、隐匿、伪造、篡改或者毁损。").literalModel
    "期货和衍生品法第 117 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 117 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt117P1R1Mapping : LegalModel.EnumerationMapping nvArt117P1R1Model :=
  nvArt117P1R1Model.mapSingleExplicit "任何人不得泄露、隐匿、伪造、篡改或者毁损" [.clause]

@[norm_projection] def nvArt117P1R1Projection : LegalModel.EnumerationProjection nvArt117P1R1Model :=
  nvArt117P1R1Mapping.statement .prohibition "任何人"
    (decode := nvArt117P1R1Mapping.decodeExact "泄露、隐匿、伪造、篡改或者毁损与业务经营相关的资料和信息" "任何人不得泄露、隐匿、伪造、篡改或者毁损")

/-- 第 117 条第 1 款抽取记录 2（i_207，kind=duty）。 -/
@[legal_model] def nvArt117P1R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 117) "1" "期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人的信息和资料的保存期限不得少于二十年；").literalModel
    "期货和衍生品法第 117 条第 1 款抽取记录 2 的规范原文逐字映射。"
    "仅用于核对第 117 条第 1 款抽取记录 2 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt117P1R2Mapping : LegalModel.EnumerationMapping nvArt117P1R2Model :=
  nvArt117P1R2Model.mapSingleExplicit "期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人的信息和资料的保存期限不得少于二十年" [.clause]

@[norm_projection] def nvArt117P1R2Projection : LegalModel.EnumerationProjection nvArt117P1R2Model :=
  nvArt117P1R2Mapping.statement .duty "期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人"
    (decode := nvArt117P1R2Mapping.decodeExact "信息和资料的保存期限不得少于二十年" "期货经营机构、期货交易场所、期货结算机构和非期货经营机构结算参与人的信息和资料的保存期限不得少于二十年")
    (quantityConstraint := some "二十年")

/-- 第 117 条第 1 款抽取记录 3（i_207，kind=duty）。 -/
@[legal_model] def nvArt117P1R3Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 117) "1" "期货服务机构的信息和资料的保存期限不得少于十年。").literalModel
    "期货和衍生品法第 117 条第 1 款抽取记录 3 的规范原文逐字映射。"
    "仅用于核对第 117 条第 1 款抽取记录 3 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt117P1R3Mapping : LegalModel.EnumerationMapping nvArt117P1R3Model :=
  nvArt117P1R3Model.mapSingleExplicit "期货服务机构的信息和资料的保存期限不得少于十年" [.clause]

@[norm_projection] def nvArt117P1R3Projection : LegalModel.EnumerationProjection nvArt117P1R3Model :=
  nvArt117P1R3Mapping.statement .duty "期货服务机构"
    (decode := nvArt117P1R3Mapping.decodeExact "信息和资料的保存期限不得少于十年" "期货服务机构的信息和资料的保存期限不得少于十年")
    (quantityConstraint := some "十年")

/-! ## 第 150 条（2 条抽取记录） -/

/-- 第 150 条第 1 款抽取记录 0（i_259，kind=power）。 -/
@[legal_model] def nvArt150P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 150) "1" "违反法律、行政法规或者国务院期货监督管理机构的有关规定，情节严重的，国务院期货监督管理机构可以对有关责任人员采取期货市场禁入的措施。").literalModel
    "期货和衍生品法第 150 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 150 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt150P1R0Mapping : LegalModel.EnumerationMapping nvArt150P1R0Model :=
  nvArt150P1R0Model.mapSingleExplicit "违反法律、行政法规或者国务院期货监督管理机构的有关规定，情节严重的，国务院期货监督管理机构可以对有关责任人员采取期货市场禁入的措施" [.clause]

@[norm_projection] def nvArt150P1R0Projection : LegalModel.EnumerationProjection nvArt150P1R0Model :=
  nvArt150P1R0Mapping.statement .authority "国务院期货监督管理机构"
    (decode := nvArt150P1R0Mapping.decodeExact "可以对有关责任人员采取期货市场禁入的措施" "违反法律、行政法规或者国务院期货监督管理机构的有关规定，情节严重的，国务院期货监督管理机构可以对有关责任人员采取期货市场禁入的措施")
    (prerequisites := ["违反法律、行政法规或者国务院期货监督管理机构的有关规定，情节严重"])

/-- 第 150 条第 2 款抽取记录 0（i_260，kind=definition）。 -/
@[legal_model] def nvArt150P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 150) "2" "前款所称期货市场禁入，是指在一定期限内直至终身不得进行期货交易、从事期货业务，不得担任期货经营机构、期货交易场所、期货结算机构的董事、监事、高级管理人员或者负责人的制度。").literalModel
    "期货和衍生品法第 150 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 150 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt150P2R0Mapping : LegalModel.EnumerationMapping nvArt150P2R0Model :=
  nvArt150P2R0Model.mapSingleExplicit "前款所称期货市场禁入，是指在一定期限内直至终身不得进行期货交易、从事期货业务，不得担任期货经营机构、期货交易场所、期货结算机构的董事、监事、高级管理人员或者负责人的制度" [.clause]

@[norm_projection] def nvArt150P2R0Projection : LegalModel.EnumerationProjection nvArt150P2R0Model :=
  nvArt150P2R0Mapping.statement .composition "期货市场禁入"
    (decode := nvArt150P2R0Mapping.decodeExact "是指在一定期限内直至终身不得进行期货交易、从事期货业务，不得担任期货经营机构、期货交易场所、期货结算机构的董事、监事、高级管理人员或者负责人的制度" "前款所称期货市场禁入，是指在一定期限内直至终身不得进行期货交易、从事期货业务，不得担任期货经营机构、期货交易场所、期货结算机构的董事、监事、高级管理人员或者负责人的制度")
    (proceduralTiming := some "一定期限内直至终身")


/-- 第 106 条第 1.6 款完整原文范围映射（art106p1i6）。 -/
@[legal_model] def nvScopeArt106P1_6Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 106) "1.6" "（六）查询当事人和与被调查事件有关的单位和个人的保证金账户和银行账户以及其他具有支付、托管、结算等功能的账户信息，可以对有关文件和资料进行复制；对有证据证明已经或者可能转移或者隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以冻结、查封，期限为六个月；因特殊原因需要延长的，每次延长期限不得超过三个月，最长期限不得超过二年；").literalModel
    "期货和衍生品法第 106 条第 1.6 款（来源 art106p1i6）完整原文范围逐字映射。"
    "仅用于核对第 106 条第 1.6 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt106P1_6Mapping : LegalModel.EnumerationMapping nvScopeArt106P1_6Model :=
  nvScopeArt106P1_6Model.mapSingleExplicit "（六）查询当事人和与被调查事件有关的单位和个人的保证金账户和银行账户以及其他具有支付、托管、结算等功能的账户信息，可以对有关文件和资料进行复制；对有证据证明已经或者可能转移或者隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以冻结、查封，期限为六个月；因特殊原因需要延长的，每次延长期限不得超过三个月，最长期限不得超过二年；" [.clause]


/-- 第 106 条第 1.7 款完整原文范围映射（art106p1i7）。 -/
@[legal_model] def nvScopeArt106P1_7Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 106) "1.7" "（七）在调查操纵期货市场、内幕交易等重大违法行为时，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以限制被调查事件当事人的交易，但限制的时间不得超过三个月；案情复杂的，可以延长三个月；").literalModel
    "期货和衍生品法第 106 条第 1.7 款（来源 art106p1i7）完整原文范围逐字映射。"
    "仅用于核对第 106 条第 1.7 款引文的逐字字符覆盖；未抽取为独立 Norm 记录的原则句或列举项不因此获得实体规则，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt106P1_7Mapping : LegalModel.EnumerationMapping nvScopeArt106P1_7Model :=
  nvScopeArt106P1_7Model.mapSingleExplicit "（七）在调查操纵期货市场、内幕交易等重大违法行为时，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以限制被调查事件当事人的交易，但限制的时间不得超过三个月；案情复杂的，可以延长三个月；" [.clause]


/-- 第 106 条第 1 款完整原文范围映射（unit1）。 -/
@[legal_model] def nvScopeArt106P1UnitModel : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 106) "1" "国务院期货监督管理机构依法履行职责，有权采取下列措施：\n（一）对期货经营机构、期货交易场所、期货结算机构进行现场检查，并要求其报送有关的财务会计、业务活动、内部控制等资料；\n（二）进入涉嫌违法行为发生场所调查取证；\n（三）询问当事人和与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明，或者要求其按照指定的方式报送与被调查事件有关的文件和资料；\n（四）查阅、复制与被调查事件有关的财产权登记、通讯记录等文件和资料；\n（五）查阅、复制当事人和与被调查事件有关的单位和个人的期货交易记录、财务会计资料及其他相关文件和资料；对可能被转移、隐匿或者毁损的文件资料，可以予以封存、扣押；\n（六）查询当事人和与被调查事件有关的单位和个人的保证金账户和银行账户以及其他具有支付、托管、结算等功能的账户信息，可以对有关文件和资料进行复制；对有证据证明已经或者可能转移或者隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以冻结、查封，期限为六个月；因特殊原因需要延长的，每次延长期限不得超过三个月，最长期限不得超过二年；\n（七）在调查操纵期货市场、内幕交易等重大违法行为时，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以限制被调查事件当事人的交易，但限制的时间不得超过三个月；案情复杂的，可以延长三个月；\n（八）决定并通知出境入境管理机关依法阻止涉嫌违法人员、涉嫌违法单位的主管人员和其他直接责任人员出境。").literalModel
    "期货和衍生品法第 106 条第 1 款（含各项）官方原文范围逐字映射。"
    "仅用于核对第 106 条第 1 款原文的逐字字符覆盖；其中未抽取为独立 Norm 记录的原则句与列举项不因此获得实体规则，实体规则由 SupervisionLimits 实质模块刻画。"
    [.clause]

@[legal_model] def nvScopeArt106P1UnitMapping : LegalModel.EnumerationMapping nvScopeArt106P1UnitModel :=
  nvScopeArt106P1UnitModel.mapSingleExplicit "国务院期货监督管理机构依法履行职责，有权采取下列措施：\n（一）对期货经营机构、期货交易场所、期货结算机构进行现场检查，并要求其报送有关的财务会计、业务活动、内部控制等资料；\n（二）进入涉嫌违法行为发生场所调查取证；\n（三）询问当事人和与被调查事件有关的单位和个人，要求其对与被调查事件有关的事项作出说明，或者要求其按照指定的方式报送与被调查事件有关的文件和资料；\n（四）查阅、复制与被调查事件有关的财产权登记、通讯记录等文件和资料；\n（五）查阅、复制当事人和与被调查事件有关的单位和个人的期货交易记录、财务会计资料及其他相关文件和资料；对可能被转移、隐匿或者毁损的文件资料，可以予以封存、扣押；\n（六）查询当事人和与被调查事件有关的单位和个人的保证金账户和银行账户以及其他具有支付、托管、结算等功能的账户信息，可以对有关文件和资料进行复制；对有证据证明已经或者可能转移或者隐匿违法资金等涉案财产或者隐匿、伪造、毁损重要证据的，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以冻结、查封，期限为六个月；因特殊原因需要延长的，每次延长期限不得超过三个月，最长期限不得超过二年；\n（七）在调查操纵期货市场、内幕交易等重大违法行为时，经国务院期货监督管理机构主要负责人或者其授权的其他负责人批准，可以限制被调查事件当事人的交易，但限制的时间不得超过三个月；案情复杂的，可以延长三个月；\n（八）决定并通知出境入境管理机关依法阻止涉嫌违法人员、涉嫌违法单位的主管人员和其他直接责任人员出境。" [.clause]

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.SupervisionLimits
