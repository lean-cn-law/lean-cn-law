import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国期货和衍生品法》LiabilityBands 逐条原文—规则机器核验（NormVerify）文本映射补充

本模块为 `cn_03_023`（版别 `2022-04-20`）中对应实质语义模块所锚定条文的抽取记录提供逐字原文
`EnumerationMapping` 与类型化 `EnumerationProjection`，配合 `build_norm_verify.py --require-complete-base`
全文覆盖门禁核对实际抽取的 Norm 记录；实体法律规则与定理由对应实质语义模块承载，本模块不另立规则结论。
-/

namespace CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.LiabilityBands

open CnLaw CnLaw.LawSource CnLaw.LegalModel

/-- 本模块逐条原文映射的统一承载项（非动作类型）。 -/
@[legal_model, legal_non_action] inductive NormClause where
  | clause
  deriving DecidableEq, Repr

/-! ## 第 125 条（2 条抽取记录） -/

/-- 第 125 条第 1 款抽取记录 0（i_222，kind=penalty）。 -/
@[legal_model] def nvArt125P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 125) "1" "违反本法第十二条的规定，操纵期货市场或者衍生品市场的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。单位操纵市场的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以五十万元以上五百万元以下的罚款。").literalModel
    "期货和衍生品法第 125 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 125 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt125P1R0Mapping : LegalModel.EnumerationMapping nvArt125P1R0Model :=
  nvArt125P1R0Model.mapSingleExplicit "违反本法第十二条的规定，操纵期货市场或者衍生品市场的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。单位操纵市场的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以五十万元以上五百万元以下的罚款" [.clause]

@[norm_projection] def nvArt125P1R0Projection : LegalModel.EnumerationProjection nvArt125P1R0Model :=
  nvArt125P1R0Mapping.statement .penalty "违反本法第十二条规定操纵期货市场或者衍生品市场的单位或个人"
    (decode := nvArt125P1R0Mapping.decodeExact "责令改正，没收违法所得，并处以罚款；单位操纵市场的，还对直接负责的主管人员和其他直接责任人员给予警告并处以罚款" "违反本法第十二条的规定，操纵期货市场或者衍生品市场的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。单位操纵市场的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以五十万元以上五百万元以下的罚款")
    (prerequisites := ["违反本法第十二条的规定，操纵期货市场或者衍生品市场"])
    (quantityConstraint := some "违法所得一倍以上十倍以下；没有违法所得或者违法所得不足一百万元的，一百万元以上一千万元以下；对直接负责的主管人员和其他直接责任人员五十万元以上五百万元以下")

/-- 第 125 条第 2 款抽取记录 0（i_223，kind=penalty）。 -/
@[legal_model] def nvArt125P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 125) "2" "操纵市场行为给交易者造成损失的，应当依法承担赔偿责任。").literalModel
    "期货和衍生品法第 125 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 125 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt125P2R0Mapping : LegalModel.EnumerationMapping nvArt125P2R0Model :=
  nvArt125P2R0Model.mapSingleExplicit "操纵市场行为给交易者造成损失的，应当依法承担赔偿责任" [.clause]

@[norm_projection] def nvArt125P2R0Projection : LegalModel.EnumerationProjection nvArt125P2R0Model :=
  nvArt125P2R0Mapping.statement .penalty "操纵市场行为人"
    (decode := nvArt125P2R0Mapping.decodeExact "给交易者造成损失的，应当依法承担赔偿责任" "操纵市场行为给交易者造成损失的，应当依法承担赔偿责任")
    (prerequisites := ["操纵市场行为给交易者造成损失"])

/-! ## 第 126 条（3 条抽取记录） -/

/-- 第 126 条第 1 款抽取记录 0（i_224，kind=penalty）。 -/
@[legal_model] def nvArt126P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 126) "1" "违反本法第十三条的规定从事内幕交易的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款。单位从事内幕交易的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。").literalModel
    "期货和衍生品法第 126 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 126 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt126P1R0Mapping : LegalModel.EnumerationMapping nvArt126P1R0Model :=
  nvArt126P1R0Model.mapSingleExplicit "违反本法第十三条的规定从事内幕交易的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款。单位从事内幕交易的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款" [.clause]

@[norm_projection] def nvArt126P1R0Projection : LegalModel.EnumerationProjection nvArt126P1R0Model :=
  nvArt126P1R0Mapping.statement .penalty "违反本法第十三条规定从事内幕交易的单位或个人"
    (decode := nvArt126P1R0Mapping.decodeExact "责令改正，没收违法所得，并处以罚款；单位从事内幕交易的，还对直接负责的主管人员和其他直接责任人员给予警告并处以罚款" "违反本法第十三条的规定从事内幕交易的，责令改正，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款。单位从事内幕交易的，还应当对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款")
    (prerequisites := ["违反本法第十三条的规定从事内幕交易"])
    (quantityConstraint := some "违法所得一倍以上十倍以下；没有违法所得或者违法所得不足五十万元的，五十万元以上五百万元以下；对直接负责的主管人员和其他直接责任人员二十万元以上二百万元以下")

/-- 第 126 条第 2 款抽取记录 0（i_225，kind=penalty）。 -/
@[legal_model] def nvArt126P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 126) "2" "国务院期货监督管理机构、国务院授权的部门、期货交易场所、期货结算机构的工作人员从事内幕交易的，从重处罚。").literalModel
    "期货和衍生品法第 126 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 126 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt126P2R0Mapping : LegalModel.EnumerationMapping nvArt126P2R0Model :=
  nvArt126P2R0Model.mapSingleExplicit "国务院期货监督管理机构、国务院授权的部门、期货交易场所、期货结算机构的工作人员从事内幕交易的，从重处罚" [.clause]

@[norm_projection] def nvArt126P2R0Projection : LegalModel.EnumerationProjection nvArt126P2R0Model :=
  nvArt126P2R0Mapping.statement .penalty "国务院期货监督管理机构、国务院授权的部门、期货交易场所、期货结算机构的工作人员"
    (decode := nvArt126P2R0Mapping.decodeExact "从事内幕交易的，从重处罚" "国务院期货监督管理机构、国务院授权的部门、期货交易场所、期货结算机构的工作人员从事内幕交易的，从重处罚")
    (prerequisites := ["从事内幕交易"])

/-- 第 126 条第 3 款抽取记录 0（i_226，kind=penalty）。 -/
@[legal_model] def nvArt126P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 126) "3" "内幕交易行为给交易者造成损失的，应当依法承担赔偿责任。").literalModel
    "期货和衍生品法第 126 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 126 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt126P3R0Mapping : LegalModel.EnumerationMapping nvArt126P3R0Model :=
  nvArt126P3R0Model.mapSingleExplicit "内幕交易行为给交易者造成损失的，应当依法承担赔偿责任" [.clause]

@[norm_projection] def nvArt126P3R0Projection : LegalModel.EnumerationProjection nvArt126P3R0Model :=
  nvArt126P3R0Mapping.statement .penalty "内幕交易行为人"
    (decode := nvArt126P3R0Mapping.decodeExact "给交易者造成损失的，应当依法承担赔偿责任" "内幕交易行为给交易者造成损失的，应当依法承担赔偿责任")
    (prerequisites := ["内幕交易行为给交易者造成损失"])

/-! ## 第 127 条（4 条抽取记录） -/

/-- 第 127 条第 1 款抽取记录 0（i_227，kind=penalty）。 -/
@[legal_model] def nvArt127P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 127) "1" "违反本法第十六条第一款、第三款的规定，编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处以二十万元以上二百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。").literalModel
    "期货和衍生品法第 127 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 127 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt127P1R0Mapping : LegalModel.EnumerationMapping nvArt127P1R0Model :=
  nvArt127P1R0Model.mapSingleExplicit "违反本法第十六条第一款、第三款的规定，编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处以二十万元以上二百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款" [.clause]

@[norm_projection] def nvArt127P1R0Projection : LegalModel.EnumerationProjection nvArt127P1R0Model :=
  nvArt127P1R0Mapping.statement .penalty "违反本法第十六条第一款、第三款规定，编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的单位或个人"
    (decode := nvArt127P1R0Mapping.decodeExact "没收违法所得，并处以罚款；对直接负责的主管人员和其他直接责任人员给予警告并处以罚款" "违反本法第十六条第一款、第三款的规定，编造、传播虚假信息或者误导性信息，扰乱期货市场、衍生品市场的，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足二十万元的，处以二十万元以上二百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款")
    (prerequisites := ["违反本法第十六条第一款、第三款的规定", "编造、传播虚假信息或者误导性信息", "扰乱期货市场、衍生品市场"])
    (quantityConstraint := some "违法所得一倍以上十倍以下；没有违法所得或者违法所得不足二十万元的，二十万元以上二百万元以下；对直接负责的主管人员和其他直接责任人员十万元以上一百万元以下")

/-- 第 127 条第 2 款抽取记录 0（i_228，kind=penalty）。 -/
@[legal_model] def nvArt127P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 127) "2" "违反本法第十六条第二款的规定，在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的，责令改正，处以二十万元以上二百万元以下的罚款；属于国家工作人员的，还应当依法给予处分。").literalModel
    "期货和衍生品法第 127 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 127 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt127P2R0Mapping : LegalModel.EnumerationMapping nvArt127P2R0Model :=
  nvArt127P2R0Model.mapSingleExplicit "违反本法第十六条第二款的规定，在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的，责令改正，处以二十万元以上二百万元以下的罚款；属于国家工作人员的，还应当依法给予处分" [.clause]

@[norm_projection] def nvArt127P2R0Projection : LegalModel.EnumerationProjection nvArt127P2R0Model :=
  nvArt127P2R0Mapping.statement .penalty "违反本法第十六条第二款规定，在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的单位或个人"
    (decode := nvArt127P2R0Mapping.decodeExact "责令改正，处以罚款；属于国家工作人员的，还应当依法给予处分" "违反本法第十六条第二款的规定，在期货交易、衍生品交易活动中作出虚假陈述或者信息误导的，责令改正，处以二十万元以上二百万元以下的罚款；属于国家工作人员的，还应当依法给予处分")
    (prerequisites := ["违反本法第十六条第二款的规定", "在期货交易、衍生品交易活动中作出虚假陈述或者信息误导"])
    (quantityConstraint := some "二十万元以上二百万元以下")

/-- 第 127 条第 3 款抽取记录 0（i_229，kind=penalty）。 -/
@[legal_model] def nvArt127P3R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 127) "3" "传播媒介及其从事期货市场、衍生品市场信息报道的工作人员违反本法第十六条第三款的规定，从事与其工作职责发生利益冲突的期货交易、衍生品交易的，没收违法所得，并处以违法所得一倍以下的罚款，没有违法所得或者违法所得不足十万元的，处以十万元以下的罚款。").literalModel
    "期货和衍生品法第 127 条第 3 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 127 条第 3 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt127P3R0Mapping : LegalModel.EnumerationMapping nvArt127P3R0Model :=
  nvArt127P3R0Model.mapSingleExplicit "传播媒介及其从事期货市场、衍生品市场信息报道的工作人员违反本法第十六条第三款的规定，从事与其工作职责发生利益冲突的期货交易、衍生品交易的，没收违法所得，并处以违法所得一倍以下的罚款，没有违法所得或者违法所得不足十万元的，处以十万元以下的罚款" [.clause]

@[norm_projection] def nvArt127P3R0Projection : LegalModel.EnumerationProjection nvArt127P3R0Model :=
  nvArt127P3R0Mapping.statement .penalty "传播媒介及其从事期货市场、衍生品市场信息报道的工作人员"
    (decode := nvArt127P3R0Mapping.decodeExact "违反本法第十六条第三款的规定，从事与其工作职责发生利益冲突的期货交易、衍生品交易的，没收违法所得，并处以罚款" "传播媒介及其从事期货市场、衍生品市场信息报道的工作人员违反本法第十六条第三款的规定，从事与其工作职责发生利益冲突的期货交易、衍生品交易的，没收违法所得，并处以违法所得一倍以下的罚款，没有违法所得或者违法所得不足十万元的，处以十万元以下的罚款")
    (prerequisites := ["违反本法第十六条第三款的规定", "从事与其工作职责发生利益冲突的期货交易、衍生品交易"])
    (quantityConstraint := some "违法所得一倍以下；没有违法所得或者违法所得不足十万元的，十万元以下")

/-- 第 127 条第 4 款抽取记录 0（i_230，kind=penalty）。 -/
@[legal_model] def nvArt127P4R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 127) "4" "编造、传播有关期货交易、衍生品交易的虚假信息，或者在期货交易、衍生品交易中作出信息误导，给交易者造成损失的，应当依法承担赔偿责任。").literalModel
    "期货和衍生品法第 127 条第 4 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 127 条第 4 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt127P4R0Mapping : LegalModel.EnumerationMapping nvArt127P4R0Model :=
  nvArt127P4R0Model.mapSingleExplicit "编造、传播有关期货交易、衍生品交易的虚假信息，或者在期货交易、衍生品交易中作出信息误导，给交易者造成损失的，应当依法承担赔偿责任" [.clause]

@[norm_projection] def nvArt127P4R0Projection : LegalModel.EnumerationProjection nvArt127P4R0Model :=
  nvArt127P4R0Mapping.statement .penalty "编造、传播虚假信息或者作出信息误导的行为人"
    (decode := nvArt127P4R0Mapping.decodeExact "给交易者造成损失的，应当依法承担赔偿责任" "编造、传播有关期货交易、衍生品交易的虚假信息，或者在期货交易、衍生品交易中作出信息误导，给交易者造成损失的，应当依法承担赔偿责任")
    (prerequisites := ["编造、传播有关期货交易、衍生品交易的虚假信息，或者在期货交易、衍生品交易中作出信息误导", "给交易者造成损失"])

/-! ## 第 128 条（1 条抽取记录） -/

/-- 第 128 条第 1 款抽取记录 0（i_231，kind=penalty）。 -/
@[legal_model] def nvArt128P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 128) "1" "违反本法第十八条第二款的规定，出借自己的期货账户或者借用他人的期货账户从事期货交易的，责令改正，给予警告，可以处五十万元以下的罚款。").literalModel
    "期货和衍生品法第 128 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 128 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt128P1R0Mapping : LegalModel.EnumerationMapping nvArt128P1R0Model :=
  nvArt128P1R0Model.mapSingleExplicit "违反本法第十八条第二款的规定，出借自己的期货账户或者借用他人的期货账户从事期货交易的，责令改正，给予警告，可以处五十万元以下的罚款" [.clause]

@[norm_projection] def nvArt128P1R0Projection : LegalModel.EnumerationProjection nvArt128P1R0Model :=
  nvArt128P1R0Mapping.statement .penalty "违反本法第十八条第二款规定，出借自己的期货账户或者借用他人的期货账户从事期货交易的个人或单位"
    (decode := nvArt128P1R0Mapping.decodeExact "责令改正，给予警告，可以处以罚款" "违反本法第十八条第二款的规定，出借自己的期货账户或者借用他人的期货账户从事期货交易的，责令改正，给予警告，可以处五十万元以下的罚款")
    (prerequisites := ["违反本法第十八条第二款的规定", "出借自己的期货账户或者借用他人的期货账户从事期货交易"])
    (quantityConstraint := some "五十万元以下")

/-! ## 第 129 条（1 条抽取记录） -/

/-- 第 129 条第 1 款抽取记录 0（i_232，kind=penalty）。 -/
@[legal_model] def nvArt129P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 129) "1" "违反本法第二十一条的规定，采取程序化交易影响期货交易场所系统安全或者正常交易秩序的，责令改正，并处以五十万元以上五百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。").literalModel
    "期货和衍生品法第 129 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 129 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt129P1R0Mapping : LegalModel.EnumerationMapping nvArt129P1R0Model :=
  nvArt129P1R0Model.mapSingleExplicit "违反本法第二十一条的规定，采取程序化交易影响期货交易场所系统安全或者正常交易秩序的，责令改正，并处以五十万元以上五百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款" [.clause]

@[norm_projection] def nvArt129P1R0Projection : LegalModel.EnumerationProjection nvArt129P1R0Model :=
  nvArt129P1R0Mapping.statement .penalty "违反本法第二十一条规定，采取程序化交易影响期货交易场所系统安全或者正常交易秩序的单位或个人"
    (decode := nvArt129P1R0Mapping.decodeExact "责令改正，并处以罚款；对直接负责的主管人员和其他直接责任人员给予警告并处以罚款" "违反本法第二十一条的规定，采取程序化交易影响期货交易场所系统安全或者正常交易秩序的，责令改正，并处以五十万元以上五百万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款")
    (prerequisites := ["违反本法第二十一条的规定", "采取程序化交易影响期货交易场所系统安全或者正常交易秩序"])
    (quantityConstraint := some "五十万元以上五百万元以下；对直接负责的主管人员和其他直接责任人员十万元以上一百万元以下")

/-! ## 第 132 条（1 条抽取记录） -/

/-- 第 132 条第 1 款抽取记录 0（i_235，kind=penalty）。 -/
@[legal_model] def nvArt132P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 132) "1" "非法设立期货公司，或者未经核准从事相关期货业务的，予以取缔，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。").literalModel
    "期货和衍生品法第 132 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 132 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt132P1R0Mapping : LegalModel.EnumerationMapping nvArt132P1R0Model :=
  nvArt132P1R0Model.mapSingleExplicit "非法设立期货公司，或者未经核准从事相关期货业务的，予以取缔，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款" [.clause]

@[norm_projection] def nvArt132P1R0Projection : LegalModel.EnumerationProjection nvArt132P1R0Model :=
  nvArt132P1R0Mapping.statement .penalty "非法设立期货公司，或者未经核准从事相关期货业务的单位或个人"
    (decode := nvArt132P1R0Mapping.decodeExact "予以取缔，没收违法所得，并处以罚款；对直接负责的主管人员和其他直接责任人员给予警告并处以罚款" "非法设立期货公司，或者未经核准从事相关期货业务的，予以取缔，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足一百万元的，处以一百万元以上一千万元以下的罚款。对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款")
    (prerequisites := ["非法设立期货公司，或者未经核准从事相关期货业务"])
    (quantityConstraint := some "违法所得一倍以上十倍以下；没有违法所得或者违法所得不足一百万元的，一百万元以上一千万元以下；对直接负责的主管人员和其他直接责任人员二十万元以上二百万元以下")

/-! ## 第 135 条（3 条抽取记录） -/

/-- 第 135 条第 1 款抽取记录 0（i_240，kind=penalty）。 -/
@[legal_model] def nvArt135P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 135) "1" "期货经营机构违反本法第五十条交易者适当性管理规定，或者违反本法第六十六条规定从事经纪业务接受交易者全权委托，或者有第七十八条损害交易者利益行为的，责令改正，给予警告，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款；情节严重的，吊销相关业务许可。").literalModel
    "期货和衍生品法第 135 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 135 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt135P1R0Mapping : LegalModel.EnumerationMapping nvArt135P1R0Model :=
  nvArt135P1R0Model.mapSingleExplicit "期货经营机构违反本法第五十条交易者适当性管理规定，或者违反本法第六十六条规定从事经纪业务接受交易者全权委托，或者有第七十八条损害交易者利益行为的，责令改正，给予警告，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款；情节严重的，吊销相关业务许可" [.clause]

@[norm_projection] def nvArt135P1R0Projection : LegalModel.EnumerationProjection nvArt135P1R0Model :=
  nvArt135P1R0Mapping.statement .penalty "期货经营机构"
    (decode := nvArt135P1R0Mapping.decodeExact "责令改正，给予警告，没收违法所得，并处罚款；情节严重的，吊销相关业务许可" "期货经营机构违反本法第五十条交易者适当性管理规定，或者违反本法第六十六条规定从事经纪业务接受交易者全权委托，或者有第七十八条损害交易者利益行为的，责令改正，给予警告，没收违法所得，并处以违法所得一倍以上十倍以下的罚款；没有违法所得或者违法所得不足五十万元的，处以五十万元以上五百万元以下的罚款；情节严重的，吊销相关业务许可")
    (prerequisites := ["违反本法第五十条交易者适当性管理规定，或者违反本法第六十六条规定从事经纪业务接受交易者全权委托，或者有第七十八条损害交易者利益行为"])
    (quantityConstraint := some "违法所得一倍以上十倍以下；没有违法所得或者违法所得不足五十万元的，五十万元以上五百万元以下")

/-- 第 135 条第 1 款抽取记录 1（i_240，kind=penalty）。 -/
@[legal_model] def nvArt135P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 135) "1" "对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款。").literalModel
    "期货和衍生品法第 135 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 135 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt135P1R1Mapping : LegalModel.EnumerationMapping nvArt135P1R1Model :=
  nvArt135P1R1Model.mapSingleExplicit "对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款" [.clause]

@[norm_projection] def nvArt135P1R1Projection : LegalModel.EnumerationProjection nvArt135P1R1Model :=
  nvArt135P1R1Mapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := nvArt135P1R1Mapping.decodeExact "给予警告，并处罚款" "对直接负责的主管人员和其他直接责任人员给予警告，并处以二十万元以上二百万元以下的罚款")
    (prerequisites := ["期货经营机构违反本法第五十条、第六十六条或者有第七十八条行为"])
    (quantityConstraint := some "二十万元以上二百万元以下")

/-- 第 135 条第 2 款抽取记录 0（i_241，kind=duty）。 -/
@[legal_model] def nvArt135P2R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 135) "2" "期货经营机构有本法第七十八条规定的行为，给交易者造成损失的，应当依法承担赔偿责任。").literalModel
    "期货和衍生品法第 135 条第 2 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 135 条第 2 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt135P2R0Mapping : LegalModel.EnumerationMapping nvArt135P2R0Model :=
  nvArt135P2R0Model.mapSingleExplicit "期货经营机构有本法第七十八条规定的行为，给交易者造成损失的，应当依法承担赔偿责任" [.clause]

@[norm_projection] def nvArt135P2R0Projection : LegalModel.EnumerationProjection nvArt135P2R0Model :=
  nvArt135P2R0Mapping.statement .duty "期货经营机构"
    (decode := nvArt135P2R0Mapping.decodeExact "依法承担赔偿责任" "期货经营机构有本法第七十八条规定的行为，给交易者造成损失的，应当依法承担赔偿责任")
    (prerequisites := ["有本法第七十八条规定的行为，给交易者造成损失"])

/-! ## 第 144 条（3 条抽取记录） -/

/-- 第 144 条第 1 款抽取记录 0（i_253，kind=penalty）。 -/
@[legal_model] def nvArt144P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 144) "1" "违反本法第一百一十七条的规定，期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等未按照规定妥善保存与业务经营相关的资料和信息的，责令改正，给予警告，并处以十万元以上一百万元以下的罚款；").literalModel
    "期货和衍生品法第 144 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 144 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt144P1R0Mapping : LegalModel.EnumerationMapping nvArt144P1R0Model :=
  nvArt144P1R0Model.mapSingleExplicit "违反本法第一百一十七条的规定，期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等未按照规定妥善保存与业务经营相关的资料和信息的，责令改正，给予警告，并处以十万元以上一百万元以下的罚款" [.clause]

@[norm_projection] def nvArt144P1R0Projection : LegalModel.EnumerationProjection nvArt144P1R0Model :=
  nvArt144P1R0Mapping.statement .penalty "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等"
    (decode := nvArt144P1R0Mapping.decodeExact "责令改正，给予警告，并处罚款" "违反本法第一百一十七条的规定，期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等未按照规定妥善保存与业务经营相关的资料和信息的，责令改正，给予警告，并处以十万元以上一百万元以下的罚款")
    (prerequisites := ["违反本法第一百一十七条的规定，未按照规定妥善保存与业务经营相关的资料和信息"])
    (quantityConstraint := some "十万元以上一百万元以下")

/-- 第 144 条第 1 款抽取记录 1（i_253，kind=penalty）。 -/
@[legal_model] def nvArt144P1R1Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 144) "1" "泄露、隐匿、伪造、篡改或者毁损有关文件资料的，责令改正，给予警告，并处以二十万元以上二百万元以下的罚款；情节严重的，处以五十万元以上五百万元以下的罚款，并暂停、吊销相关业务许可或者禁止从事相关业务。").literalModel
    "期货和衍生品法第 144 条第 1 款抽取记录 1 的规范原文逐字映射。"
    "仅用于核对第 144 条第 1 款抽取记录 1 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt144P1R1Mapping : LegalModel.EnumerationMapping nvArt144P1R1Model :=
  nvArt144P1R1Model.mapSingleExplicit "泄露、隐匿、伪造、篡改或者毁损有关文件资料的，责令改正，给予警告，并处以二十万元以上二百万元以下的罚款；情节严重的，处以五十万元以上五百万元以下的罚款，并暂停、吊销相关业务许可或者禁止从事相关业务" [.clause]

@[norm_projection] def nvArt144P1R1Projection : LegalModel.EnumerationProjection nvArt144P1R1Model :=
  nvArt144P1R1Mapping.statement .penalty "期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等"
    (decode := nvArt144P1R1Mapping.decodeExact "责令改正，给予警告，并处罚款；情节严重的，处以罚款，并暂停、吊销相关业务许可或者禁止从事相关业务" "泄露、隐匿、伪造、篡改或者毁损有关文件资料的，责令改正，给予警告，并处以二十万元以上二百万元以下的罚款；情节严重的，处以五十万元以上五百万元以下的罚款，并暂停、吊销相关业务许可或者禁止从事相关业务")
    (prerequisites := ["泄露、隐匿、伪造、篡改或者毁损有关文件资料"])
    (quantityConstraint := some "二十万元以上二百万元以下；情节严重的，五十万元以上五百万元以下")

/-- 第 144 条第 1 款抽取记录 2（i_253，kind=penalty）。 -/
@[legal_model] def nvArt144P1R2Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 144) "1" "对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款。").literalModel
    "期货和衍生品法第 144 条第 1 款抽取记录 2 的规范原文逐字映射。"
    "仅用于核对第 144 条第 1 款抽取记录 2 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt144P1R2Mapping : LegalModel.EnumerationMapping nvArt144P1R2Model :=
  nvArt144P1R2Model.mapSingleExplicit "对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款" [.clause]

@[norm_projection] def nvArt144P1R2Projection : LegalModel.EnumerationProjection nvArt144P1R2Model :=
  nvArt144P1R2Mapping.statement .penalty "直接负责的主管人员和其他直接责任人员"
    (decode := nvArt144P1R2Mapping.decodeExact "给予警告，并处罚款" "对直接负责的主管人员和其他直接责任人员给予警告，并处以十万元以上一百万元以下的罚款")
    (prerequisites := ["期货经营机构、期货交易场所、期货结算机构、期货服务机构和非期货经营机构结算参与人等违反本法第一百一十七条规定，未按照规定妥善保存与业务经营相关的资料和信息，或者泄露、隐匿、伪造、篡改、毁损有关文件资料"])
    (quantityConstraint := some "十万元以上一百万元以下")

/-! ## 第 154 条（1 条抽取记录） -/

/-- 第 154 条第 1 款抽取记录 0（i_264，kind=procedure）。 -/
@[legal_model] def nvArt154P1R0Model : LegalModel (List NormClause) :=
  (SourceText.inEdition ⟨"cn_03_023", "2022-04-20"⟩ (.ordinary 154) "1" "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金、违法所得，违法行为人的财产不足以支付的，优先用于承担民事赔偿责任。").literalModel
    "期货和衍生品法第 154 条第 1 款抽取记录 0 的规范原文逐字映射。"
    "仅用于核对第 154 条第 1 款抽取记录 0 的规范原文与抽取字段覆盖，实体规则由 LiabilityBands 实质模块刻画。"
    [.clause]

@[legal_model] def nvArt154P1R0Mapping : LegalModel.EnumerationMapping nvArt154P1R0Model :=
  nvArt154P1R0Model.mapSingleExplicit "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金、违法所得，违法行为人的财产不足以支付的，优先用于承担民事赔偿责任" [.clause]

@[norm_projection] def nvArt154P1R0Projection : LegalModel.EnumerationProjection nvArt154P1R0Model :=
  nvArt154P1R0Mapping.statement .procedure "违法行为人"
    (decode := nvArt154P1R0Mapping.decodeExact "财产不足以支付时，优先用于承担民事赔偿责任" "违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金、违法所得，违法行为人的财产不足以支付的，优先用于承担民事赔偿责任")
    (prerequisites := ["违反本法规定，应当承担民事赔偿责任和缴纳罚款、罚金、违法所得，违法行为人的财产不足以支付"])

end CnLaw.Semantics.Economic.FinancialRegulation.Futures.NormVerifySupplement.LiabilityBands
