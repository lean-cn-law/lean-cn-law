import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization

/-!
# 民族自治地方的代表和行政首长（宪法第113、114条，1982—2018年）

第113条分别保障其他居住民族的适当代表名额，以及实行区域自治民族
公民担任人大常委会主任或者副主任；第114条规定政府行政首长的资格。
前者的适当名额不能由人数非零直接推出，后两款也不要求所有副职均为
该民族公民。民族、居住地域和实际人员身份均须另有证据。
-/
namespace CnLaw.Semantics.Constitution.LocalOrgans.AutonomousRepresentation

open CnLaw CnLaw.Organization
open CnLaw.Semantics.Constitution.LocalOrgans

/-! ## 第113条第一款：其他居住民族的适当名额 -/

/-- 在自治区、自治州、自治县之外，本款不独立确定代表名额。
“适当”由适用法律或已核实的评估提供，并非任意固定整数。 -/
@[legal_model] def otherEthnicRepresentation (area : Unit)
    (otherResidentEthnicity appropriateSeats : FactStatus) : FactStatus :=
  if ethnicAutonomousAreas.contains area then
    FactStatus.all [otherResidentEthnicity, appropriateSeats]
  else .undetermined

@[legal_versioned_model] def otherEthnicRepresentationVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) => otherEthnicRepresentation) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 113 "1"
      "自治区、自治州、自治县的人民代表大会中，除实行区域自治的民族的代表外，其他居住在本行政区域内的民族也应当有适当名额的代表。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "其他居住民族也享有适当的代表名额；不可用自治民族的代表代替。"
                       scopeNote := "适当名额不自作定量；仅对已确认的居住民族与相应自治区域核对。"
                       externalFacts := ["其他民族居住在该行政区域","依法确定的名额适当性"] }) ()
  ] (projectionNames := ["","","","","","otherEthnicRepresentationBinding"])

example : otherEthnicRepresentation .autonomousCounty .established .undetermined = .undetermined := by decide

/-! ## 第113条第二款：人大常委会主任或者副主任 -/

/-- 主任与副主任为可选择满足法定要求的两个职务类别。
副主任类别可有多人，本款并未规定每人均需满足该条件。 -/
@[legal_model, legal_non_action] inductive StandingOffice where
  | director | deputyDirector deriving DecidableEq, Repr

@[legal_versioned_model] def standingOfficesVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([StandingOffice.director,.deputyDirector] : List StandingOffice)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 113 "2"
      "自治区、自治州、自治县的人民代表大会常务委员会中应当有实行区域自治的民族的公民担任主任或者副主任。"
      (fun source => { source := source, methods := [.literal]
                       conclusion := "明列主任或副主任，两种职位至少有其一由自治民族公民担任。"
                       scopeNote := "或者为选择条件，不要求两个职务类别都满足。" }) ()
  ] (projectionNames := ["","","","","","standingOfficesBinding"])

@[legal_model] def standingOfficesMapping : LegalModel.EnumerationMapping standingOfficesBinding :=
  ⟨[("主任",[.director]),("副主任",[.deputyDirector])],by decide,by decide,by decide,by decide⟩

@[legal_model] def standingHistoricalMapping0 : LegalModel.EnumerationMapping standingOfficesVersions.case0 :=
  LegalModel.EnumerationMapping.rebind standingOfficesMapping rfl

@[legal_model] def standingHistoricalMapping1 : LegalModel.EnumerationMapping standingOfficesVersions.case1 :=
  LegalModel.EnumerationMapping.rebind standingOfficesMapping rfl

@[legal_model] def standingHistoricalMapping2 : LegalModel.EnumerationMapping standingOfficesVersions.case2 :=
  LegalModel.EnumerationMapping.rebind standingOfficesMapping rfl

@[legal_model] def standingHistoricalMapping3 : LegalModel.EnumerationMapping standingOfficesVersions.case3 :=
  LegalModel.EnumerationMapping.rebind standingOfficesMapping rfl

@[legal_model] def standingHistoricalMapping4 : LegalModel.EnumerationMapping standingOfficesVersions.case4 :=
  LegalModel.EnumerationMapping.rebind standingOfficesMapping rfl

@[norm_projection] def standingOfficesProjection : LegalModel.EnumerationProjection standingOfficesBinding :=
  { relation := .duty, paragraphRelations := [.duty], prerequisites := []
    actor := "自治区、自治州、自治县的人民代表大会常务委员会"
    decode := fun text => do
      let tail ← text.dropPrefix? "应当有实行区域自治的民族的公民担任"
      LegalModel.decodeCoveredClauses "或者" standingOfficesMapping.decode tail.toString
    variants := [(fun s => s.replace "主任或者副主任" "副主任或者主任",some true),
                 (fun s => s.replace "主任或者副主任" "主任",some false),
                 (fun s => s.replace "或者" "和",none)], auditModelOmissions := true }

/-- 两个事实分别表示是否存在具有法定民族身份的任职者，各自均可待核。
不是把所有副主任合为同一个自然人。 -/
@[legal_model] def satisfiesStandingOffice (area : Unit) (director deputy : FactStatus) : FactStatus :=
  if ethnicAutonomousAreas.contains area then FactStatus.or director deputy
  else .undetermined

@[legal_model] def standingOfficeRequirement : LegalModel (Unit → FactStatus → FactStatus → FactStatus) :=
  ⟨standingOfficesBinding.reading,satisfiesStandingOffice⟩

example : satisfiesStandingOffice .autonomousRegion .negated .established = .established ∧
    satisfiesStandingOffice .autonomousRegion .negated .undetermined = .undetermined := by decide

/-! ## 第114条：行政首长的资格 -/

/-- 每个自治层级对应不同首长称谓，不把自治区主席与其他机关的主席等同。
映射保存地域—首长的配对；个案人员是否为该民族公民须核实。 -/
@[legal_versioned_model] def executiveAreasVersions :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    ([Unit.autonomousRegion,.autonomousPrefecture,.autonomousCounty] : List Unit)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018] 114 "1"
      "自治区主席、自治州州长、自治县县长由实行区域自治的民族的公民担任。"
      (fun source => { source := source, methods := [.literal,.systematic]
                       conclusion := "三个自治层级的政府行政首长应由实行区域自治的民族的公民担任。"
                       scopeNote := "不将这一资格自动推广到副职或非自治地区。" }) ()
  ] (projectionNames := ["","","","","","executiveAreasBinding"])

@[legal_model] def executiveAreasMapping : LegalModel.EnumerationMapping executiveAreasBinding :=
  ⟨[("自治区主席",[.autonomousRegion]),("自治州州长",[.autonomousPrefecture]),
    ("自治县县长",[.autonomousCounty])],by decide,by decide,by decide,by decide⟩

@[legal_model] def executiveHistoricalMapping0 : LegalModel.EnumerationMapping executiveAreasVersions.case0 :=
  LegalModel.EnumerationMapping.rebind executiveAreasMapping rfl

@[legal_model] def executiveHistoricalMapping1 : LegalModel.EnumerationMapping executiveAreasVersions.case1 :=
  LegalModel.EnumerationMapping.rebind executiveAreasMapping rfl

@[legal_model] def executiveHistoricalMapping2 : LegalModel.EnumerationMapping executiveAreasVersions.case2 :=
  LegalModel.EnumerationMapping.rebind executiveAreasMapping rfl

@[legal_model] def executiveHistoricalMapping3 : LegalModel.EnumerationMapping executiveAreasVersions.case3 :=
  LegalModel.EnumerationMapping.rebind executiveAreasMapping rfl

@[legal_model] def executiveHistoricalMapping4 : LegalModel.EnumerationMapping executiveAreasVersions.case4 :=
  LegalModel.EnumerationMapping.rebind executiveAreasMapping rfl

@[norm_projection] def executiveAreasProjection : LegalModel.EnumerationProjection executiveAreasBinding :=
  { relation := .duty, paragraphRelations := [.duty], prerequisites := []
    focus := .subject "由实行区域自治的民族的公民担任"
    decode := LegalModel.decodeCoveredClauses "、" executiveAreasMapping.decode
    variants := [(fun s => s.replace "自治区主席、自治州州长" "自治州州长、自治区主席",some true),
                 (fun s => s.replace "自治州州长、" "",some false)], auditModelOmissions := true }

/-- 行政首长的民族资格约束与具体职务所属层级分别核验。 -/
@[legal_model, legal_non_action] inductive ExecutiveCriterion where
  | citizenOfAutonomousEthnicity deriving DecidableEq, Repr

@[legal_model] def executiveCriterion : LegalModel (List ExecutiveCriterion) :=
  ⟨executiveAreasBinding.reading,[.citizenOfAutonomousEthnicity]⟩

@[legal_model] def executiveCriterionMapping : LegalModel.EnumerationMapping executiveCriterion :=
  ⟨[("由实行区域自治的民族的公民担任",[.citizenOfAutonomousEthnicity])],
    by decide,by decide,by decide,by decide⟩

@[norm_projection] def executiveCriterionProjection : LegalModel.EnumerationProjection executiveCriterion :=
  { relation := .duty, paragraphRelations := [.duty],
    actor := "自治区主席、自治州州长、自治县县长",prerequisites := [],
    decode := executiveCriterionMapping.decode }

/-- 本条义务仅限已确认的对应行政首长，不判断其他职位的任职资格。 -/
@[legal_model] def executiveEligibility (area : Unit) (isExecutive autonomousEthnicity : FactStatus) : FactStatus :=
  if executiveAreasBinding.expected.contains area then
    match isExecutive with
    | .established => autonomousEthnicity
    | _ => .undetermined
  else .undetermined

@[legal_model] def executiveEligibilityBinding : LegalModel (Unit → FactStatus → FactStatus → FactStatus) :=
  ⟨executiveAreasBinding.reading,executiveEligibility⟩

example : executiveEligibility .autonomousCounty .established .negated = .negated ∧
    executiveEligibility .autonomousCounty .undetermined .negated = .undetermined := by decide

/-! ## 独立历史正文见证：仅核引文，不声称旧版 Norm 已抽取。 -/

@[norm_projection] def otherEthnicRepresentationVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels otherEthnicRepresentationVersions.rules

@[norm_projection] def standingOfficesVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels standingOfficesVersions.rules

@[norm_projection] def executiveAreasVersionsHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels executiveAreasVersions.rules

end CnLaw.Semantics.Constitution.LocalOrgans.AutonomousRepresentation
