import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.StandingCommitteeTerm
import CnLaw.Semantics.Shared.NumericBounds

/-!
# 人民法院及检察院首长届期、连任限制与组织法保留
2018年第129、135条，1982—2004年旧第124、130条，以及现行第124条第七款。

最高人民法院院长与最高人民检察院检察长均为每届任期同全国人大、
连续任职不超过两届；本条未规定所有地方法院院长、检察长也受同一上限。
组织或职权由法律规定只标示需要法定依据，不直接授予某个具体职权。
-/
namespace CnLaw.Semantics.Constitution.JudiciaryTenure

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.ComparisonConditions

/-- 同届期与不超过两届是相互独立的条件；具体届数及全国人大届期由证据提供。 -/
@[legal_model] def tenureWithin (bound : Bound) (officeTerm congressTerm consecutiveTerms : Nat) : Bool :=
  StandingCommitteeTerm.sameTerm officeTerm congressTerm && decide (bound.holds consecutiveTerms)

@[legal_versioned_model] def courtTermHistorical :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    (⟨.le,2,.count,⟨"最高人民法院院长","连续任职届数"⟩⟩ : Bound)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 124 "2"
      "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "最高法院院长连任上限为两届；每届任期同全国人大。"
                       scopeNote := "仅本条明文及该职位，不能推定副职或地方机关同样限制。" }) ()
  ]

@[legal_model] def courtTerm : LegalModel Bound :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "2"
        "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
     methods := [.literal,.historical]
     conclusion := "最高法院院长连任上限为两届；每届任期同全国人大。"
     scopeNote := "旧条正文同文，新条号的全仓沿革登记尚待补；只核该职位。"
     supporting := [⟨constitutionFamily.source .amended2004 124 "2"
        "最高人民法院院长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。",
        .historicalText,"旧版同文。 "⟩] },
    courtTermHistorical.case0.expected⟩

@[legal_model] def courtTenureBinding : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨courtTerm.reading,tenureWithin courtTerm.expected⟩

@[norm_projection] def courtTenureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels (courtTermHistorical.rules ++ [courtTerm])

@[legal_versioned_model] def procuratorTermHistorical :=
  LegalModel.Versioned.fromEditions constitutionFamily (fun (_ : _root_.Unit) =>
    (⟨.le,2,.count,⟨"最高人民检察院检察长","连续任职届数"⟩⟩ : Bound)) [
    .retained [.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004] 130 "2"
      "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
      (fun source => { source := source, methods := [.literal,.historical]
                       conclusion := "最高检察院检察长连任上限为两届；每届任期同全国人大。"
                       scopeNote := "不推定副职或地方检察长同样限制。" }) ()
  ]

@[legal_model] def procuratorTerm : LegalModel Bound :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "2"
        "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。"
     methods := [.literal,.historical]
     conclusion := "最高检察院检察长连任上限为两届；每届任期同全国人大。"
     scopeNote := "旧条同文；不从条号移位本身推定个案任职效力。"
     supporting := [⟨constitutionFamily.source .amended2004 130 "2"
        "最高人民检察院检察长每届任期同全国人民代表大会每届任期相同，连续任职不得超过两届。",
        .historicalText,"旧版同文。 "⟩] },
    procuratorTermHistorical.case0.expected⟩

@[legal_model] def procuratorTenureBinding : LegalModel (Nat → Nat → Nat → Bool) :=
  ⟨procuratorTerm.reading,tenureWithin procuratorTerm.expected⟩

@[norm_projection] def procuratorTenureHistoricalTexts : LegalModel.HistoricalQuotationProjection :=
  LegalModel.HistoricalQuotationProjection.ofModels (procuratorTermHistorical.rules ++ [procuratorTerm])

-- 当前真实抽取分别把届期、连任限制写入 when/amt 及不同记录；
-- 现有枚举对照不支持这些数值字段，不能将本模型的证明冒充实际 Norm 对照。
example : courtTenureBinding.expected 5 5 2 = true ∧
    courtTenureBinding.expected 5 5 3 = false ∧
    procuratorTenureBinding.expected 4 5 2 = false := by decide

/-! ## 法律保留：第124条第七款、第129及135条第三款 -/

@[legal_model, legal_non_action] inductive ReservedMatter where
  | organization | competence deriving DecidableEq, Repr

@[legal_model] def supervisionReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 124 "7" "监察委员会的组织和职权由法律规定。"
     methods := [.literal]
     conclusion := "监察委员会组织和职权均由法律规定。"
     scopeNote := "没有具体法定授权证据不自行推出权限。" },[.organization,.competence]⟩

@[legal_model] def supervisionReservedMapping : LegalModel.EnumerationMapping supervisionReserved :=
  ⟨[("组织",[.organization]),("职权",[.competence])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def supervisionReservedProjection : LegalModel.EnumerationProjection supervisionReserved :=
  { relation := .other, paragraphRelations := [.other], actor := "监察委员会", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      LegalModel.decodeCoveredClauses "和" supervisionReservedMapping.decode terms.toString,
    auditModelOmissions := true }

@[legal_model] def courtReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 129 "3" "人民法院的组织由法律规定。"
     methods := [.literal]
     conclusion := "法院组织须由法律规定。"
     scopeNote := "本款本身没有列出法院所有具体权限。" },[.organization]⟩

@[legal_model] def courtReservedMapping : LegalModel.EnumerationMapping courtReserved :=
  ⟨[("组织",[.organization])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def courtReservedProjection : LegalModel.EnumerationProjection courtReserved :=
  { relation := .other, paragraphRelations := [.other], actor := "人民法院", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      courtReservedMapping.decode terms.toString }

@[legal_model] def procuratorReserved : LegalModel (List ReservedMatter) :=
  ⟨{ source := constitutionFamily.source .amended2018 135 "3" "人民检察院的组织由法律规定。"
     methods := [.literal]
     conclusion := "检察院组织须由法律规定。"
     scopeNote := "本款不能推定任何具体检察权。" },[.organization]⟩

@[legal_model] def procuratorReservedMapping : LegalModel.EnumerationMapping procuratorReserved :=
  ⟨[("组织",[.organization])],by decide,by decide,by decide,by decide⟩

@[norm_projection] def procuratorReservedProjection : LegalModel.EnumerationProjection procuratorReserved :=
  { relation := .other, paragraphRelations := [.other], actor := "人民检察院", prerequisites := []
    decode := fun text => do
      let terms ← text.dropSuffix? "由法律规定"
      procuratorReservedMapping.decode terms.toString }

end CnLaw.Semantics.Constitution.JudiciaryTenure
