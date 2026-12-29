import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 国务院任期及连续任职上限

每届任期同全国人大。连续两届的限制只列总理、副总理、国务委员。
-/

namespace CnLaw.Semantics.Constitution.StateCouncilTerm
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article87
  retained_from .enacted1982
  where
  | S duration source 87 "1" ({ conclusion := "两个实际任期的比较。", scopeNote := "每届任期逐届比较。" })  -- AI 层级原文：句子｜国务院每届任期同全国人民代表大会每届任期相同。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国务院每届任期
      | PROPN "国务院" .nmod => use_term identity.cabinetTerm as cabinet =>
          { explanation := "实际任期所属机关。" }
      | DET "每届" .det =>
          model everyCabinetTerm := termLength.eachTerm =>
            { explanation := "逐届适用。" }
      | NOUN "任期" => use_term termLength.tenureTerm as cabinetTerm => { explanation := "同第六十条的任期概念。" }
    | VERB as comparison  -- AI 层级原文：动词短语｜同全国人民代表大会每届任期相同
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同", { explanation := "引出任期比较对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as legislature =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | DET "每届" .det =>
              model everyLegislativeTerm := termLength.eachTerm =>
                { explanation := "逐届适用。" }
          | NOUN "任期" => use_term termLength.tenureTerm as legislativeTerm => { explanation := "同第六十条的任期概念。" }
      | ADJ "相同" =>
          model equality : NumericComparison true true := .eq =>
            { explanation := "比较两个实际机关任期，不规定同日起止。" }
    | PUNCT "。"
  | S limit source 87 "2"  -- AI 层级原文：句子｜总理、副总理、国务委员连续任职不得超过两届。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜总理、副总理、国务委员
      | NOUN "总理" => model premier := councilResponsibility.head =>
          { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "副总理" .conj => model vice := CnLaw.Semantics.Constitution.StateCouncilOrganization.composition.viceSeat =>
          { explanation := "与国务院组成中的对应职务一致。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "国务委员" .conj => model councillor := composition.councillorSeat =>
          { explanation := "与国务院组成中的对应职务一致。" }
    | VERB as limitFrame  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction .advcl  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art87.consecutive"⟩ =>
              { explanation := "限制的是连续任职。" }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art87.holding"⟩ =>
              { explanation := "计数对象为连续任职的届数。" }
      | AUX "不得" .aux => model force : NKind := .prohibition => { explanation := "禁止超出两届。" }
      | VERB "超过" =>
          model exceed : NumericComparison true true := .gt =>
            { explanation := "恰好两届在本上限以内。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜两届
        | NUM "两" .nummod => model maximum : Nat := 2 => { explanation := "连续届数的上限。" }
        | NOUN "届" => model termCount : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
            { explanation := "按连续任职的届数计。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateCouncilTerm

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«087-StateCouncilTerm»

namespace CheckTenure87
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution StateCouncilTerm Tests.Sources.HistoricalCorpus
open CnLawNational.N.Constitution.S001

private def rows := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article87] article87).getD []
private def reference := CnLawNational.N.Constitution.S001.i_186.rules ++ CnLawNational.N.Constitution.S001.i_187.rules
#guard rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  reference.map (·.quote)
#guard reference.map (·.kind) == [.other, .prohibition]

private def articles := [GeneralPrinciple.article2,CongressTerm.article60,StateInstitution.article62,
  StateCouncilIdentity.article85,StateCouncilOrganization.article86,article87]
#guard Tests.TenureEvidence.check articles article87 ⟨"cn-state-council"⟩ `duration.cabinetTerm

private def limits87 : Option Bool := do
  let db ← (registryFor articles).toOption
  let windows := articlePreparedWindows.windowIndex article87.domain.editions
  for e in supportedEditions do
    let s ← (db.atEdition (article87.key `limit) e).toOption
    if e == .amended2018 then
      guard (!s.active (windows.selectionAtLegalDay 20180310) && s.active (windows.selectionAtLegalDay 20180311))
    let frame ← (query s `limit.limitFrame).toOption
    let limit ← frame.cursor.memberBound.toOption
    let roster ← (db.atEdition (StateCouncilOrganization.article86.key `composition) e).toOption
    let persons ← (query roster `composition.persons).toOption
    let group ← (← persons.cursor.apposition.toOption).supplement.projectedGroup
    let heads ← (group.members.mapM Cursor.nominalHead).toOption
    let ids ← (heads.mapM Cursor.objectId).toOption
    guard (limit.participants == [⟨"cn.office.premier"⟩,⟨"cn.office.vicePremier"⟩,⟨"cn.office.stateCouncillor"⟩] &&
      ids.take 3 == limit.participants && ids.contains ⟨"cn.office.secretaryGeneral"⟩ &&
      ids.contains ⟨"cn.office.minister"⟩ && limit.kind == .prohibition &&
      limit.op == .gt && limit.limit.amount == 2 && limit.limit.scale == .count &&
      limit.predicate == ⟨"cn.constitution.art87.holding"⟩ &&
      limit.modifier == ⟨"cn.constitution.art87.consecutive"⟩ &&
      Tests.TenureEvidence.samples limit (ids.drop 3))
    let consecutive ← (query s `limit.consecutive).toOption
    let bad := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == consecutive.id then {row with grammar := {row.grammar with dependency := some .nmod}} else row
    guard (bad != s.record.tree.rows && (← prepare bad).text == s.record.tree.index.text &&
      !validate s s.record.site bad)
  return true
#guard limits87 == some true

end CheckTenure87
CNLAW-END-TESTS -/
