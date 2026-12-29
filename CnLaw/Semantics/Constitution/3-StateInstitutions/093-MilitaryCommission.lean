import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 中央军事委员会的领导职权、组成、主席负责制与任期

名单的三行接续第二款。职务不等于具体任职人。领导全国武装力量与第二十九条的归属关系分别核对。
-/
namespace CnLaw.Semantics.Constitution.MilitaryCommission
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article93
  retained_from .enacted1982
  source 93
  where
  | S leadership source "1"  -- AI 层级原文：句子｜中华人民共和国中央军事委员会领导全国武装力量。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中华人民共和国中央军事委员会
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "限定本条规定的国家机关。" }
      | PROPN "中央军事委员会" export_term commissionTerm =>
          model commission := CnLaw.Semantics.Constitution.StateInstitution.powers.militaryChairInstitution =>
            { explanation := "沿用第六十二条选举军委主席所指的机关，区别于主席本人。" }
    | VERB as mandate model mandateKind : NKind := .power  -- AI 层级原文：动词短语｜领导全国武装力量
      | VERB "领导" =>
          model lead : ObjectId := ⟨"action.lead.armed-forces"⟩ =>
            { explanation := "机关的领导职能，不据此确认具体命令合法或已经实施。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜全国武装力量
        | NOUN "全国" .nmod => use_term stateNature.prcTerm as nationwide => { explanation := "限定武装力量的国家范围。" }
        | NOUN "武装力量" =>
            use_term complianceDuty.armedForcesTerm as forces =>
              { explanation := "武装力量整体，与某次行动的执行人分开。" }
    | PUNCT "。"
  | S composition source "2"  -- AI 层级原文：句子｜中央军事委员会由下列人员组成：主席，副主席若干人，委员若干人。
    | PROPN "中央军事委员会" .nsubj =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "本款列本机关的组成职务。" }
    | VERB as seatsFrame  -- AI 层级原文：动词短语｜由下列人员组成：主席，副主席若干人，委员若干人
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜由下列人员
        | ADP "由", { explanation := "引出组成成员。" }
        | NOUN  -- AI 层级原文：名词短语｜下列人员
          | DET "下列", { explanation := "统领冒号以下全部三项。" }
          | NOUN "人员", { explanation := "按职务列出，不确定具体任职人。" }
      | VERB "组成" =>
          model compose : ObjectId := ⟨"relation.office-composition"⟩ =>
            { explanation := "把列出的职务与本机关相联系。" }
      | PUNCT "："
      | NOUN .obj  -- AI 层级原文：名词短语｜主席，副主席若干人，委员若干人
        | NOUN "主席" =>
            model chairSeat : ObjectId := powers.militaryChairBinding =>
              { explanation := "主席单列，未附若干人。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜副主席若干人
          | NOUN "副主席" =>
              model viceSeat : ObjectId := ⟨"cn.office.militaryViceChair"⟩ =>
                { explanation := "军委副主席，区别于国家副主席。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model viceCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "未指定确数。" }
            | NOUN "人" =>
                model viceUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "人数只限定副主席。" }
        | PUNCT "，"
        | NOUN .conj  -- AI 层级原文：名词短语｜委员若干人
          | NOUN "委员" =>
              model memberSeat : ObjectId := ⟨"cn.office.militaryCommissioner"⟩ =>
                { explanation := "只指委员，不是第六十二条除主席外的全部组成人员。" }
          | NOUN .nummod
            | NUM "若干" .nummod =>
                model memberCount : CnLaw.Semantics.ComparisonConditions.IndefiniteCardinality := .unspecified =>
                  { explanation := "委员人数另定，不必等于副主席人数。" }
            | NOUN "人" =>
                model memberUnit : CnLaw.Semantics.ComparisonConditions.Unit := .count =>
                  { explanation := "人数只限定委员。" }
    | PUNCT "。"
  | S responsibility source "3"  -- AI 层级原文：句子｜中央军事委员会实行主席负责制。
    | PROPN "中央军事委员会" .nsubj =>
        use_term leadership.commissionTerm as commission =>
          { explanation := "主席负责制适用于军委。" }
    | VERB as responsibilityFrame  -- AI 层级原文：动词短语｜实行主席负责制
      | VERB "实行" =>
          model practice : ObjectId := ⟨"action.apply.responsibility-system"⟩ =>
            { explanation := "实行本款指明的负责制度。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜主席负责制
        | NOUN "主席" .nmod => model head := composition.chairSeat => { explanation := "沿用第二款的军委主席职务。" }
        | NOUN "负责制" =>
            model system : ObjectId := ⟨"institution.chair-responsibility"⟩ =>
              { explanation := "本款未列明主席向谁负责。" }
    | PUNCT "。"
  | S duration source "4" ({ conclusion := "两个实际任期的比较。", scopeNote := "每届任期逐届比较。" })  -- AI 层级原文：句子｜中央军事委员会每届任期同全国人民代表大会每届任期相同。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜中央军事委员会每届任期
      | PROPN "中央军事委员会" .nmod => use_term leadership.commissionTerm as commission =>
          { explanation := "实际任期所属机关。" }
      | DET "每届" .det =>
          model everyCommissionTerm := termLength.eachTerm =>
            { explanation := "逐届适用。" }
      | NOUN "任期" => use_term termLength.tenureTerm as commissionTerm => { explanation := "同第六十条的任期概念。" }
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

end CnLaw.Semantics.Constitution.MilitaryCommission

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.TenureEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Entity.RelationEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«093-MilitaryCommission»

namespace CheckTenure93
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution MilitaryCommission Tests.Sources.HistoricalCorpus
open CnLawNational.N.Constitution.S001

private def rows93 := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article93] article93).getD []
private def reference93 := [i_197, i_198, i_199, i_200, i_201, i_202, i_203].flatMap (·.rules)

-- The independent 2018 extraction has seven printed spans, including
-- the heading and three lines of the second statutory paragraph.
#guard reference93.map (·.kind) ==
  [.power, .definition, .definition, .definition, .definition, .other, .other]
#guard
  let quotes := reference93.map (·.quote)
  let editions := (rows93.map (·.source.provision.edition)).eraseDups
  editions.length == 6 && editions.all fun edition =>
    let rows := rows93.filter (·.source.provision.edition == edition)
    rows.map (·.source.provision.paragraph) == ["1", "2", "3", "4"] &&
      rows.map (·.source.quotation) ==
        quotes.take 1 ++ [String.join ((quotes.drop 1).take 4)] ++ quotes.drop 5

private def cmc93 : ObjectId := ⟨"cn-cmc"⟩
private def chair93 : ObjectId := ⟨"cn.office.militaryChair"⟩
private def vice93 : ObjectId := ⟨"cn.office.militaryViceChair"⟩
private def member93 : ObjectId := ⟨"cn.office.militaryCommissioner"⟩

private def articles := [GeneralPrinciple.article1,GeneralPrinciple.article2,RuleOfLaw.article5,
  CongressTerm.article60,StateInstitution.article62,article93]
#guard Tests.TenureEvidence.check articles article93 cmc93 `duration.commissionTerm

private def leadershipAt (db : Registry Edition) (e : Edition) (day : Nat) : Option Bool := do
  let s ← (db.atEdition (article93.key `leadership) e).toOption
  let windows := articlePreparedWindows.windowIndex article93.domain.editions
  guard (s.active (windows.selectionAtLegalDay day))
  let p ← (← (query s `leadership.lead).toOption).cursor.predication.toOption
  let actor ← (← p.subject.nominalHead.toOption).objectId.toOption
  let target ← (← p.object.nominalHead.toOption).objectId.toOption
  let some country ← p.object.nominalOwner.toOption | none
  let action ← p.predicate.objectId.toOption
  guard (actor == cmc93 && p.modality == some .power && action == ⟨"action.lead.armed-forces"⟩ &&
    target == ⟨"cn.constitution.art5.armedForces"⟩ && country == ⟨"cn-prc"⟩ &&
    (← p.subject.nominalOwner.toOption) == some country)
  let event : ObjectId := ⟨"test.order"⟩
  let reading : LegalModel.ConceptReading :=
    { source := s.record.site.source, methods := [.literal], conclusion := "领导", scopeNote := "本次行为" }
  let roles := fun (a t c r : ObjectId) =>
    [((⟨"role.actor"⟩ : ObjectId),a),(⟨"role.target"⟩,t),(⟨"role.country"⟩,c),(⟨"role.event"⟩,r)]
  let observe (a t c : ObjectId) (v : Bool) :
      CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => (roles a t c event).lookup role,
      ⟨event,[],[⟨event,action,v,⟨fun instant => instant == day⟩,.recorded reading.source⟩]⟩⟩
  let answer := fun instant records occurrence =>
    let evidence : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
      ⟨instant,[⟨action,[reading],[]⟩],records,fun _ _ => true⟩
    evidence.answer action (roles actor target country occurrence)
  let yes := observe cmc93 ⟨"cn.constitution.art5.armedForces"⟩ ⟨"cn-prc"⟩ true
  let no := observe actor target country false
  return answer day [] event == none && answer day [yes] event == some true &&
    answer day [no] event == some false && answer day [yes,no] event == none &&
    answer day [yes] ⟨"test.other"⟩ == none && answer (day+1) [yes] event == none &&
    answer day [observe target actor country true] event == none &&
    answer day [observe actor target cmc93 true] event == none

private def organizationAt (db : Registry Edition) (e : Edition) : Option Bool := do
  let s ← (db.atEdition (article93.key `composition) e).toOption
  let composition ← (← (query s `composition.compose).toOption).cursor.predication.toOption
  let g ← composition.object.projectedGroup
  let heads ← (g.members.mapM Cursor.nominalHead).toOption
  let ids ← (heads.mapM Cursor.objectId).toOption
  let [none,some vc,some mc] ← (g.members.mapM Cursor.indefiniteMeasure).toOption | none
  guard ((← composition.subject.objectId.toOption) == cmc93 &&
    ids == [chair93,vice93,member93] && !ids.contains ⟨"cn.office.militaryMember"⟩ &&
    vc.cardinality == .unspecified && mc.cardinality == .unspecified &&
    vc.measure == .count && mc.measure == .count && vc.number.id != mc.number.id && vc.unit.id != mc.unit.id)
  let r ← (db.atEdition (article93.key `responsibility) e).toOption
  let practice ← (← (query r `responsibility.practice).toOption).cursor.predication.toOption
  let organ ← practice.subject.objectId.toOption
  let office ← practice.object.nominalOwner.toOption
  let applies := fun body holder => organ == body && office == some holder
  return applies cmc93 chair93 && !applies cmc93 vice93 && !applies ⟨"cn-state-council"⟩ chair93

#guard (registryFor articles).toOption.any fun db =>
  let days := [19841201,19891201,19941201,20001201,20051201,20201201]
  supportedEditions.length == days.length && (supportedEditions.zip days).all fun (e,day) =>
    leadershipAt db e day == some true && organizationAt db e == some true

end CheckTenure93
CNLAW-END-TESTS -/
