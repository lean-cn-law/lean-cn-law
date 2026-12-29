import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 全国人大常委会任期与连续任职限制

任期等长、履职延续、个人连续任职届数须分别核对。届期届满本身不能作为
下届全国人大已经选出新常委会的证据。
-/
namespace CnLaw.Semantics.Constitution.StandingCommitteeDuration
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article66
  retained_from .enacted1982
  where
  | S duration source 66 "1"
    -- AI 层级原文：句子｜全国人民代表大会常务委员会每届任期同全国人民代表大会每届任期相同，它行使职权到下届全国人民代表大会选出新的常务委员会为止。
    | VERB as comparison
      | NOUN .nsubj  -- AI 层级原文：名词短语｜全国人民代表大会常务委员会每届任期
        | PROPN "全国人民代表大会常务委员会" .nmod => use_term standing.npcscTerm as committee =>
            { explanation := "实际任期所属机关。" }
        | DET "每届" .det =>
            model everyCommitteeTerm := termLength.eachTerm =>
              { explanation := "逐届适用。" }
        | NOUN "任期" => use_term termLength.tenureTerm as committeeTerm => { explanation := "同第六十条的任期概念。" }
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜同全国人民代表大会每届任期
        | ADP "同", { explanation := "引出任期比较对象。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜全国人民代表大会每届任期
          | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as congress =>
              { explanation := "沿用第二条的全国人民代表大会。" }
          | DET "每届" .det =>
              model everyLegislativeTerm := termLength.eachTerm =>
                { explanation := "逐届适用。" }
          | NOUN "任期" => use_term termLength.tenureTerm as legislativeTerm => { explanation := "同第六十条的任期概念。" }
      | ADJ "相同" =>
          model equality : NumericComparison true true := .eq =>
            { explanation := "比较两个实际机关任期，不规定同日起止。" }
    | PUNCT "，"
    | VERB  -- AI 层级原文：动词短语｜它行使职权到下届全国人民代表大会选出新的常务委员会为止
      | PRON "它" .nsubj => model outgoingCommittee := duration.committee =>
          { explanation := "回指本届常委会，不回指后文新一届常委会。" }
      | VERB "行使", { explanation := "本届常委会继续履职，截止条件另核。" }
      | NOUN "职权", { explanation := "延续的是现有职权范围。" }
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜到下届全国人民代表大会选出新的常务委员会为止
        | ADP "到"
        | VERB  -- AI 层级原文：动词短语｜下届全国人民代表大会选出新的常务委员会
          | NOUN  -- AI 层级原文：名词短语｜下届全国人民代表大会
            | ADJ "下届",
              { explanation := "选举机关是下届全国人大，须核对应届次。" }
            | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm as successorElector =>
                { explanation := "选出新常委会的机关。" }
          | VERB "选出" =>
              model completion : SourceOperation := .negation =>
                { explanation := "选出新常委会时原常委会的履职延续结束；缺证时继续待定。" }
          | NOUN  -- AI 层级原文：名词短语｜新的常务委员会
            | ADJ .adjunction  -- AI 层级原文：形容词短语·修饰｜新的
              | ADJ "新",
                { explanation := "新、旧常委会属同一制度机关的不同届次。" }
              | PART "的"
            | NOUN "常务委员会" => use_term standing.npcscTerm as electedBody =>
                { explanation := "这一选举的目标是新一届全国人大常委会。" }
        | PART "为止"

    | PUNCT "。"
  | S consecutiveTenure source 66 "2"  -- AI 层级原文：句子｜委员长、副委员长连续任职不得超过两届。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜委员长、副委员长
      | NOUN "委员长" => use_term offices.chairTerm as chair =>
          { explanation := "对应常委会职务。" }
      | PUNCT "、", { explanation := "连接同一谓语支配的职务。" }
      | NOUN "副委员长" .conj => use_term offices.viceChairTerm as viceChair =>
          { explanation := "对应常委会职务。" }
    | VERB as limitFrame  -- AI 层级原文：动词短语｜连续任职不得超过两届
      | VERB .adjunction .advcl  -- AI 层级原文：动词短语·修饰｜连续任职
        | ADV "连续" .advmod =>
            model consecutive : ObjectId := ⟨"cn.constitution.art66.consecutive"⟩ =>
              { explanation := "限制的是连续任职。" }
        | VERB "任职" =>
            model holding : ObjectId := ⟨"cn.constitution.art66.holding"⟩ =>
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

end CnLaw.Semantics.Constitution.StandingCommitteeDuration

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Quantity
import CnLaw.Kernel.Syntax.Tree.Completion
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«060-CongressTerm»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«066-StandingCommitteeDuration»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«072-ProposalRights»

namespace CnLaw.Semantics.Constitution.Tests.DurationContract066
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteeDuration
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def articles := [GeneralPrinciple.article1,GeneralPrinciple.article2,GeneralPrinciple.article3,EthnicRelations.article4,CongressStatus.article57,CongressTerm.article60,StandingCommitteeComposition.article65,ProposalRights.article72,article66]
private def database := registryFor articles
private def rows := checkedSites articles article66
open CnLawNational.N.Constitution.S001
#guard rows.any fun rs => rs.length == 12 && (rs.map (·.source.provision.edition)).eraseDups.length == 6 &&
  (rs.filter (·.source.provision.edition == "2018-03-11")).all fun row =>
    let item := if row.source.provision.paragraph == "1" then i_146 else i_147
    match item.rules with
    | [rule] => rule.quote == row.source.quotation && item.loc.valid &&
        item.loc.sec.articleId == .ordinary 66 && item.loc.path == row.source.provision.paragraph
    | _ => false
#guard i_147.rules.any (·.kind == .prohibition)

private def geometry66 (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article66.key `duration) e | return false
  let .ok out := query s `duration.committee | return false
  let .ok pronoun := query s `duration.outgoingCommittee | return false
  let .ok newBody := query s `duration.electedBody | return false
  let .ok congress := query s `duration.congress | return false
  let .ok elector := query s `duration.successorElector | return false
  let .ok same := query s `duration.equality | return false
  let .ok finish := query s `duration.completion | return false
  let .ok oldId := out.cursor.objectId | return false
  let .ok pronounId := pronoun.cursor.objectId | return false
  let .ok successorId := newBody.cursor.objectId | return false
  let .ok congressId := congress.cursor.objectId | return false
  let .ok electorId := elector.cursor.objectId | return false
  let .ok cmp := same.cursor.bound | return false
  let .ok .negation := finish.cursor.operation | return false
  let .ok actual := pronoun.cursor.antecedent | return false
  let .ok referencedCongress := congress.cursor.resolve `powerOrgans.npcTerm | return false
  let .ok referencedElector := elector.cursor.resolve `powerOrgans.npcTerm | return false
  return actual.id == out.id && actual.id != newBody.id && out.id < pronoun.id && pronoun.id < newBody.id &&
    oldId == ⟨"cn-npcsc"⟩ && oldId == pronounId && pronounId == successorId &&
    congressId == ⟨"cn-npc"⟩ && congressId == electorId && congress.id != elector.id &&
    referencedCongress.origin.id == referencedElector.origin.id && referencedCongress.targetKey == referencedElector.targetKey &&
    cmp.meaning == some (.numericComparison .eq) && NumericComparison.test .eq 6 6 && !NumericComparison.test .eq 5 6
#guard supportedEditions.all geometry66


private def checkMeasure66 (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article66.key `duration) e | return false
  let .ok h := query s `duration.comparison | return false
  let .ok rule := h.cursor.measureComparison | return false
  let .ok source := db.atEdition (CongressTerm.article60.key `termLength) e | return false
  let .ok origin := query source `termLength.tenure | return false
  let .ok left := query s `duration.committeeTerm | return false
  let .ok right := query s `duration.legislativeTerm | return false
  let .ok refL := left.cursor.resolve `termLength.tenureTerm | return false
  let .ok refR := right.cursor.resolve `termLength.tenureTerm | return false
  return rule.owner == ⟨"cn-npcsc"⟩ && rule.referenceOwner == ⟨"cn-npc"⟩ &&
    rule.magnitude == 5 && rule.scale == .calendarYear && rule.operation == .eq &&
    decide (rule.source = source.record.site) && rule.origin == origin.id &&
    refL.targetKey == CongressTerm.article60.key `termLength && refL.targetKey == refR.targetKey &&
    refL.origin.id == refR.origin.id && refL.origin.id == rule.origin &&
    rule.evaluate ⟨"cn-npcsc"⟩ 5 .calendarYear == some true &&
    rule.evaluate ⟨"cn-npcsc"⟩ 6 .calendarYear == some false &&
    (rule.evaluate ⟨"other"⟩ 5 .calendarYear).isNone &&
    (rule.evaluate rule.owner 5 .calendarMonth).isNone

private def checkCompletion66 (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article66.key `duration) e | return false
  let .ok h := query s `duration.completion | return false
  let .ok ending := h.cursor.completion | return false
  let .ok prev := query s `duration.committee | return false
  let .ok next := query s `duration.electedBody | return false
  let .ok pr := query s `duration.outgoingCommittee | return false
  let .ok ante := pr.cursor.antecedent | return false
  let event : ObjectId := ⟨"successor election"⟩
  let old : ObjectId := ⟨"outgoing standing committee"⟩
  let actor : ObjectId := ⟨"next congress"⟩
  let successor : ObjectId := ⟨"new standing committee"⟩
  let key := ending.demand event old actor successor
  return ending.antecedent.id == prev.id && ante.id == prev.id && ending.target.id == next.id && prev.id != next.id &&
    ending.actorType == ⟨"cn-npc"⟩ && ending.successorType == ⟨"cn-npcsc"⟩ &&
    decide (key.site = s.record.site) && key.occurrence == h.id &&
    key.event == event && key.incumbent == old && key.actor == actor && key.successor == successor &&
    [FactStatus.established,.negated,.undetermined].all (fun state =>
      let facts := [(key,state)]
      ending.continues event old actor successor facts == state.not &&
      ending.continues old event actor successor facts == .undetermined &&
      ending.continues event old successor actor facts == .undetermined &&
      ending.continues event old actor old facts == .undetermined) &&
    ending.continues event old actor successor [({key with actorType := ⟨"wrong actor type"⟩},.established)] == .undetermined &&
    ending.continues event old actor successor [({key with successorType := ⟨"wrong successor type"⟩},.established)] == .undetermined &&
    ending.continues event old actor successor [(key,.established),(key,.negated)] == .undetermined

private def checkBounds66 (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article66.key `consecutiveTenure) e | return false
  let .ok frame := query s `consecutiveTenure.limitFrame | return false
  let .ok limit := frame.cursor.memberBound | return false
  let .ok n := query s `consecutiveTenure.maximum | return false
  let .ok u := query s `consecutiveTenure.termCount | return false
  let .ok chair := query s `consecutiveTenure.chair | return false
  let .ok vice := query s `consecutiveTenure.viceChair | return false
  let .ok chairRef := chair.cursor.resolve `offices.chairTerm | return false
  let .ok viceRef := vice.cursor.resolve `offices.viceChairTerm | return false
  if limit.kind != .prohibition || limit.participants != [⟨"cn.constitution.art65.chair"⟩,⟨"cn.constitution.art65.viceChair"⟩] ||
      limit.op != .gt || limit.limit.amount != 2 || limit.limit.scale != .count ||
      limit.limit.number.id != n.id || limit.limit.unit.id != u.id ||
      limit.predicate != ⟨"cn.constitution.art66.holding"⟩ || limit.modifier != ⟨"cn.constitution.art66.consecutive"⟩ ||
      chairRef.targetKey != StandingCommitteeComposition.article65.key `offices ||
      chairRef.targetKey != viceRef.targetKey || chairRef.origin.id == viceRef.origin.id then return false
  for office in limit.participants do
    let some need := limit.demand office "test.term" | return false
    let basis : Semantics.ComparisonConditions.Basis := ⟨office.key,"consecutive-terms"⟩
    let sample : Semantics.ComparisonConditions.QuantitySample := ⟨3,.count,basis,"test.term"⟩
    let facts := [(need,basis)]
    let test := limit.evaluate office "test.term"
    if !(decide (need.site = s.record.site) && need.occurrence == frame.id && need.participant == office &&
      need.predicate == limit.predicate && need.modifier == limit.modifier &&
      test sample facts == some .established && test {sample with amount := 2} facts == some .negated &&
      test {sample with amount := 0} facts == some .negated &&
      test sample [] == some .undetermined && test {sample with unit := .calendarYear} facts == some .undetermined &&
      test {sample with caseKey := "other.case"} facts == some .undetermined &&
      test {sample with basis := ⟨"other","nonconsecutive"⟩} facts == some .undetermined &&
      test sample [({need with participant := ⟨"other.office"⟩},basis)] == some .undetermined &&
      test sample [({need with predicate := ⟨"other.action"⟩},basis)] == some .undetermined &&
      test sample [({need with modifier := ⟨"nonconsecutive"⟩},basis)] == some .undetermined &&
      test sample [({need with caseKey := "other.case"},basis)] == some .undetermined &&
      test sample [(need,basis),(need,basis)] == some .undetermined &&
      (limit.evaluate ⟨"cn.constitution.art65.ordinaryMember"⟩ "test.term" sample facts).isNone &&
      (limit.evaluate ⟨"other.office"⟩ "test.term" sample facts).isNone) then return false
  return true

#guard supportedEditions.all checkMeasure66
#guard supportedEditions.all checkCompletion66
#guard supportedEditions.all checkBounds66

private def windows66 := articlePreparedWindows.windowIndex article66.domain.editions
#guard (do
  let db ← database.toOption
  let src ← (db.atEdition (article66.key `consecutiveTenure) .amended2018).toOption
  return !src.active (windows66.selectionAtLegalDay 20180310) && src.active (windows66.selectionAtLegalDay 20180311)).getD false


private def compareIdentity66 (field : Lean.Name) : Option ObjectId := do
  let db ← (CnLaw.Semantics.Constitution.History.registryFor [GeneralPrinciple.article2,article66]).toOption
  let s ← (db.atEdition (article66.key `duration) .amended2018).toOption
  let h ← (query s field).toOption
  h.cursor.objectId.toOption
private def originCongress66 : Option ObjectId := do
  let db ← (CnLaw.Semantics.Constitution.History.registryFor [GeneralPrinciple.article2]).toOption
  let s ← (db.atEdition (GeneralPrinciple.article2.key `powerOrgans) .amended2018).toOption
  let h ← (query s `powerOrgans.npc).toOption
  h.cursor.objectId.toOption
example : compareIdentity66 `duration.congress = originCongress66 := by decide +kernel
example : compareIdentity66 `duration.successorElector = originCongress66 := by decide +kernel
example : originCongress66 = some ⟨"cn-npc"⟩ := by decide +kernel

private def checkMutations66 (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let .ok s := db.atEdition (article66.key `duration) e | return false
  let .ok pr := query s `duration.outgoingCommittee | return false
  let .ok successor := query s `duration.electedBody | return false
  let oldRows := s.record.tree.rows
  let redirect := oldRows.zipIdx.map fun (row,i) =>
    if i == pr.id then {row with grammar := {row.grammar with references := row.grammar.references.map fun link =>
      match link with | .alias localKey _ view => .alias localKey `duration.electedBody view | _ => link}}
    else row
  let .ok source := db.atEdition (CongressTerm.article60.key `termLength) e | return false
  let .ok years := query source `termLength.years | return false
  let missingMeasure := source.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == years.id then {row with grammar := {row.grammar with dependency := some .nmod}}
    else row
  let .ok limits := db.atEdition (article66.key `consecutiveTenure) e | return false
  let .ok consecutive := query limits `consecutiveTenure.consecutive | return false
  let malformed := limits.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == consecutive.id then {row with grammar := {row.grammar with dependency := some .nmod}}
    else row
  let invalid := fun {k : ProvisionId} (sel : Selected db k) candidate =>
    candidate != sel.record.tree.rows && (prepare candidate).any (fun tree => tree.text == sel.record.tree.index.text) &&
    !validate sel sel.record.site candidate
  return invalid s redirect && invalid source missingMeasure && invalid limits malformed && successor.id != pr.id
#guard supportedEditions.all checkMutations66


-- The selected source is not a concatenated bag of independently supplied
-- readings. Duplicate registration and wrong editions cannot certify a term.
#guard (registryFor (articles ++ [CongressTerm.article60])).toOption.isNone
private def checkSourcePairs66 (requested supplied : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some req := articlePreparedWindows.referenceFor? requested | return false
  let some sup := articlePreparedWindows.referenceFor? supplied | return false
  let .ok a := select db (article66.key `duration) (.unique requested req) | return false
  let .ok b := select db (CongressTerm.article60.key `termLength) (.unique supplied sup) | return false
  return (select db (CongressTerm.article60.key `termLength) (.unique requested sup)).toOption.isSome == (requested == supplied) &&
    !validate a b.record.site a.record.tree.rows &&
    !validate b a.record.site b.record.tree.rows
#guard supportedEditions.all fun a => supportedEditions.all (checkSourcePairs66 a)

end CnLaw.Semantics.Constitution.Tests.DurationContract066
CNLAW-END-TESTS -/
