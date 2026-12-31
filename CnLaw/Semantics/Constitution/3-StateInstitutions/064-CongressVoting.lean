import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

/-!
# 全国人大修宪提议与表决

先核修宪提议，再分别核修宪议案与普通议案的表决门槛。人数均以全体代表为基数；
个案证据须对应本案，票数门槛不推导出席门槛、程序完备或生效。
-/
namespace CnLaw.Semantics.Constitution.CongressVoting

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel
open CnLaw.VotingThreshold

formalized_article article64
  retained_from .enacted1982
  where
  | S amendment source 64 "1"
    | NOUN .nsubj
      | NOUN .nmod
        | NOUN "宪法" =>
          use_term constitutionalSupremacy.constitutionTerm as constitution =>
            { explanation := "修改的对象为宪法。" }
        | PART "的", { explanation := "将修改的对象限定为宪法。" }
      | VERB "修改" =>
        model revision : ObjectId := ⟨"cn.constitution.art64.revision"⟩ =>
          { explanation := "引用第六十二条修改宪法的职权。修宪议案类别另用于核对提议和表决记录。" }
    | PUNCT "，"
    | VERB
      | VERB as proposalFrame
        | ADP .adjunction .obl
          | ADP "由",
            { explanation := "引出下方并列的两条提议路径，不把常委会当作通过机关。", value := .term amendment.committee }
          | NOUN .obl
            | PROPN "全国人民代表大会常务委员会" => use_term standing.npcscTerm as committee =>
                { explanation := "实际提出修宪提议的机关。" }
            | CCONJ "或者" .any, { explanation := "两条提议路径择一即可。" }
            | NOUN .conj
              | NOUN .nummod
                | NOUN
                  | NOUN .nmod
                    | NUM "五" => model proposalRatioDenominator : Nat := 5 => { explanation := "法定分母的实际数词。" }
                    | PART "分之" .case => model proposalRatioTokenRole : RatioTokenRole := .division
                  | NUM "一" => model proposalRatio : Nat := 1 => { explanation := "以全体全国人大代表为基数。" }
                  | ADV "以上" .advmod =>
                    model proposalComparator : ThresholdKind := .ge =>
                      { explanation := "包含恰好五分之一。" }
                | PART "的",
                  { explanation := "比例限制提议代表这一支，不限缩常委会路径。", value := .term amendment.proposalComparator }
              | NOUN
                | PROPN "全国人民代表大会" .nmod => use_term powerOrgans.npcTerm as deputyBody =>
                    { explanation := "全国人大本身；不等同常委会。" }
                | NOUN "代表" =>
                  use_term composition.deputyTerm as proposingDeputy =>
                    { explanation := "全国人大代表；人数由同案证据核定。" }
        | VERB "提议" =>
          model propose : ObjectId := ⟨"cn.constitution.art64.proposeAmendment"⟩ =>
            { explanation := "核同一修宪事项的实际提议，不等于已经通过。" }
      | PUNCT "，"
      | CCONJ "并", { explanation := "通过另有机关和票数要求；提议成立不是通过。", value := .term amendment.propose }
      | VERB .conj as adoptionFrame
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出通过机关。", value := .term amendment.congress }
          | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as congress =>
              { explanation := "全国人大本身；不等同常委会。" }
        | ADP .adjunction .advmod
          | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term amendment.voteComparator }
          | NOUN .obl
            | NOUN .nmod
              | NOUN
                | DET "全体" .det =>
                  model allDeputies : ScopeQuantifier := .universal =>
                    { explanation := "所有代表，不是到会代表或投票代表。" }
                | NOUN "代表" =>
                  use_term composition.deputyTerm as voteDeputy =>
                    { explanation := "全国人大代表；人数由同案证据核定。" }
              | PART "的", { explanation := "明确表决门槛的分母。" }
            | NOUN
              | NOUN .nummod
                | NOUN
                  | NOUN .nmod
                    | NUM "三" => model voteRatioDenominator : Nat := 3 => { explanation := "法定分母的实际数词。" }
                    | PART "分之" .case => model voteRatioTokenRole : RatioTokenRole := .division
                  | NUM "二" => model voteRatio : Nat := 2 => { explanation := "通过修宪的赞成比例。" }
                  | ADV "以上" .advmod =>
                    model voteComparator : ThresholdKind := .ge =>
                      { explanation := "恰好三分之二也达到门槛。" }
                | PART "的", { explanation := "三分之二以上限定多数。" }
              | NOUN "多数" => model majority : RatioTokenRole := .proportionHead => { explanation := "实际比例短语的名词中心，不提供独立门槛。" }
        | VERB "通过" =>
          model adopt : ObjectId := ⟨"cn.constitution.art64.adoptMotion"⟩ =>
            { explanation := "只核验本案的表决机关与赞成门槛。" }
    | PUNCT "。"
  | S ordinaryMotion source 64 "2"
    | NOUN .obj
      | NOUN "法律" =>
        use_term constitutionalSupremacy.nationalLawTerm as nationalLaw =>
          { explanation := "本款所说由全国人大表决的法律，不把行政法规并入此项。" }
      | CCONJ "和", { explanation := "两类事项各适用同一表决规则。", value := .term ordinaryMotion.adopt }
      | NOUN .conj
        | DET "其他",
          { explanation := "指本句法律之外的其他议案，不据此推定任何事项都是议案。", value := .term ordinaryMotion.otherBill }
        | NOUN "议案" =>
          model otherBill : ObjectId := ⟨"cn.constitution.art64.otherBill"⟩ =>
            { explanation := "议案类别由外部事实核定。" }
    | VERB as adoptionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出通过机关。", value := .term ordinaryMotion.congress }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as congress =>
            { explanation := "全国人大本身；不等同常委会。" }
      | ADP .adjunction .advmod
        | ADP "以", { explanation := "引出通过的赞成票门槛。", value := .term ordinaryMotion.threshold }
        | NOUN .obl
          | NOUN .nmod
            | NOUN
              | DET "全体" .det =>
                model allDeputies : ScopeQuantifier := .universal =>
                  { explanation := "所有代表，不是到会代表或投票代表。" }
              | NOUN "代表" =>
                use_term composition.deputyTerm as voteDeputy =>
                  { explanation := "全国人大代表；人数由同案证据核定。" }
            | PART "的", { explanation := "明确表决门槛的分母。" }
          | NUM "过半数" => model threshold := strictHalf => { explanation := "严格超过全体代表的一半。" }
      | VERB "通过" =>
        model adopt := amendment.adopt =>
          { explanation := "复用第一款的通过行为；本款适用不同事项与门槛。" }
    | PUNCT "。"
end CnLaw.Semantics.Constitution.CongressVoting

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Grant
import CnLaw.Kernel.Syntax.Reference.Competition.Selected
import CnLaw.Semantics.Constitutional.Organization.Authority
import CnLaw.Kernel.Syntax.Tree.Powers
import CnLaw.Semantics.Constitution.Editions
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«059-CongressComposition»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«064-CongressVoting»

open CnLaw.Semantics.Constitution.Tests.Sources

namespace CnLaw.Semantics.Constitution.Tests.VotingContract064
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel CnLaw.VotingThreshold
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.CongressVoting
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def articlesWithoutFirstSources := [CnLaw.Semantics.Constitution.GeneralPrinciple.article1,CnLaw.Semantics.Constitution.GeneralPrinciple.article2,CnLaw.Semantics.Constitution.RuleOfLaw.article5,CnLaw.Semantics.Constitution.CongressStatus.article57,CnLaw.Semantics.Constitution.CongressComposition.article59,CnLaw.Semantics.Constitution.StateInstitution.article62,CnLaw.Semantics.Constitution.CongressVoting.article64]
-- Both cited identities have their first registered source in the Preamble.
private def articles := Preamble.Paragraph05.preamble :: Preamble.Paragraph13.preamble ::
  articlesWithoutFirstSources
private def database := registryFor articles

private def exactFirstSources : Bool := (show Option Bool from do
  let e := Edition.amended2018
  let missingLaw ← (registryFor (Preamble.Paragraph05.preamble :: articlesWithoutFirstSources)).toOption
  let a ← (missingLaw.atEdition (article64.key `amendment) e).toOption
  let law ← (query a `amendment.constitution).toOption
  let relay ← (law.cursor.resolve `constitutionalSupremacy.constitutionTerm).toOption
  let .error .missingEvidence := relay.origin.resolve `constitutionStatus.constitutionTerm | none
  guard (law.cursor.objectId.toOption.isNone)
  let missingState ← (registryFor (Preamble.Paragraph13.preamble :: articlesWithoutFirstSources)).toOption
  let o ← (missingState.atEdition (GeneralPrinciple.article2.key `popularSovereignty) e).toOption
  let state ← (query o `popularSovereignty.state).toOption
  let relay ← (state.cursor.resolve `stateNature.prcTerm).toOption
  let .error .missingEvidence := relay.origin.resolve `paragraph5sentence1_1982.prcTerm | none
  guard (state.cursor.objectId.toOption.isNone)
  let db ← database.toOption
  let a ← (db.atEdition (article64.key `amendment) e).toOption
  let law ← (query a `amendment.constitution).toOption
  let relay ← (law.cursor.resolve `constitutionalSupremacy.constitutionTerm).toOption
  let source ← (relay.origin.resolve `constitutionStatus.constitutionTerm).toOption
  let first ← (db.atEdition (Preamble.Paragraph13.preamble.key `constitutionStatus) e).toOption
  let term ← (first.term `constitutionStatus.constitutionTerm).toOption
  guard (source.targetKey == Preamble.Paragraph13.preamble.key `constitutionStatus &&
    source.target.record.site == first.record.site && source.origin.id == term.origin.id &&
    source.target.ref == a.ref && source.origin.spelling == "宪法" &&
    law.cursor.objectId.toOption == some ⟨"cn.constitution.art5.constitution"⟩)
  let o ← (db.atEdition (GeneralPrinciple.article2.key `popularSovereignty) e).toOption
  let state ← (query o `popularSovereignty.state).toOption
  let relay ← (state.cursor.resolve `stateNature.prcTerm).toOption
  let source ← (relay.origin.resolve `paragraph5sentence1_1982.prcTerm).toOption
  let first ← (db.atEdition (Preamble.Paragraph05.preamble.key `paragraph5sentence1_1982) e).toOption
  let term ← (first.term `paragraph5sentence1_1982.prcTerm).toOption
  return source.targetKey == Preamble.Paragraph05.preamble.key `paragraph5sentence1_1982 &&
    source.target.record.site == first.record.site && source.origin.id == term.origin.id &&
    source.target.ref == o.ref && source.origin.spelling == "中华人民共和国" &&
    state.cursor.objectId.toOption == some ⟨"cn-prc"⟩).getD false

#guard exactFirstSources
private def checkSource : Bool :=
  (checkedSites [article64] article64 (fun site index =>
    (childSpellings index).any fun q =>
      if site.source.provision.paragraph == "1" then
        q.contains ["全国人民代表大会常务委员会","或者","五分之一以上的全国人民代表大会代表"] &&
        q.contains ["三分之","二","以上"] && q.contains ["全体","代表"] &&
        q.contains ["由全国人民代表大会","以全体代表的三分之二以上的多数","通过"] &&
        q.any fun level => level.contains "并" && level.contains "由全国人民代表大会以全体代表的三分之二以上的多数通过"
      else q.contains ["法律","和","其他议案"] && q.contains ["全体","代表"] &&
        q.contains ["由全国人民代表大会","以全体代表的过半数","通过"]
  )).any fun rows =>
    rows.length == 12 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    (rows.map (·.source.quotation)).eraseDups ==
      (CnLawNational.N.Constitution.S001.i_136.rules ++ CnLawNational.N.Constitution.S001.i_137.rules).map (·.quote)
#guard checkSource

private def checkThresholds (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok first := select db (article64.key `amendment) (.unique e ref) | return false
  let .ok second := select db (article64.key `ordinaryMotion) (.unique e ref) | return false
  let .ok propose := query first `amendment.proposalFrame | return false
  let .ok adopt := query first `amendment.adoptionFrame | return false
  let .ok ordinary := query second `ordinaryMotion.adoptionFrame | return false
  let .ok p := propose.cursor.threshold | return false
  let .ok a := adopt.cursor.vote | return false
  let .ok o := ordinary.cursor.vote | return false
  let .ok committee := query first `amendment.committee | return false
  let .ok congress := query first `amendment.congress | return false
  let .ok normalCongress := query second `ordinaryMotion.congress | return false
  let .ok proposer := query first `amendment.proposingDeputy | return false
  let .ok voter := query first `amendment.voteDeputy | return false
  let .ok normalVoter := query second `ordinaryMotion.voteDeputy | return false
  let .ok constitution := query first `amendment.constitution | return false
  let .ok revision := query first `amendment.revision | return false
  let .ok committeeRef := committee.cursor.resolve `standing.npcscTerm | return false
  let .ok congressRef := congress.cursor.resolve `powerOrgans.npcTerm | return false
  let .ok ordinaryRef := normalCongress.cursor.resolve `powerOrgans.npcTerm | return false
  let .ok proposingRef := proposer.cursor.resolve `composition.deputyTerm | return false
  let .ok votingRef := voter.cursor.resolve `composition.deputyTerm | return false
  let .ok ordinaryVotingRef := normalVoter.cursor.resolve `composition.deputyTerm | return false
  let .ok constitutionRef := constitution.cursor.resolve `constitutionalSupremacy.constitutionTerm | return false
  let .ok grant := select db (CnLaw.Semantics.Constitution.StateInstitution.article62.key `powers) (.unique e ref) | return false
  let .ok items := query grant `powers.items | return false
  let .ok power := items.cursor.powerItem (.sentence "1" 1 [1]) | return false
  let .ok amendment := power.action `powers.amendment | return false
  let .error _ := power.action `powers.oversight | return false
  let expectedLaw := some ⟨"cn.constitution.art5.constitution"⟩
  if p.value != ⟨1,5,.ge⟩ || a.threshold.value != ⟨2,3,.ge⟩ || o.threshold.value != strictHalf then return false
  if a.population != .whole || o.population != .whole then return false
  let counts : List (Nat × Nat × FactStatus) := [(1,5,.established),(1,6,.negated),(2,10,.established),(1,10,.negated)]
  let votes : List (Nat × Nat × FactStatus) := [(8,12,.established),(7,12,.negated),(12,12,.established)]
  let ordinaryVotes : List (Nat × Nat × FactStatus) := [(6,12,.negated),(7,12,.established)]
  let .ok unknown := p.evaluate none (some 100) | return false
  let .error _ := p.evaluate (some 0) (some 0) | return false
  let .error _ := p.evaluate (some 11) (some 10) | return false
  let .error _ := a.evaluate {total:=12,present:=12,yes:=13} | return false
  let .error _ := o.evaluate {total:=12,present:=12,yes:=13} | return false
  let some root := Cursor.at? first (first.record.tree.index.nodes.size-1) | return false
  let .error .conflict := root.threshold | return false
  return counts.all (fun (yes,total,value) => (p.evaluate (some yes) (some total)).toOption == some value) &&
    votes.all (fun (yes,total,value) => (a.evaluate {total:=total,present:=total,yes:=yes}).toOption == some value) &&
    ordinaryVotes.all (fun (yes,total,value) => (o.evaluate {total:=total,present:=total,yes:=yes}).toOption == some value) &&
    unknown == .undetermined &&
    p.operands.length == 4 && a.threshold.operands.length == 4 && o.threshold.operands.length == 1 &&
    p.phrase.node.stop ≤ a.threshold.phrase.node.first &&
    committeeRef.origin.objectReference.toOption == some (.object ⟨"cn-npcsc"⟩) &&
    congressRef.origin.objectReference.toOption == some (.object ⟨"cn-npc"⟩) &&
    ordinaryRef.targetKey == congressRef.targetKey && ordinaryRef.target.ref == ref &&
    proposingRef.targetKey == votingRef.targetKey && votingRef.targetKey == ordinaryVotingRef.targetKey &&
    proposingRef.origin.identity == some ⟨"cn.constitution.art59.deputy"⟩ &&
    constitutionRef.origin.identity == expectedLaw && constitutionRef.target.ref == ref &&
    revision.cursor.identity == some ⟨"cn.constitution.art64.revision"⟩ &&
    revision.id < propose.id && revision.id < adopt.id &&
    amendment.action.identity == some ⟨"cn.action.amendConstitution"⟩
#guard supportedEditions.all checkThresholds

private def motion64 : ObjectId := ⟨"matter-a"⟩
private def another64 : ObjectId := ⟨"matter-b"⟩
private def congress64 : ObjectId := ⟨"cn-npc"⟩
private def committee64 : ObjectId := ⟨"cn-npcsc"⟩
private def revision64 : ObjectId := ⟨"cn.constitution.art64.revision"⟩
private def proposeId : ObjectId := ⟨"cn.constitution.art64.proposeAmendment"⟩
private def adoptId : ObjectId := ⟨"cn.constitution.art64.adoptMotion"⟩

private def checkCollective (e : Edition) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok first := select db (article64.key `amendment) (.unique e ref) | return false
  let .ok second := select db (article64.key `ordinaryMotion) (.unique e ref) | return false
  let .ok pHit := query first `amendment.proposalFrame | return false
  let .ok aHit := query first `amendment.adoptionFrame | return false
  let .ok oHit := query second `ordinaryMotion.adoptionFrame | return false
  let .ok p := pHit.cursor.collective | return false
  let .ok a := aHit.cursor.collective | return false
  let .ok o := oHit.cursor.collective | return false
  let some pKey := p.demand motion64 revision64 | return false
  let some institution := p.institutionalDemand motion64 revision64 | return false
  let some aKey := a.demand motion64 revision64 | return false
  let .ok strictP := p.withBoundary `amendment.proposalComparator .gt | return false
  let .ok strictA := a.withBoundary `amendment.voteComparator .gt | return false
  let .error _ := p.withBoundary `amendment.voteComparator .gt | return false
  let .error _ := a.withBoundary `amendment.proposalComparator .gt | return false
  let ballot := fun (key : DecisionKey) count total =>
    ({counts := [(key,count,total)]} : DecisionEvidence)
  let proposal := fun (rule : Collective first) official record =>
    let evidence : DecisionEvidence :=
      {institutional := [(institution,official)],
       counts := record.map (fun (count,total) => [(pKey,count,total)]) |>.getD []}
    rule.evaluate motion64 none proposeId revision64 evidence
  let vote := fun (rule : Collective first) actor record =>
    let evidence : DecisionEvidence := {counts := (record.map fun (x,y) => [(aKey,x,y)]).getD []}
    rule.evaluate motion64 (some actor) adoptId revision64 evidence
  let standard := pKey.site == first.record.site && aKey.site == first.record.site &&
    pKey.occurrence != aKey.occurrence && p.subject.id == a.subject.id &&
    pKey.actor == congress64 && pKey.member == some ⟨"cn.constitution.art59.deputy"⟩ &&
    pKey.owner == some ⟨"cn.constitution.art5.constitution"⟩ &&
    pKey.population.isNone && institution.actor == committee64 && institution.member.isNone &&
    aKey.actor == congress64 && aKey.member == pKey.member && aKey.population == some .whole &&
    aKey.target == revision64 && pKey.target == revision64 && aKey.action == adoptId && pKey.action == proposeId
  let wrongKeys := [
      {pKey with matter := another64}, {pKey with actor := committee64},
      {pKey with action := adoptId}, {pKey with target := ⟨"other"⟩},
      {pKey with owner := none}, {pKey with member := none}, {pKey with population := some .whole},
      {pKey with occurrence := aKey.occurrence}]
  let wrongCounts := wrongKeys.all fun key =>
    p.evaluate motion64 none proposeId revision64 {institutional := [(institution,.negated)], counts := [(key,2,10)]} == .undetermined
  let wrongInstitutions := [
      {institution with matter := another64}, {institution with actor := congress64},
      {institution with action := adoptId}, {institution with owner := none}]
  let wrongOfficial := wrongInstitutions.all fun key =>
    p.evaluate motion64 none proposeId revision64 {institutional := [(key,.established)],counts := [(pKey,1,10)]} == .undetermined
  let cases := [none,some (0,0),some (11,10)].all fun record =>
    proposal p .negated record == .undetermined && proposal p .established record == .established
  let ordinary := [ObjectId.mk "cn.constitution.art5.nationalLaw",⟨"cn.constitution.art64.otherBill"⟩].all fun target =>
    match o.demand motion64 target with
    | none => false
    | some key =>
      key.site == second.record.site && key.population == some .whole &&
      key.actor == congress64 && key.member == pKey.member &&
      o.evaluate motion64 (some congress64) adoptId target (ballot key 6 12) == .negated &&
      o.evaluate motion64 (some congress64) adoptId target (ballot key 7 12) == .established &&
      o.evaluate motion64 (some congress64) adoptId target (ballot key 13 12) == .undetermined &&
      o.evaluate motion64 (some congress64) adoptId target {} == .undetermined
  return standard && wrongCounts && wrongOfficial && cases && ordinary &&
    proposal p .established none == .established &&
    proposal p .negated (some (2,10)) == .established &&
    proposal p .negated (some (1,10)) == .negated &&
    proposal strictP .negated (some (1,5)) == .negated &&
    proposal strictP .negated (some (2,3)) == .established &&
    vote a congress64 (some (7,12)) == .negated &&
    vote a congress64 (some (8,12)) == .established &&
    vote a congress64 (some (12,12)) == .established &&
    vote a congress64 none == .undetermined &&
    vote a congress64 (some (0,0)) == .undetermined &&
    vote a congress64 (some (13,12)) == .undetermined &&
    vote a committee64 (some (12,12)) == .negated &&
    a.evaluate motion64 (some congress64) adoptId revision64 (ballot {aKey with matter := another64} 8 12) == .undetermined &&
    vote a congress64 (some (2,3)) == .established &&
    vote strictA congress64 (some (2,3)) == .negated &&
    vote strictA congress64 (some (3,4)) == .established &&
    (o.demand motion64 revision64).isNone

#guard supportedEditions.all checkCollective


private def windows := articlePreparedWindows.windowIndex article64.domain.editions
private def lookup := windows.selectionAtLegalDay
private abbrev Act64 := Occurrence Nat Unit ObjectId Nat ObjectId
private def act64 (key day : Nat) (body action : ObjectId) : Act64 :=
  ⟨key, fun _ => some body, action, (· = day)⟩
private def evaluateProposal64 (event : Act64) (day : Nat) (matter : ObjectId) : FactStatus := Id.run do
  let .ok db := database | return .undetermined
  let some ref := articlePreparedWindows.referenceFor? .amended2018 | return .undetermined
  let .ok s := select db (article64.key `amendment) (.unique .amended2018 ref) | return .undetermined
  let .ok frame := query s `amendment.proposalFrame | return .undetermined
  let .ok rule := frame.cursor.collective | return .undetermined
  if !s.active (lookup day) then return .undetermined
  if event.action != proposeId || event.participants () != some committee64 then return .negated
  let some key := rule.institutionalDemand motion64 revision64 | return .undetermined
  return rule.evaluate matter (event.participants ()) event.action revision64
    {institutional := [(key,.established)]}

private def checkAdoption64 (event : Act64) (day : Nat) (matter : ObjectId)
    (count : Option (Nat × Nat)) (proof : FactStatus) : Option FactStatus := do
  let db ← database.toOption
  let ref ← articlePreparedWindows.referenceFor? .amended2018
  let s ← (select db (article64.key `amendment) (.unique .amended2018 ref)).toOption
  let origin ← (select db (CnLaw.Semantics.Constitution.GeneralPrinciple.article2.key `popularSovereignty) (.unique .amended2018 ref)).toOption
  let power ← (select db (CnLaw.Semantics.Constitution.StateInstitution.article62.key `powers) (.unique .amended2018 ref)).toOption
  let order ← (query origin `popularSovereignty.state).toOption
  let holder ← (query origin `popularSovereignty.holder).toOption
  let items ← (query power `powers.items).toOption
  let grant ← (items.cursor.simpleGrant ⟨"cn.action.amendConstitution"⟩ ⟨"cn.constitution.art5.constitution"⟩).toOption
  let chain ← (grant.directPowerAt order.cursor holder.cursor lookup day
    (fun _ (request : ObjectId) => FactStatus.ofBool (request == motion64))).toOption
  let orderId ← order.cursor.objectId.toOption
  let frame ← (query s `amendment.adoptionFrame).toOption
  let rule ← frame.cursor.collective.toOption
  let key ← rule.demand motion64 revision64
  let evidence : DecisionEvidence := {counts := (count.map fun (yes,total) => [(key,yes,total)]).getD []}
  let applicable := fun (source : LawSource.SourceText) (t : Nat) =>
    FactStatus.ofBool ((source == origin.record.site.source && origin.active (lookup t)) ||
      (source == power.record.site.source && power.active (lookup t)))
  rule.authorizedAt chain orderId lookup applicable ()
    (fun ev _ _ => if ev.id == 2 then proof else .undetermined) event day matter revision64 evidence

private def checkGrant (e : Edition) (day : Nat) : Bool := Id.run do
  let .ok db := database | return false
  let some ref := articlePreparedWindows.referenceFor? e | return false
  let .ok origin := select db (CnLaw.Semantics.Constitution.GeneralPrinciple.article2.key `popularSovereignty) (.unique e ref) | return false
  let .ok power := select db (CnLaw.Semantics.Constitution.StateInstitution.article62.key `powers) (.unique e ref) | return false
  let .ok order := query origin `popularSovereignty.state | return false
  let .ok holder := query origin `popularSovereignty.holder | return false
  let .ok list := query power `powers.items | return false
  let .ok grant := list.cursor.simpleGrant ⟨"cn.action.amendConstitution"⟩ ⟨"cn.constitution.art5.constitution"⟩ | return false
  let .ok _chain := grant.directPowerAt order.cursor holder.cursor lookup day (fun _ (_ : ObjectId) => .established) | return false
  let .error _ := grant.directPowerAt order.cursor holder.cursor lookup (day-1) (fun _ (_ : ObjectId) => .established) | return false
  let .error _ := list.cursor.simpleGrant ⟨"cn.action.amendConstitution"⟩ motion64 | return false
  return grant.actor == congress64 && grant.action == ⟨"cn.action.amendConstitution"⟩ &&
    grant.item.item.node.row.grammar.address == some (.sentence "1" 1 [1])

#guard [(Edition.enacted1982,19821204),(.amended1988,19880412),(.amended1993,19930329),
    (.amended1999,19990315),(.amended2004,20040314),(.amended2018,20180311)].all
    (fun (edition,day) => checkGrant edition day)
#guard
  let vote := act64 2 20180312 congress64 adoptId
  let assess := fun event => checkAdoption64 event 20180312 motion64
  let enough := some (8,12)
  assess vote enough .established == some .established &&
    assess vote (some (7,12)) .established == some .negated &&
    assess vote none .established == some .undetermined &&
    assess vote enough .undetermined == some .undetermined &&
    assess { vote with id := 3 } enough .established == some .undetermined &&
    assess { vote with participants := fun _ => some committee64 } enough .established == some .negated &&
    assess { vote with action := proposeId } enough .established == some .negated &&
    checkAdoption64 vote 20180312 another64 enough .established == some .negated &&
    (checkAdoption64 vote 20180310 motion64 enough .established).isNone

private def propose64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  evaluateProposal64 event day matter
private def adopt64 (event : Act64) (day : Nat) (matter : ObjectId) :=
  (checkAdoption64 event day matter (some (8,12)) .established).getD .undetermined
private def first64 := act64 1 20180311 committee64 proposeId
private def second64 := act64 2 20180312 congress64 adoptId
#guard propose64 first64 20180311 motion64 == .established &&
  propose64 first64 20180310 motion64 == .undetermined &&
  propose64 first64 20180311 another64 == .undetermined &&
  adopt64 second64 20180312 motion64 == .established

open CnLaw.EffectVerification
-- The evidence above checks the step results. These structural implications
-- hold independently of their computation and of any later commencement rule.
example : ¬ Performed [propose64, adopt64] motion64 [second64, first64] := by
  intro h
  have bad := (List.pairwise_cons.mp h.1.2.2).1 first64 (by simp) 20180312 20180311 rfl rfl
  exact (by decide : ¬ (20180312 : Nat) < 20180311) bad

example : ¬ Performed [propose64, adopt64] motion64 [second64] :=
  fun h => (by decide : (2 : Nat) ≠ 1) h.2.2.1

example : ¬ EffectiveAt [propose64, adopt64] (fun _ _ => .undetermined) motion64
    [first64, second64] 20180313 :=
  fun h => (by decide : FactStatus.undetermined ≠ .established) h.2.2

example (propose64 adopt64 : Act64 → Nat → ObjectId → FactStatus)
    (proposal : propose64 first64 20180311 motion64 = .established)
    (approval : adopt64 second64 20180312 motion64 = .established) :
    Performed [propose64, adopt64] motion64 [first64, second64] := by
  refine ⟨?_, by decide, rfl, ?_⟩
  · simp [Occurrence.inSequence, Occurrence.strictlyBefore, first64, second64, act64]
  · intro pair member t occurs
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; exact proposal
    · change t = 20180312 at occurs
      subst t; exact approval

-- Same completed procedure and query instant, different publication evidence.
-- These are schematic events, not a chronology of any historical vote.
private def commencement64 (publication : Option ObjectId) (matter : ObjectId) (_ : Nat) :=
  match publication with
  | none => FactStatus.undetermined
  | some cited => FactStatus.ofBool (cited == matter)

example (done : Performed [propose64, adopt64] motion64 [first64, second64]) :
    EffectiveAt [propose64, adopt64] (commencement64 (some motion64)) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 none) motion64 [first64, second64] 20180313 ∧
    ¬ EffectiveAt [propose64, adopt64] (commencement64 (some another64)) motion64 [first64, second64] 20180313 := by
  refine ⟨⟨done, ?_, rfl⟩, fun h => ?_, fun h => ?_⟩
  · intro event member t occurs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · change t = 20180311 at occurs
      subst t; decide
    · change t = 20180312 at occurs
      subst t; decide
  · exact (by decide : FactStatus.undetermined ≠ .established) h.2.2
  · exact (by decide : FactStatus.negated ≠ .established) h.2.2

-- A date alone cannot establish strict order between two same-day acts.
example (a b : Act64) (day : Nat) (ha : a.occursAt day) (hb : b.occursAt day) :
    ¬ Occurrence.strictlyBefore a b :=
  fun earlier => Nat.lt_irrefl day (earlier day day ha hb)


-- The selected numeric data requires only this provision, not the cross-law registry.
-- Source and edition selection remain the same production functions.
private def selectedRatio64 (owner field : Lean.Name) : Option RatioThreshold := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article64]).toOption
  let s ← (db.atEdition (article64.key owner) .amended2018).toOption
  let h ← (query s (owner ++ field)).toOption
  let v ← h.cursor.threshold.toOption
  return v.value

#guard selectedRatio64 `amendment `proposalFrame == some (⟨1,5,.ge⟩ : RatioThreshold)
private theorem proposalThreshold64_eq :
    selectedRatio64 `amendment `proposalFrame = some (⟨1,5,.ge⟩ : RatioThreshold) := by decide +kernel
private theorem approvalThreshold64_eq :
    selectedRatio64 `amendment `adoptionFrame = some atLeastTwoThirds := by decide +kernel
private theorem ordinaryThreshold64_eq :
    selectedRatio64 `ordinaryMotion `adoptionFrame = some strictHalf := by decide +kernel
example : selectedRatio64 `ordinaryMotion `proposalFrame = none := by decide +kernel
example : (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article64, article64]).toOption.isNone := by decide +kernel
example : article64.key `amendment ≠ article64.key `ordinaryMotion := by decide +kernel

example (signed total : Nat) :
    (selectedRatio64 `amendment `proposalFrame).map (fun t => t.meets signed total) =
      some (decide (total ≤ 5 * signed)) := by
  rw [proposalThreshold64_eq]
  simp [RatioThreshold.meets]
example (yes total : Nat) :
    (selectedRatio64 `amendment `adoptionFrame).map (fun t => t.meets yes total) =
      some (decide (2 * total ≤ 3 * yes)) := by
  rw [approvalThreshold64_eq]
  simp [RatioThreshold.meets, atLeastTwoThirds]
example (yes total : Nat) :
    (selectedRatio64 `ordinaryMotion `adoptionFrame).map (fun t => t.meets yes total) =
      some (decide (total < 2 * yes)) := by
  rw [ordinaryThreshold64_eq]
  simp [RatioThreshold.meets, strictHalf]

private def pointVotes64 (day : Nat) (count : Option (Nat × Nat))
    (boundary : Option Lean.Name) : Option (FactStatus × FactStatus) := do
  let db ← database.toOption
  let ref ← articlePreparedWindows.referenceFor? .amended2018
  let chosen ← (select db (article64.key `amendment) (.unique .amended2018 ref)).toOption
  guard (chosen.active (lookup day))
  let p ← (query chosen `amendment.proposalFrame).toOption
  let a ← (query chosen `amendment.adoptionFrame).toOption
  let p ← p.cursor.collective.toOption
  let a ← a.cursor.collective.toOption
  let p ← if boundary == some `amendment.proposalComparator then
    (p.withBoundary `amendment.proposalComparator .gt).toOption else some p
  let a ← if boundary == some `amendment.voteComparator then
    (a.withBoundary `amendment.voteComparator .gt).toOption else some a
  guard (boundary.isNone || boundary == some `amendment.proposalComparator || boundary == some `amendment.voteComparator)
  let pKey ← p.demand motion64 revision64
  let aKey ← a.demand motion64 revision64
  let e := fun key : DecisionKey => { counts := (count.map (fun (yes,total) => [(key,yes,total)])).getD [] : DecisionEvidence }
  return (p.evaluate motion64 (some congress64) proposeId revision64 (e pKey),
    a.evaluate motion64 (some congress64) adoptId revision64 (e aKey))

#guard pointVotes64 20180311 (some (1,5)) (some `amendment.proposalComparator) == some (.negated,.negated) &&
  pointVotes64 20180311 (some (2,3)) (some `amendment.proposalComparator) == some (.established,.established) &&
  pointVotes64 20180311 (some (2,3)) (some `amendment.voteComparator) == some (.established,.negated) &&
  pointVotes64 20180311 (some (1,5)) (some `amendment.voteComparator) == some (.established,.negated) &&
  pointVotes64 20180311 (some (3,4)) (some `amendment.voteComparator) == some (.established,.established) &&
  (pointVotes64 20180310 (some (2,3)) (some `amendment.voteComparator)).isNone &&
  pointVotes64 20180311 none (some `amendment.voteComparator) == some (.undetermined,.undetermined) &&
  pointVotes64 20180311 (some (2,3)) none == some (.established,.established) &&
  (pointVotes64 20180311 (some (2,3)) (some `ordinaryMotion.threshold)).isNone

end CnLaw.Semantics.Constitution.Tests.VotingContract064
CNLAW-END-TESTS -/
