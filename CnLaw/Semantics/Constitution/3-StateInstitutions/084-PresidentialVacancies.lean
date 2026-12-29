import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«079-PresidentialElection»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«065-StandingCommitteeComposition»

/-!
# 主席、副主席缺位及补选前代理

主席单缺、副主席单缺及两职同时缺位分别核验。共同缺位下的补选机关和暂时代理职务不同。
-/

namespace CnLaw.Semantics.Constitution.PresidentialVacancies
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PresidentialElection (election)
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)

formalized_article article84
  retained_from .enacted1982
  where
  | S succession source 84 "1"
    -- AI 层级原文：句子｜中华人民共和国主席缺位的时候，由副主席继任主席的职位。
    | NOUN .adjunction .advmod
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as vacantOfficeState =>
              { explanation := "限定中华人民共和国。" }
          | NOUN "主席" => model vacantOffice := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "缺位" => model vacancy : ObjectId := ⟨"cn.constitution.art84.vacancy"⟩ =>
            { explanation := "核相应职务缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "限于实际缺位时。" }
    | PUNCT "，"
    | VERB as successionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出实际行为承担者。" }
        | NOUN "副主席" .obl => model successor := election.electVicePresident =>
            { explanation := "沿用第七十九条的国家职务。" }
      | VERB "继任" => model succeed : ObjectId := ⟨"cn.constitution.art84.succeed"⟩ =>
          { explanation := "副主席依缺位规则继任主席。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "主席" => model target := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
          | PART "的" .case
        | NOUN "职位" => model position : ObjectId := ⟨"cn.constitution.art84.position"⟩ =>
            { explanation := "职位与具体持有人分开。" }
    | PUNCT "。"

  | S electVice source 84 "2"
    -- AI 层级原文：句子｜中华人民共和国副主席缺位的时候，由全国人民代表大会补选。
    | NOUN .adjunction .advmod
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as vacantOfficeState =>
              { explanation := "限定中华人民共和国。" }
          | NOUN "副主席" => model vacantOffice := election.electVicePresident =>
              { explanation := "沿用第七十九条的国家职务。" }
        | VERB "缺位" => model vacancy := succession.vacancy =>
            { explanation := "本句核相应职务缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "限于实际缺位时。" }
    | PUNCT "，"
    | VERB as electionFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "引出实际行为承担者。" }
        | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector =>
            { explanation := "沿用第二条的全国人民代表大会。" }
      | VERB "补选" => model byElection : ObjectId := ⟨"cn.constitution.art84.byElection"⟩ =>
          { explanation := "本款为副主席缺位的补选。" }
    | PUNCT "。"

  | S jointVacancy source 84 "3"
    -- AI 层级原文：句子｜中华人民共和国主席、副主席都缺位的时候，由全国人民代表大会补选；在补选以前，由全国人民代表大会常务委员会委员长暂时代理主席职位。
    | NOUN .adjunction .advmod
      , { description := "实际共同缺位条件分别适用于补选和补选前代理。", adjunctDistribution := .distributive }
      | VERB .adjunction .acl
        | NOUN .nsubj
          | PROPN .adjunction .nmod
            , { description := "国家分别限定两个职位。", adjunctDistribution := .distributive }
            | PROPN "中华人民共和国" => use_term stateNature.prcTerm as vacantOfficesState =>
                { explanation := "限定中华人民共和国。" }
          | NOUN
            | NOUN "主席" => model vacantOfficesPresident := election.electPresident =>
                { explanation := "沿用第七十九条的国家职务。" }
            | PUNCT "、"
            | NOUN "副主席" .conj => model vacantOfficesVice := election.electVicePresident =>
                { explanation := "沿用第七十九条的国家职务。" }
        | ADV "都" .advmod => model allVacant : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "同一事件两职均须缺位。" }
        | VERB "缺位" => model vacancy := succession.vacancy =>
            { explanation := "同一事件中两职均缺位。" }
        | PART "的" .mark
      | NOUN "时候" => model vacancyTime : PredicativeNominalContent := .duringEvent =>
          { explanation := "条件支配补选与补选前临时代理。" }
    | PUNCT "，"
    | VERB as jointFrames
      | VERB
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出实际行为承担者。" }
          | PROPN "全国人民代表大会" .obl => use_term powerOrgans.npcTerm as elector =>
              { explanation := "沿用第二条的全国人民代表大会。" }
        | VERB "补选" => model byElection := electVice.byElection =>
            { explanation := "本款补选两职。" }
      | PUNCT "；"
      | VERB .conj
        | ADP .adjunction .advmod
          | ADP "在", { explanation := "引出实际时间范围。" }
          | VERB "补选" => model pendingElection := jointVacancy.byElection =>
              { explanation := "回指本次两职补选；实际是否已经补选仍另行取证。" }
          | ADP "以前" .case => model pending : PredicativeNominalContent := .beforeEvent =>
              { explanation := "后置时间界标，仅限本次补选以前。" }
        | PUNCT "，"
        | ADP .adjunction .obl
          | ADP "由", { explanation := "引出实际行为承担者。" }
          | NOUN .obl
            | PROPN "全国人民代表大会常务委员会" .nmod => use_term standing.npcscTerm as committee =>
                { explanation := "沿用第五十七条的全国人大常委会。" }
            | NOUN "委员长" => use_term offices.chairTerm as chair =>
                { explanation := "沿用第六十五条的委员长职务。" }
        | ADV "暂时" .advmod => model temporary : ObjectId := ⟨"cn.constitution.art84.temporary"⟩ =>
            { explanation := "只规定过渡代理。" }
        | VERB "代理" => model act : ObjectId := ⟨"cn.constitution.art84.act"⟩ =>
            { explanation := "暂时代理不同于继任。" }
        | NOUN .obj
          | NOUN "主席" .nmod => model actingOffice := election.electPresident =>
              { explanation := "沿用第七十九条的国家职务。" }
          | NOUN "职位" => model position := succession.position =>
              { explanation := "代理主席职位。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.PresidentialVacancies

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«084-PresidentialVacancies»
import CnLawNational.N.Constitution.S001.Part002
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.PresidentialVacancies
open CnLaw.Semantics.Constitution.GeneralPrinciple (powerOrgans)
open CnLaw.Semantics.Constitution.CongressStatus (standing)

private def rows := article84.reviewProjection.get.sentences
private def reference := CnLawNational.N.Constitution.S001.i_172.rules ++ CnLawNational.N.Constitution.S001.i_173.rules ++ CnLawNational.N.Constitution.S001.i_174.rules
#guard rows.length == 18 && (rows.map (·.source.provision.edition)).eraseDups.length == 6
#guard ((rows.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)) ==
  (reference.take 3).map (·.quote)
#guard reference.map (·.kind) == [.procedure, .procedure, .procedure, .procedure]
private def states : List FactStatus := [.established, .negated, .undetermined]

open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StandingCommitteeComposition (offices)
private def event : ObjectId := ⟨"joint-case"⟩
private def source84? (edition : Edition) (paragraph : String) : Option NativeSentenceSource := do
  let [source] := (article84.nativeSourcesAt edition).filter (·.reading.source.provision.paragraph == paragraph) | none
  return source

private def vacancyMembers84? (source : NativeSentenceSource) (frame : SourcePredicateFrame) :
    Option (List ObjectId) := do
  let premises ← source.tree.temporalNominalPremises? frame
  let [actual] := premises.filter (fun p => p.source.value == .duringEvent) | none
  let [event] := actual.contents | none
  guard (event.predicate == some succession.vacancy)
  event.membersAt? .nsubj

private def jointMembers84? (edition : Edition) : Option (List ObjectId) := do
  let some source := source84? edition "3" | none
  let frame ← source.nativeFrameFor? ``jointVacancy.byElection
  vacancyMembers84? source frame

private def exclusiveVacancy84 (edition : Edition) (paragraph : String) (key : Lean.Name)
    (vacancyCase : ObjectId) (vacant : ObjectId → ObjectId → FactStatus)
    (choose : SourcePredicateFrame → Bool) : FactStatus := Id.run do
  let some source := source84? edition paragraph | return .undetermined
  let some frame := source.nativeFrameFor? key | return .undetermined
  let some selected := vacancyMembers84? source frame | return .undetermined
  let some joint := jointMembers84? edition | return .undetermined
  -- The independently stated joint-vacancy branch excludes the remaining
  -- offices from the single-vacancy case. No opposition is inferred from
  -- word order or a single negated event.
  unless !selected.isEmpty && selected.all joint.contains do return .undetermined
  let others := joint.filter (fun office => !selected.contains office)
  return FactStatus.all ([.ofBool (choose frame)] ++ selected.map (vacant vacancyCase) ++
    others.map (fun office => (vacant vacancyCase office).not))

private def successionAt84 (holder vacancyCase : ObjectId)
    (vacant : ObjectId → ObjectId → FactStatus) : FactStatus :=
  exclusiveVacancy84 .amended2018 "1" ``succession.succeed vacancyCase vacant
    (fun frame => frame.membersAt? .obl == some [holder])

private def electionAt84 (actor : ObjectRef) (vacancyCase : ObjectId)
    (vacant : ObjectId → ObjectId → FactStatus) : FactStatus :=
  exclusiveVacancy84 .amended2018 "2" ``electVice.byElection vacancyCase vacant
    (fun frame => frame.singleBindingAt? .obl |>.bind SourceBinding.reference? == some actor)

private def jointElectionAt84 (vacancyCase : ObjectId) (actor : ObjectRef)
    (vacant : ObjectId → ObjectId → FactStatus) : FactStatus :=
  exclusiveVacancy84 .amended2018 "3" ``jointVacancy.byElection vacancyCase vacant
    (fun frame => frame.singleBindingAt? .obl |>.bind SourceBinding.reference? == some actor)

private def actingAt84 (vacancyCase : ObjectId) (organ : ObjectRef) (role office : ObjectId)
    (vacant : ObjectId → ObjectId → FactStatus)
    (pending : ObjectId → ObjectRef → ObjectId → PredicativeNominalContent → FactStatus) : FactStatus := Id.run do
  let some source := source84? .amended2018 "3" | return .undetermined
  let some acting := source.nativeFrameFor? ``jointVacancy.act | return .undetermined
  let some elections := source.nativeFrameFor? ``jointVacancy.byElection | return .undetermined
  let some members := vacancyMembers84? source acting | return .undetermined
  unless vacancyMembers84? source elections == some members do return .undetermined
  let some premises := source.tree.temporalNominalPremises? acting | return .undetermined
  let [before] := premises.filter (fun p => p.source.value == .beforeEvent) | return .undetermined
  let [completion] := before.contents | return .undetermined
  let some act := completion.predicate | return .undetermined
  unless elections.predicate == some act do return .undetermined
  let some elector := elections.singleBindingAt? .obl |>.bind SourceBinding.reference? | return .undetermined
  let some actor := acting.argumentAt? .obl | return .undetermined
  let [chair] := actor.nominalStructure | return .undetermined
  let some authority := (chair.ownerAlong? [.nmod]).bind SourceBinding.reference? | return .undetermined
  let some title := chair.headBinding.bind (·.value) | return .undetermined
  let some object := acting.argumentAt? .obj | return .undetermined
  let [position] := object.nominalStructure | return .undetermined
  let some target := (position.ownerAlong? [.nmod]).bind (·.value) | return .undetermined
  return FactStatus.all [.ofBool (organ == authority && role == title && office == target),
    FactStatus.all (members.map (vacant vacancyCase)),pending vacancyCase elector act before.source.value]

#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  jointMembers84? edition == some [jointVacancy.vacantOfficesPresident,jointVacancy.vacantOfficesVice] &&
  (source84? edition "1").any (fun source =>
    (source.nativeFrameFor? ``succession.succeed).any fun frame =>
      vacancyMembers84? source frame == some [succession.vacantOffice] &&
      frame.membersAt? .obl == some [succession.successor] &&
      (frame.argumentAt? .obj).any fun arg =>
        arg.nominalStructure.any fun member => (member.ownerAlong? [.nmod]).bind (·.value) == some succession.target) &&
  (source84? edition "2").any (fun source =>
    (source.nativeFrameFor? ``electVice.byElection).any fun frame =>
      vacancyMembers84? source frame == some [electVice.vacantOffice] &&
      (frame.singleBindingAt? .obl).bind SourceBinding.reference? == some powerOrgans.npc) &&
  (source84? edition "3").any (fun source =>
    (source.nativeFrameFor? ``jointVacancy.act).any fun acting =>
      vacancyMembers84? source acting == jointMembers84? edition &&
      (source.tree.temporalNominalPremises? acting).any fun premises =>
        premises.any (fun p => p.source.value == .beforeEvent &&
          p.contents.any (fun content => content.predicate == some jointVacancy.byElection)))

#guard states.all fun president => states.all fun vice => states.all fun waiting =>
  let vacant := fun caseId office =>
    if caseId != event then .undetermined
    else if office == (⟨"cn.office.president"⟩ : ObjectId) then president else vice
  let pending := fun caseId body action period =>
    if (caseId,body,action,period) == (event,powerOrgans.npc,
        ⟨"cn.constitution.art84.byElection"⟩,.beforeEvent)
    then waiting else .undetermined
  successionAt84 ⟨"cn.office.vicePresident"⟩ event vacant == president.and vice.not &&
  successionAt84 ⟨"cn.office.president"⟩ event vacant == .negated &&
  electionAt84 powerOrgans.npc event vacant == vice.and president.not &&
  jointElectionAt84 event powerOrgans.npc vacant == president.and vice &&
  jointElectionAt84 event standing.committee vacant == .negated &&
  actingAt84 event standing.committee offices.chair ⟨"cn.office.president"⟩ vacant pending ==
    FactStatus.all [president,vice,waiting] &&
  actingAt84 event standing.committee offices.secretary ⟨"cn.office.president"⟩ vacant pending == .negated &&
  actingAt84 event standing.committee offices.chair ⟨"cn.office.vicePresident"⟩ vacant pending == .negated &&
  actingAt84 ⟨"different.case"⟩ standing.committee offices.chair
    ⟨"cn.office.president"⟩ vacant pending == .undetermined

CNLAW-END-TESTS -/
