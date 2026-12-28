import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

/-!
# 宪法第二章：住宅不受侵犯

两句均属于第三十九条第一款。住宅与公民的联系不以已证所有权为前提。
第二句共用住宅对象，但两处「非法」分别限定搜查和侵入；一项的行为或
违法证据不替代另一项，也不能移用于另一住宅或事件。
-/
namespace CnLaw.Semantics.Constitution.DwellingInviolability

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.CitizenshipAndRights

formalized_article article39
  retained_from .enacted1982
  where
  | S dwellingInviolable source 39 "1" model protection  -- AI 层级原文：句子｜中华人民共和国公民的住宅不受侵犯。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜中华人民共和国公民的住宅
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜中华人民共和国公民的
        | NOUN condition citizenship  -- AI 层级原文：名词短语｜中华人民共和国公民
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
              { explanation := "沿用第三十三条所指的国籍国家。" }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizenship := protectListedOwnership.citizen =>
                  { explanation := "公民身份沿用第三十三条，不等同于房屋所有权。" }
        | PART "的",
          { explanation := "住宅与该公民的居住关系须另证，不要求所有权。", value := .term dwellingInviolable.citizenship }
      | NOUN "住宅" export_term dwellingTerm =>
          model dwelling : ObjectId := ⟨"cn.constitution.art39.dwelling"⟩ =>
            { explanation := "公民生活居住的住宅；是否属于同一公民的住宅须另以事实核实。" }
    | VERB  -- AI 层级原文：动词短语｜不受侵犯
      | ADV "不", { explanation := "否定住宅遭受侵犯；缺少证据并不证明未受侵犯。" }
      | AUX "受" .aux => model rightModality : NKind := .right =>
          { explanation := "确认住宅不受侵犯的权利，不表示个案已经发生或未发生侵犯。" }
      | VERB "侵犯" =>
          model infringement : ObjectId := ⟨"cn.constitution.art39.infringement"⟩ =>
            { explanation := "指对住宅的侵犯行为，不是整句所确认的权利。" }
    | PUNCT "。"

  | S prohibitDwellingIntrusions source 39 "1"  -- AI 层级原文：句子｜禁止非法搜查或者非法侵入公民的住宅。
    | VERB "禁止" =>
        model banModality : NKind := .prohibition =>
          { explanation := "禁止两项非法行为，不据此认定刑事处分或授予搜查权。" }
    | VERB  -- AI 层级原文：动词短语｜非法搜查或者非法侵入公民的住宅
      | VERB as branches  -- AI 层级原文：动词短语｜非法搜查或者非法侵入
        | VERB condition  -- AI 层级原文：动词短语｜非法搜查
          | ADV "非法" .advmod =>
              model unlawfulSearch : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩ =>
                { explanation := "只核本次住宅搜查是否合法。" }
          | VERB "搜查" =>
              model search : ObjectId := ⟨"cn.constitution.art39.searchDwelling"⟩ =>
                { explanation := "对象为住宅；不能拿第三十七条的身体搜查事实替代。" }
        | CCONJ "或者" .any,
          { explanation := "任一分支达到自己的前提即适用，两项可同时发生。"
            value := .term prohibitDwellingIntrusions.branches }
        | VERB .conj condition  -- AI 层级原文：动词短语｜非法侵入
          | ADV "非法" .advmod =>
              model unlawfulEntry : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩ =>
                { explanation := "只核本次住宅侵入是否合法。" }
          | VERB "侵入" =>
              model entry : ObjectId := ⟨"cn.constitution.art39.enterDwelling"⟩ =>
                { explanation := "侵入单独判断，不以同时发生搜查为条件。" }
      | NOUN  -- AI 层级原文：名词短语｜公民的住宅
        | NOUN .adjunction  -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model targetCitizen := defineCitizenship.recognition =>
                  { explanation := "所核身份是住宅关联的公民，不是实施搜查或侵入的人。" }
          | PART "的",
            { explanation := "住宅与该公民的居住关系须另证，不要求所有权。", value := .term prohibitDwellingIntrusions.targetCitizen }
        | NOUN "住宅" =>
            use_term dwellingInviolable.dwellingTerm as targetDwelling =>
              { explanation := "复用第一句受保护的住宅，为两项行为的共同对象。" }
      , { description := "每次搜查或侵入须核同一住宅及该动作各自的非法证据。",
          formalization := fun node =>
            model prohibition :=
              (scopedRule (prohibitDwellingIntrusions.banModality, prohibitDwellingIntrusions.targetDwelling)
                fun (citizen, residence, evidence) =>
                  let predicate := (ClauseTree.compilePredicates prohibitDwellingIntrusions.syntax).toOption.get (by rfl)
                  FactStatus.and citizen (FactStatus.and residence (predicate.evaluate evidence))) =>
            model prohibitAt :=
              (fun (Time : Type) (instant : Time) (event resident dwelling : ObjectId) scope classify nationality
                  (isDwellingOf : Time → ObjectId → ObjectId → ObjectId → FactStatus)
                  (acted unlawful : Time → ObjectId → ObjectId → ObjectId → FactStatus) =>
                prohibition.activeStatus (scope,
                  Observation.subjectQualificationAt prohibitDwellingIntrusions.targetCitizen id
                    defineCitizenship.person
                    (defineCitizenship.nationalityState, defineCitizenship.hasNationality, defineCitizenship.nationality)
                    instant resident scope classify nationality,
                  isDwellingOf instant resident dwelling prohibitDwellingIntrusions.targetDwelling,
                  acted instant event dwelling, unlawful instant event dwelling)) => node }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DwellingInviolability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«039-DwellingInviolability»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DwellingInviolability
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article39.reviewProjection.get.sentences
private def protectedText := "中华人民共和国公民的住宅不受侵犯。"
private def prohibitionText := "禁止非法搜查或者非法侵入公民的住宅。"
example : CnLaw.Semantics.Constitution.DwellingInviolability.dwellingInviolable.country =
    CnLaw.Semantics.Constitution.CitizenshipAndRights.defineCitizenship.citizenshipState := rfl

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.quotation == protectedText)).length == 6
#guard (sentences.filter (·.source.quotation == prohibitionText)).length == 6
#guard dwellingInviolable.termEntries.get.any (fun row => row.declaresTerm && row.spelling == "住宅")
#guard prohibitDwellingIntrusions.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "住宅")

private def resident : ObjectId := ⟨"resident"⟩
private def other : ObjectId := ⟨"other-person"⟩
private def house : ObjectId := ⟨"dwelling"⟩
private def otherHouse : ObjectId := ⟨"other-dwelling"⟩
private def event : ObjectId := ⟨"event"⟩
private def otherEvent : ObjectId := ⟨"other-event"⟩
private def protection := dwellingInviolable.model.expected.protection
private def prohibition := prohibitDwellingIntrusions.prohibition
private def holder : FactStatus := .established

#guard [FactStatus.established, .undetermined, .negated].all fun resides =>
  (dwellingInviolable.syntax.queryRule dwellingInviolable.model
    (clause_field dwellingInviolable.model.Shape.protection) .established (holder, resides)).toOption.any fun result =>
      result.status == resides && result.observations == [(`citizenship, .established), (`dwelling, resides)]

#guard protection.activeStatus (.established, holder, .established) == .established
#guard protection.activeStatus (.established, holder, .undetermined) == .undetermined
#guard protection.activeStatus (.established, holder, .negated) == .negated
#guard some prohibition.effect.2 == protection.effect.governing.subjectBinding?.bind (·.value)

#guard protection.effect.governing.subjectBinding?.bind (·.value) == some dwellingInviolable.dwelling
#guard protection.effect.governing.predicate == some dwellingInviolable.infringement

private def evaluateInfringement (place : ObjectId) (status : FactStatus) :=
  let q : QualifiedNominalEvidence :=
    ⟨resident, fun _ _ => .established, fun _ _ _ => .established⟩
  let actual := dwellingInviolable.protection.query.evaluate (NormativeAscriptionCase.mk .established q
    (fun _ frame =>
      if place == house && frame.subjectBinding?.bind (·.value) == some dwellingInviolable.dwelling &&
        frame.predicate == some dwellingInviolable.infringement then status.not else .undetermined))
  actual.toOption.bind fun (_, rows) => rows.head?.bind fun (_, reports) => reports.head?
#guard [.established, .negated, .undetermined].all (fun status =>
  evaluateInfringement house status == some status.not &&
  evaluateInfringement otherHouse status == some .undetermined &&
  protection.activeStatus (.established, holder, .established) == .established)


private def only (kind : ObjectId) (state : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == kind then state else .negated
private def applies (act unlawfulness : ObjectId) (status : FactStatus := .established) :=
  prohibition.activeStatus (.established, .established, .established, only act, only unlawfulness status)
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch == .established
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry == .established
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulEntry == .negated
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulSearch == .negated
#guard applies prohibitDwellingIntrusions.search prohibitDwellingIntrusions.unlawfulSearch .undetermined ==
  .undetermined
#guard applies prohibitDwellingIntrusions.entry prohibitDwellingIntrusions.unlawfulEntry .undetermined ==
  .undetermined

private def checkEvent (day : Nat) (e person place : ObjectId) : FactStatus :=
  prohibitDwellingIntrusions.prohibitAt Nat day e person place .established
    (fun p kind => if p == resident && kind == defineCitizenship.person then .established else .undetermined)
    (fun day p country relation nationality =>
      if day == 5 && p == resident && country == defineCitizenship.nationalityState &&
          relation == defineCitizenship.hasNationality && nationality == defineCitizenship.nationality
      then .established else .undetermined)
    (fun _ p d kind =>
      if p == resident && d == house && kind == dwellingInviolable.dwelling then .established else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.search .established k else .negated)
    (fun _ ev d k =>
      if ev == event && d == house then only prohibitDwellingIntrusions.unlawfulSearch .established k else .negated)
#guard checkEvent 5 event resident house == .established
#guard checkEvent 4 event resident house == .undetermined
#guard checkEvent 5 otherEvent resident house == .negated
#guard checkEvent 5 event other house == .negated
#guard checkEvent 5 event resident otherHouse == .negated

private def norm := CnLawNational.N.Constitution.S001.i_93.rules
#guard norm.map (·.quote) ==
  (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
#guard norm.map (·.kind) == (protection.effect.positions.map (·.modality.value) ++ [prohibition.effect.1])
#print axioms prohibitDwellingIntrusions.prohibitAt

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString

-- In every edition, “的” belongs to the resident modifier, not to the
-- action or the dwelling head. The residence evidence is checked above.
#guard sentences.all fun row =>
  let residentModifier := if row.source.quotation == protectedText then "中华人民共和国公民的" else "公民的"
  row.tree.constituentSpans.any fun modifier =>
    modifier.phrase && modifier.parent.isSome && spanText row modifier.span == residentModifier &&
    row.tree.constituentSpans.any (fun leaf =>
      spanText row leaf.span == "的" && leaf.parent == some modifier.id) &&
    row.tree.constituentSpans.any (fun head =>
      spanText row head.span == "住宅" && head.parent == modifier.parent)

#guard (sentences.filter (·.source.quotation == prohibitionText)).all fun row =>
  row.tree.constituentSpans.any fun alternatives =>
    spanText row alternatives.span == "非法搜查或者非法侵入" && alternatives.parent.isSome &&
    row.tree.constituentSpans.any (fun target =>
      spanText row target.span == "公民的住宅" && target.parent == alternatives.parent) &&
    row.tree.constituentSpans.any (fun first =>
      spanText row first.span == "非法搜查" &&
        row.tree.constituentSpans.any (fun second =>
          spanText row second.span == "非法侵入" && second.parent == first.parent))

open CnLaw.Semantics.Constitution
open prohibitDwellingIntrusions (branches unlawfulSearch search unlawfulEntry entry prohibitAt)
#guard sentences.all fun row =>
  let same := sentences.filter (·.source.provision.edition == row.source.provision.edition)
  let groups := row.tree.subtrees.map fun node => node.children.map (String.join ∘ Tree.tokens)
  row.source.provision.paragraph == "1" && same.map (·.source.quotation) == [protectedText, prohibitionText] &&
    if row.source.quotation == protectedText then
      groups.contains ["中华人民共和国公民的", "住宅"] && groups.contains ["不", "受", "侵犯"]
    else
      groups.contains ["非法搜查或者非法侵入", "公民的住宅"] &&
      groups.contains ["非法搜查", "或者", "非法侵入"] &&
      ["搜查", "侵入"].all fun act =>
        row.tree.subtrees.any fun node =>
          node.children.map (String.join ∘ Tree.tokens) == ["非法", act] &&
          node.children.head?.any (·.value.cat.dependency == some .advmod) &&
          (node.value.cat.dependency == some .conj) == (act == "侵入")

-- Check the actual predicate frames and their independently located adverbial
-- condition occurrences, rather than recreating the former authored tuple.
private def branchFacts39 : List (Option (ObjectId × ObjectId)) := (branches.zip [`unlawfulSearch, `unlawfulEntry]).map fun (frame, key) => do
  let (path, condition) ← prohibitDwellingIntrusions.syntax.conditionObjectAt? key
  guard (path.take frame.source.depth == frame.source && path != frame.headSource)
  guard ((prohibitDwellingIntrusions.syntax.subtreeAt path).any fun node =>
    node.value.cat.dependency == some .advmod)
  let act ← frame.predicate
  return (condition, act)
#guard branches.length == 2 && branches.map (·.predicate) == [some search, some entry]
#guard branchFacts39 == [some (unlawfulSearch, search), some (unlawfulEntry, entry)]
#guard branchFacts39 == [some (⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩, ⟨"cn.constitution.art39.searchDwelling"⟩),
  some (⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩, ⟨"cn.constitution.art39.enterDwelling"⟩)]
-- Same words and event. Change only the governing operator or the evidence
-- key on the first modifier, never the independent observations.
private def changed39 (change : ClauseCategory LegalModel.ReviewTypeBinding →
    ClauseCategory LegalModel.ReviewTypeBinding) : ClauseTree LegalModel.ReviewTypeBinding :=
  prohibitDwellingIntrusions.syntax.fold fun label children =>
    match label with
    | .terminal c token => RoseTree.node (.terminal (change c) token) children
    | .phrase c kind => RoseTree.node (.phrase (change c) kind) children
    | .trace n c => RoseTree.node (.trace n c) children
    | .bind n c => RoseTree.node (.bind n c) children

#guard (ClauseTree.compilePredicates prohibitDwellingIntrusions.syntax).toOption.any fun plan =>
  plan.inputs == [`unlawfulSearch, `search, `unlawfulEntry, `entry] &&
  plan.evaluate (only search, only unlawfulSearch) == .established
#guard (ClauseTree.compilePredicates (changed39 fun c =>
  if c.conditionGrouping == some .any then { c with conditionGrouping := some .all }
  else c)).toOption.any fun plan => plan.evaluate (only search, only unlawfulSearch) == .negated
#guard (ClauseTree.compilePredicates (changed39 fun c =>
  if c.conditionInput == some `unlawfulSearch then { c with payloads := c.payloads.map fun binding =>
        if (Option.any (fun declaration => c.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := some unlawfulEntry } else binding }
  else c)).toOption.any fun plan => plan.evaluate (only search, only unlawfulSearch) == .negated
#guard match ClauseTree.compilePredicates (changed39 fun c =>
  if c.conditionInput == some `search then { c with payloads := c.payloads.map fun binding =>
        if (Option.any (fun declaration => c.ownsConditionDeclaration declaration) binding.declaration) then { binding with identity := none } else binding } else c) with
  | .error (.unresolvedInput `search) => true
  | _ => false

private def states39 : List FactStatus := [.established, .negated, .undetermined]
#guard states39.all fun scope => states39.all fun citizen => states39.all fun home =>
  states39.all fun s => states39.all fun us => states39.all fun e => states39.all fun ue =>
    let actual := prohibition.activeStatus (scope, citizen, home,
      (fun key => if key == search then s else if key == entry then e else .undetermined),
      (fun key => if key == unlawfulSearch then us else if key == unlawfulEntry then ue else .undetermined))
    actual == ((scope.and citizen).and home).and ((s.and us).or (e.and ue))

private def classify39 (person kind : ObjectId) : FactStatus :=
  if person == resident && kind == defineCitizenship.person then .established else .undetermined
private def nationality39 (day : Nat) (person : ObjectId) (country : ObjectId) (relation kind : ObjectId) :=
  if day == 5 && person == resident && country == defineCitizenship.nationalityState &&
      relation == defineCitizenship.hasNationality && kind == defineCitizenship.nationality
  then FactStatus.established else FactStatus.undetermined
private def resides39 (day : Nat) (person place kind : ObjectId) :=
  if day == 5 && person == resident && place == house && kind == dwellingInviolable.dwelling
  then FactStatus.established else FactStatus.undetermined
private def nativeDwelling39 (day : Nat) (who place : ObjectId) (scope : FactStatus) :=
  let q : QualifiedNominalEvidence :=
    ⟨who, fun _ _ => .undetermined, fun person role country =>
      if role == dwellingInviolable.citizenship then
        (classify39 person defineCitizenship.person).and
          (nationality39 day person country defineCitizenship.hasNationality defineCitizenship.nationality)
      else if role == dwellingInviolable.dwelling then resides39 day person place role
      else .undetermined⟩
  (dwellingInviolable.protection.query.evaluate (NormativeAscriptionCase.mk scope q (fun _ _ => .undetermined))).toOption.map Prod.fst

#guard [house, otherHouse].map (fun place => nativeDwelling39 5 resident place .established) ==
  [some .established, some .undetermined]
#guard nativeDwelling39 4 resident house .established == some .undetermined
#guard nativeDwelling39 5 other house .established == some .undetermined
#guard nativeDwelling39 5 resident house .negated == some .negated

-- Separate residence evidence is required even when citizenship is known;
-- the relative possessive never proves occupancy or property title.
#guard [.established,.negated,.undetermined].all fun nationality =>
  [.established,.negated,.undetermined].all fun residence =>
    let q : QualifiedNominalEvidence :=
      ⟨resident, fun _ _ => .undetermined, fun person role country =>
        if person != resident then .undetermined
        else if role == dwellingInviolable.citizenship && country == dwellingInviolable.country then nationality
        else if role == dwellingInviolable.dwelling then residence else .undetermined⟩
    (dwellingInviolable.protection.query.evaluate (NormativeAscriptionCase.mk .established q
        (fun _ _ => .undetermined))).toOption ==
      some (nationality.and residence, [(.right, [.undetermined])])

private def incident39 (act legality : ObjectId) (id : ObjectId := event) :=
  let evidence := fun (wanted : ObjectId) (day : Nat) (ev place key : ObjectId) =>
    if day == 5 && ev == event && place == house && key == wanted
    then FactStatus.established else FactStatus.undetermined
  prohibitAt Nat 5 id resident house .established classify39 nationality39 resides39
    (evidence act) (evidence legality)
open PersonalFreedom.prohibitDetentionAndSearch (searchAction) in
#guard incident39 search unlawfulSearch == .established &&
  incident39 entry unlawfulEntry == .established &&
  incident39 search unlawfulEntry == .undetermined &&
  incident39 entry unlawfulEntry otherEvent == .undetermined &&
  incident39 searchAction unlawfulSearch == .undetermined &&
  incident39 search PersonalFreedom.prohibitDetentionAndSearch.unlawfulSearch == .undetermined
CNLAW-END-TESTS -/
