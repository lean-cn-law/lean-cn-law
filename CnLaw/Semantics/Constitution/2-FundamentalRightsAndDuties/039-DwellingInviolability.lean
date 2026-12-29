import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：住宅不受侵犯

两句均属于第三十九条第一款。住宅与公民的联系不以已证所有权为前提。
第二句共用住宅对象，但两处「非法」分别限定搜查和侵入；一项的行为或
违法证据不替代另一项，也不能移用于另一住宅或事件。
-/
namespace CnLaw.Semantics.Constitution.DwellingInviolability
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article39
  retained_from .enacted1982
  where
  | S dwellingInviolable source 39 "1"  -- AI 层级原文：句子｜中华人民共和国公民的住宅不受侵犯。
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
      | ADV "不" => model polarity : SourceOperation := .negation =>
          { explanation := "否定住宅遭受侵犯；缺少证据并不证明未受侵犯。" }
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
    | VERB .xcomp  -- AI 层级原文：动词短语｜非法搜查或者非法侵入公民的住宅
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
      | NOUN .obj  -- AI 层级原文：名词短语｜公民的住宅
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜公民的
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model targetCitizen := defineCitizenship.citizenClass =>
                  { explanation := "所核身份是住宅关联的公民，不是实施搜查或侵入的人。" }
          | PART "的",
            { explanation := "住宅与该公民的居住关系须另证，不要求所有权。", value := .term prohibitDwellingIntrusions.targetCitizen }
        | NOUN "住宅" =>
            use_term dwellingInviolable.dwellingTerm as targetDwelling =>
              { explanation := "复用第一句受保护的住宅，为两项行为的共同对象。" }
      , { description := "每次搜查或侵入须核同一住宅及该动作各自的非法证据。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.DwellingInviolability

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»
import CnLaw.Kernel.Syntax.Tree.Locations
import CnLaw.Kernel.Syntax.Tree.Impersonal
import CnLaw.Semantics.Constitution.History
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«039-DwellingInviolability»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.DwellingInviolability
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites
  [article39] article39).getD []
private def protectedText := "中华人民共和国公民的住宅不受侵犯。"
private def prohibitionText := "禁止非法搜查或者非法侵入公民的住宅。"
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def rightDb39 := History.registryFor
  [GeneralPrinciple.article1,PrivateProperty.article13,CitizenshipAndRights.article33,article39]

private def rightReport39 (e : Edition) (day : Nat) (event who place : ObjectId)
    (scope member related infringement : FactStatus) : Option ProtectionReport := do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) e).toOption
  let hit ← (query s `dwellingInviolable).toOption
  let rule ← hit.passiveRight.toOption
  let keys ← (rule.demands day event who (some place)).toOption
  let relation ← keys.relation
  (rule.evaluate day event who (some place) scope
    [(keys.membership,member),(relation,related),(keys.infringement,infringement)]).toOption

private def rightShape39 (e : Edition) : Bool := (show Option Bool from do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) e).toOption
  let hit ← (query s `dwellingInviolable).toOption
  let rule ← hit.passiveRight.toOption
  let dwelling := (← (query s `dwellingInviolable.dwelling).toOption).cursor
  let infringement := (← (query s `dwellingInviolable.infringement).toOption).cursor
  return rule.modal.modality == some .right && rule.interest.id == dwelling.id &&
    rule.action.id == infringement.id &&
    rule.category == ⟨"cn.constitution.art39.dwelling"⟩ &&
    rule.relation.isSome && rule.plan.inputs == rule.membership :: rule.relation.toList
  ).getD false

#guard (show Option Bool from do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) .amended2018).toOption
  let r ← (← (query s `dwellingInviolable).toOption).passiveRight.toOption
  let c ← (db.atEdition (CitizenshipAndRights.article33.key `defineCitizenship) .amended2018).toOption
  let country := (← (query c `defineCitizenship.citizenshipState).toOption).cursor
  return country.objectId.toOption == some r.country).getD false

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.quotation == protectedText)).length == 6
#guard (sentences.filter (·.source.quotation == prohibitionText)).length == 6
#guard (show Option Bool from do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) .amended2018).toOption
  let r ← (← (query s `dwellingInviolable).toOption).passiveRight.toOption
  return r.interest.spelling == "住宅" &&
    r.interest.node.row.exports.any (fun name => name.getString! == "dwellingTerm")).getD false
#guard (show Option Bool from do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) .amended2018).toOption
  let target := (← (query s `prohibitDwellingIntrusions.targetDwelling).toOption).cursor
  let [term] := target.node.row.grammar.references.filterMap
    (fun link => match link with | .exported name => some name | _ => none) | none
  let c ← (target.resolve term).toOption
  return target.spelling == "住宅" && target.node.row.exports.isEmpty &&
    c.targetKey == article39.key `dwellingInviolable &&
    c.origin.spelling == "住宅").getD false

private def resident : ObjectId := ⟨"resident"⟩
private def other : ObjectId := ⟨"other-person"⟩
private def house : ObjectId := ⟨"dwelling"⟩
private def otherHouse : ObjectId := ⟨"other-dwelling"⟩
private def event : ObjectId := ⟨"event"⟩
private def otherEvent : ObjectId := ⟨"other-event"⟩
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution

private def banDb39 := History.registryFor [article39]
private def search39 : ObjectId := ⟨"cn.constitution.art39.searchDwelling"⟩
private def entry39 : ObjectId := ⟨"cn.constitution.art39.enterDwelling"⟩
private def unlawfulSearch39 : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingSearch"⟩
private def unlawfulEntry39 : ObjectId := ⟨"cn.constitution.art39.unlawfulDwellingEntry"⟩

private def banView39 (e : Edition) : Option (List (NKind × ObjectId × ObjectId × ObjectId)) := do
  let db ← banDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) e).toOption
  let root := (← (query s `prohibitDwellingIntrusions).toOption).cursor
  let rule ← root.prohibition.toOption
  guard (rule.scope.node.row.group == some .any)
  rule.acts.mapM fun p => do
    let target ← p.object
    let bound ← (query s `prohibitDwellingIntrusions.targetDwelling).toOption
    guard (target.id == bound.id && p.patient.spelling == "公民")
    return (← p.modal.modality, ← p.action.identity,
      ← p.qualifier.bind Cursor.identity, ← target.objectId.toOption)

private def evaluateRule39 {db : Registry Edition} {key} {selected : Selected db key}
    (rule : Prohibition selected) (day : Nat) (event person place : ObjectId)
    (eligible : FactStatus) (action legality : ObjectId → FactStatus) : Option FactStatus := do
  let keys ← rule.acts.mapM fun p => do
    let id ← p.action.identity
    let q ← p.qualifier.bind Cursor.identity
    let [act,qualifier] ← (p.demands day event person (some place)).toOption | none
    return [(act,action id),(qualifier,legality q)]
  (rule.evaluate day event person (some place) eligible keys.flatten).toOption

private def evaluateBan39 (day : Nat) (event person place : ObjectId) (eligible : FactStatus)
    (action legality : ObjectId → FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← banDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) .amended2018).toOption
  let root := (← (query s `prohibitDwellingIntrusions).toOption).cursor
  let rule ← root.prohibition.toOption
  evaluateRule39 rule day event person place eligible action legality
  ).getD .undetermined

private def holder : FactStatus := .established

#guard [FactStatus.established,.undetermined,.negated].all fun resides =>
  (rightReport39 .amended2018 5 event resident house .established holder resides .undetermined).map
    (·.applicable) == some resides

#guard (rightReport39 .amended2018 5 event resident house .established holder .established
  .undetermined).map (·.applicable) == some .established
#guard (rightReport39 .amended2018 5 event resident house .established holder .undetermined
  .undetermined).map (·.applicable) == some .undetermined
#guard (rightReport39 .amended2018 5 event resident house .established holder .negated
  .undetermined).map (·.applicable) == some .negated
#guard (banView39 .amended2018).any fun rows =>
  rows.all (fun r => r.2.2.2 == ⟨"cn.constitution.art39.dwelling"⟩) &&
  rightShape39 .amended2018

#guard History.supportedEditions.all rightShape39
#guard (show Option Bool from do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) .amended2018).toOption
  let r ← (← (query s `dwellingInviolable).toOption).passiveRight.toOption
  return r.action.identity == some ⟨"cn.constitution.art39.infringement"⟩).getD false

private def evaluateInfringement (place : ObjectId) (status : FactStatus) : Option FactStatus := do
  let db ← rightDb39.toOption
  let s ← (db.atEdition (article39.key `dwellingInviolable) .amended2018).toOption
  let rule ← (← (query s `dwellingInviolable).toOption).passiveRight.toOption
  let keys ← (rule.demands 5 event resident (some house)).toOption
  let relation ← keys.relation
  let report ← (rule.evaluate 5 event resident (some place) .established
    [(keys.membership,.established),(relation,.established),(keys.infringement,status)]).toOption
  return report.observance
#guard [.established,.negated,.undetermined].all fun status =>
  evaluateInfringement house status == some status.not &&
  evaluateInfringement otherHouse status == some .undetermined &&
  (rightReport39 .amended2018 5 event resident house .established holder .established
    .undetermined).map (·.applicable) == some .established

private def only (kind : ObjectId) (state : FactStatus := .established) : ObjectId → FactStatus :=
  fun k => if k == kind then state else .negated
private def applies (act unlawfulness : ObjectId) (status : FactStatus := .established) :=
  evaluateBan39 5 event resident house .established (only act) (only unlawfulness status)

#guard applies search39 unlawfulSearch39 == .established
#guard applies entry39 unlawfulEntry39 == .established
#guard applies search39 unlawfulEntry39 == .negated
#guard applies entry39 unlawfulSearch39 == .negated
#guard applies search39 unlawfulSearch39 .undetermined == .undetermined
#guard applies entry39 unlawfulEntry39 .undetermined == .undetermined

private def checkEvent (day : Nat) (e person place : ObjectId) : FactStatus :=
  let citizen := if day == 5 && person == resident then FactStatus.established else .undetermined
  let resides := FactStatus.ofBool (person == resident && place == house)
  let act := fun id => if e == event && place == house then only search39 .established id else .negated
  let legality := fun id => if e == event && place == house then only unlawfulSearch39 .established id else .negated
  evaluateBan39 day e person place (citizen.and resides) act legality

#guard checkEvent 5 event resident house == .established
#guard checkEvent 4 event resident house == .undetermined
#guard checkEvent 5 otherEvent resident house == .negated
#guard checkEvent 5 event other house == .negated
#guard checkEvent 5 event resident otherHouse == .negated

private def norm := CnLawNational.N.Constitution.S001.i_93.rules
#guard norm.map (·.quote) ==
  (sentences.filter (·.source.provision.edition == "2018-03-11")).map (·.source.quotation)
#guard norm.map (·.kind) == ([.right] ++ (((banView39 .amended2018).getD []).map Prod.fst).eraseDups) &&
  History.supportedEditions.all rightShape39
#print axioms CnLaw.Syntax.Static.Prohibition.evaluate

-- The possessive marker belongs to the resident and the illegal condition
-- belongs to its governing action. Compare the certified source's child spans.
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article39] article39
  (fun site index =>
    (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
      let holderText := if site.source.quotation == protectedText then "中华人民共和国公民" else "公民"
      groups.contains [holderText,"的"] && groups.contains [holderText ++ "的","住宅"])).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article39] article39
  (fun site index =>
    if site.source.quotation == prohibitionText then
      (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
        groups.contains ["非法搜查或者非法侵入","公民的住宅"] &&
        groups.contains ["非法搜查","或者","非法侵入"]
    else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article39] article39
  (fun site index =>
    (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
      let same := sentences.filter (·.source.provision.edition == site.source.provision.edition)
      site.source.provision.paragraph == "1" &&
      same.map (·.source.quotation) == [protectedText,prohibitionText] &&
      if site.source.quotation == protectedText then
        groups.contains ["中华人民共和国公民的","住宅"] && groups.contains ["不","受","侵犯"]
      else groups.contains ["非法搜查或者非法侵入","公民的住宅"] &&
        groups.contains ["非法搜查","或者","非法侵入"] &&
        ["搜查","侵入"].all (fun word => groups.contains ["非法",word]))).isSome

-- Both actions share the actual patient and object, but their conditions
-- are identified by their distinct occurrences.
private def branchFacts39 (edition : Edition) : Option (List (ObjectId × ObjectId)) := do
  let db ← banDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) edition).toOption
  let root := (← (query s `prohibitDwellingIntrusions).toOption).cursor
  let rule ← root.prohibition.toOption
  rule.acts.mapM fun p => do
    let q ← p.qualifier
    guard (q.node.row.grammar.dependency == some .advmod && q.id != p.action.id)
    return (← q.identity, ← p.action.identity)


#guard (branchFacts39 .amended2018).any (fun rows => rows.map Prod.snd == [search39,entry39])
#guard branchFacts39 .amended2018 == some [(unlawfulSearch39,search39),(unlawfulEntry39,entry39)]
#guard History.supportedEditions.all (fun e => branchFacts39 e ==
  some [(unlawfulSearch39,search39),(unlawfulEntry39,entry39)])

private def changed39 (mode : Nat) : Bool := (show Option Bool from do
  let db ← banDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) .amended2018).toOption
  let root := (← (query s `prohibitDwellingIntrusions).toOption).cursor
  let rule ← root.prohibition.toOption
  let [search,entry] := rule.acts | none
  let qualifier ← search.qualifier
  let data := s.record.tree.rows
  let changed := data.zipIdx.map fun (row,i) =>
    if mode == 0 && i == rule.scope.id then { row with group := some .all }
    else if mode == 1 && i == qualifier.id then
      { row with value := row.value.map (List.map fun binding => { binding with identity := some unlawfulEntry39 }) }
    else if mode == 2 && i == search.action.id then
      { row with value := row.value.map (List.map fun binding => { binding with identity := none }) }
    else row
  let tree ← certify changed
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
  let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == s.record.site.identity && edition == .amended2018 then .ok ⟨s.record.site,tree⟩
    else db.record id edition
  let modified : Registry Edition := { db with record := alternate }
  let selected ← (modified.atEdition s.record.site.identity .amended2018).toOption
  let changedRoot := (← (query selected `prohibitDwellingIntrusions).toOption).cursor
  if mode == 2 then return changedRoot.prohibition.toOption.isNone
  let changedRule ← changedRoot.prohibition.toOption
  let [newSearch,newEntry] := changedRule.acts | none
  let [oldAction,oldLegal] ← (search.demands 5 event resident (some house)).toOption | none
  let [oldOther,oldOtherLegal] ← (entry.demands 5 event resident (some house)).toOption | none
  let facts := [(oldAction,FactStatus.established),(oldLegal,.established),
    (oldOther,.negated),(oldOtherLegal,.negated)]
  let answer := changedRule.evaluate 5 event resident (some house) .established facts
  return if mode == 0 then answer.toOption == some .negated
    else answer.toOption == some .undetermined &&
      newSearch.qualifier.bind Cursor.identity == newEntry.qualifier.bind Cursor.identity
  ).getD false

#guard applies search39 unlawfulSearch39 == .established
#guard changed39 0
#guard changed39 1
#guard changed39 2

private def states39 : List FactStatus := [.established, .negated, .undetermined]
#guard (show Option Bool from do
  let db ← banDb39.toOption
  let s ← (db.atEdition (article39.key `prohibitDwellingIntrusions) .amended2018).toOption
  let root := (← (query s `prohibitDwellingIntrusions).toOption).cursor
  let rule ← root.prohibition.toOption
  return states39.all fun scope => states39.all fun citizen => states39.all fun home =>
    states39.all fun s => states39.all fun us => states39.all fun e => states39.all fun ue =>
      let actual := evaluateRule39 rule 5 event resident house ((scope.and citizen).and home)
        (fun key => if key == search39 then s else if key == entry39 then e else .undetermined)
        (fun key => if key == unlawfulSearch39 then us else if key == unlawfulEntry39 then ue else .undetermined)
      actual == some (((scope.and citizen).and home).and ((s.and us).or (e.and ue)))).getD false

private def nativeDwelling39 (day : Nat) (who place : ObjectId) (scope : FactStatus) :=
  let citizenship := if day == 5 && who == resident then FactStatus.established else .undetermined
  let residence := if day == 5 && who == resident && place == house then FactStatus.established else .undetermined
  (rightReport39 .amended2018 day event who place scope citizenship residence .undetermined).map
    (·.applicable)

#guard [house, otherHouse].map (fun place => nativeDwelling39 5 resident place .established) ==
  [some .established,some .undetermined]
#guard nativeDwelling39 4 resident house .established == some .undetermined
#guard nativeDwelling39 5 other house .established == some .undetermined
#guard nativeDwelling39 5 resident house .negated == some .negated

-- Citizenship is not proof of residency or title.
#guard [.established,.negated,.undetermined].all fun nationality =>
  [.established,.negated,.undetermined].all fun residence =>
    rightReport39 .amended2018 5 event resident house .established nationality residence .undetermined ==
      some ⟨nationality.and residence,.undetermined⟩

private def incident39 (act legality : ObjectId) (id : ObjectId := event) :=
  let evidence := fun wanted key => if id == event && key == wanted then FactStatus.established else .undetermined
  evaluateBan39 5 id resident house .established (evidence act) (evidence legality)
#guard (show Option Bool from do
  let db ← (History.registryFor [PersonalFreedom.article37]).toOption
  let s ← (db.atEdition (PersonalFreedom.article37.key `prohibitDetentionAndSearch) .amended2018).toOption
  let otherSearch ← (query s `prohibitDetentionAndSearch.searchAction).toOption
  let otherCondition ← (query s `prohibitDetentionAndSearch.unlawfulSearch).toOption
  let searchAction ← otherSearch.cursor.identity
  let unlawful ← otherCondition.cursor.identity
  return incident39 search39 unlawfulSearch39 == .established &&
  incident39 entry39 unlawfulEntry39 == .established &&
  incident39 search39 unlawfulEntry39 == .undetermined &&
  incident39 entry39 unlawfulEntry39 otherEvent == .undetermined &&
  incident39 searchAction unlawfulSearch39 == .undetermined &&
  incident39 search39 unlawful == .undetermined).getD false
CNLAW-END-TESTS -/
