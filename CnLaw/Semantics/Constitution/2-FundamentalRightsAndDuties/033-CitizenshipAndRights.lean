import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：公民身份、平等和人权

国籍证据、公民身份的适用、公民平等和国家人权职责分别记录。
2004 年新增第三款，原权利义务句顺移而未改，不把人权职责限制为公民专属。
-/
namespace CnLaw.Semantics.Constitution.CitizenshipAndRights
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article33
  retained_from .enacted1982
  where
  | S defineCitizenship source 33 "1"  -- AI 层级原文：句子｜凡具有中华人民共和国国籍的人都是中华人民共和国公民。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜凡具有中华人民共和国国籍的人
      | ADV "凡", { explanation := "凡指符合后述条件的人。", value := .term defineCitizenship.person }
      | VERB .adjunction .acl condition nationality  -- AI 层级原文：动词短语·修饰｜具有中华人民共和国国籍的
        | VERB "具有" =>
            model hasNationality : ObjectId := ⟨"cn.constitution.art33.holdsNationality"⟩ =>
              { explanation := "只以同一人的有效国籍作为本款认定的关系。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜中华人民共和国国籍
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as nationalityState =>
              { explanation := "国籍判断的所属国家。" }
          | NOUN "国籍" export_term nationalityTerm =>
              model nationality : ObjectId := ⟨"cn.constitution.nationality"⟩ =>
                { explanation := "此处以中华人民共和国为所属国家；本条不规定如何取得或丧失。" }
        | PART "的", { explanation := "具有该国籍限定人。", value := .term defineCitizenship.hasNationality }
      | NOUN "人" =>
          model person : ObjectId := ⟨"cn.constitution.art33.person"⟩ =>
            { explanation := "被分类者为人；不是依机关、团体或其他对象核证。" }
    | VERB  -- AI 层级原文：动词短语｜都是中华人民共和国公民
      | ADV "都", { explanation := "符合条件者均属公民。", value := .term defineCitizenship.citizenClass }
      | AUX "是" .cop => model definitionKind : NKind := .definition => { explanation := "国籍判定公民身份。" }
      | NOUN  -- AI 层级原文：名词短语｜中华人民共和国公民
        | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as citizenshipState =>
            { explanation := "公民身份所属国家。" }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizenClass := protectListedOwnership.citizen =>
                { explanation := "原有公民标识在这里取得国籍定义，不另造同名类别。" }
      , { description := "国籍已证成即可依本定义确认公民身份；缺乏国籍资料不证明没有国籍，也不由本句确定取得或丧失程序。未通过本定义确认不是反向认定非公民。" }
    | PUNCT "。"

  | S equalBeforeLaw source 33 "2"  -- AI 层级原文：句子｜中华人民共和国公民在法律面前一律平等。
    model equality := NKind.right
    | NOUN .nsubj condition equalityCitizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as citizenshipCountry =>
          { explanation := "本国公民适用平等保障。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model equalityCitizen := protectListedOwnership.citizen =>
              { explanation := "复用第十三条的公民类别，身份判断依第一款。" }
    | ADJ  -- AI 层级原文：形容词短语｜在法律面前一律平等
      | ADP .adjunction .obl  -- AI 层级原文：介词短语·修饰｜在法律面前
        | ADP "在", { explanation := "限定法律面前的待遇。", value := .term equalBeforeLaw.lawContext }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律面前
          | NOUN "法律" .nmod =>
              model lawContext := constitutionalSupremacy.nationalLaw =>
                { explanation := "平等的语境是法律，不代替核查具体待遇。" }
          | NOUN "面前" =>
              model legalTreatment : ObjectId := ⟨"cn.constitution.art33.legalTreatment"⟩ =>
                { explanation := "说明平等适用的法律语境，不等同于个案待遇已经相同。" }
      | ADV "一律" .advmod => model equalityScope : CnLaw.LegalModel.ScopeQuantifier := .universal => { explanation := "平等适用于全体该国公民。" }
      | ADJ "平等" =>
          model equalityKind : ObjectId := ⟨"cn.constitution.art33.equalBeforeLaw"⟩ =>
            { explanation := "法律面前的平等，不由条文推出个案待遇已经相同。" }
      , { description := "确认公民在法律面前的平等保障，不从形式分类反推具体待遇已经相同。" }
    | PUNCT "。"

  | S respectHumanRights source 33 "3" retained_from .amended2004  -- AI 层级原文：句子｜国家尊重和保障人权。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as responsibleState =>
          { explanation := "两项人权职责的共同主体，不指称特定救济机关。" }
    | VERB as frames model protection : NKind := .duty  -- AI 层级原文：动词短语｜尊重和保障人权
      | VERB  -- AI 层级原文：动词短语｜尊重和保障
        | VERB "尊重" =>
            model respect : ObjectId := ⟨"cn.constitution.art33.respectHumanRights"⟩ =>
              { explanation := "国家负有独立的尊重职责。" }
        | CCONJ "和"
        | VERB "保障" .conj =>
            model protect : ObjectId := ⟨"cn.constitution.art33.protectHumanRights"⟩ =>
              { explanation := "国家负有独立的保障职责。" }
      | NOUN "人权" .obj export_term humanRightsTerm =>
          model humanRight : ObjectId := ⟨"cn.constitution.humanRights"⟩ =>
            { explanation := "国家尊重和保障的对象，不附加公民身份条件。" }
      , { description := "下列适用判断覆盖任一职责，不能据此认定两项均已履行。国家同时负有尊重、保障职责；本款主语与对象不含国籍条件，也不直接列举个案救济。" }
    | PUNCT "。"

  | S rightsAndDuties source 33 "3" retained_from .enacted1982 through .amended1999
    -- AI 层级原文：句子｜任何公民享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务。
      source 33 "4" retained_from .amended2004
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜任何公民
      | DET "任何", { explanation := "两项规范共享公民主体。", value := .term rightsAndDuties.entitledCitizen }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model entitledCitizen := protectListedOwnership.citizen =>
              { explanation := "复用第十三条的公民类别，身份判断依第一款。" }
    | VERB  -- AI 层级原文：动词短语｜享有宪法和法律规定的权利，同时必须履行宪法和法律规定的义务
      | VERB model right := NKind.right  -- AI 层级原文：动词短语｜享有宪法和法律规定的权利
        | VERB "享有" =>
            model enjoy : ObjectId := ⟨"cn.constitution.art33.enjoyRight"⟩ =>
              { explanation := "权利分支，不以前已履行义务为前提。" }
        | NOUN .obj condition  -- AI 层级原文：名词短语｜宪法和法律规定的权利
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
            | NOUN .nsubj  -- AI 层级原文：名词短语｜宪法和法律
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm as rightConstitution =>
                    { explanation := "宪法作为规定依据。" }
              | CCONJ "和"
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm as rightLaw =>
                    { explanation := "法律作为规定依据。" }
            | VERB "规定" =>
                model rightPrescription : ObjectId := ⟨"cn.constitution.art33.rightPrescription"⟩ =>
                  { explanation := "核实所主张权利的具体规定。" }
            | PART "的", { explanation := "规定限定权利。", value := .term rightsAndDuties.rightPrescription }
          | NOUN "权利" =>
              model sourcedRight : ObjectId := ⟨"cn.constitution.art33.sourcedRight"⟩ =>
                { explanation := "权利的依据须分别查证，不将履行义务当作前提。" }
      | PUNCT "，"
      | VERB .conj as dutyClause  -- AI 层级原文：动词短语｜同时必须履行宪法和法律规定的义务
        | ADV "同时",
          { explanation := "承接同一公民，不设权利先决条件。", value := .term rightsAndDuties.entitledCitizen }
        | AUX "必须" .aux => model mandatory : NKind := .duty => { explanation := "履行义务具有强制性。" }
        | VERB "履行" =>
            model perform : ObjectId := ⟨"cn.constitution.art33.performDuty"⟩ =>
              { explanation := "义务分支，不以享有一项具体权利为前提。" }
        | NOUN .obj condition  -- AI 层级原文：名词短语｜宪法和法律规定的义务
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜宪法和法律规定的
            | NOUN .nsubj  -- AI 层级原文：名词短语｜宪法和法律
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm as dutyConstitution =>
                    { explanation := "宪法作为规定依据。" }
              | CCONJ "和"
              | NOUN "法律" .conj =>
                  use_term constitutionalSupremacy.nationalLawTerm as dutyLaw =>
                    { explanation := "法律作为规定依据。" }
            | VERB "规定" =>
                model dutyPrescription : ObjectId := ⟨"cn.constitution.art33.dutyPrescription"⟩ =>
                  { explanation := "核实义务的具体规定，与权利依据分别核对。" }
            | PART "的", { explanation := "规定限定义务。", value := .term rightsAndDuties.dutyPrescription }
          | NOUN "义务" =>
              model sourcedDuty : ObjectId := ⟨"cn.constitution.art33.sourcedDuty"⟩ =>
                { explanation := "义务的依据须分别查证，不将享有权利当作前提。" }
        , { description := "「同时」连接同一主体的两类规范，不把先履行义务设为享有权利的条件。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CitizenshipAndRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.History
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

namespace SelectedScope33
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open CitizenshipAndRights

private def states : List FactStatus := [.established,.negated,.undetermined]

private def check33 (epoch : Edition) : Option Bool := do
  let db ← (History.registryFor [article33]).toOption
  let s ← (db.atEdition (article33.key `rightsAndDuties) epoch).toOption
  let region ← (query s `rightsAndDuties.dutyClause).toOption
  let endpoint ← (query s `rightsAndDuties.mandatory).toOption
  guard (endpoint.cursor.modality == some .duty)
  let plan ← (interpret region).toOption
  guard (plan.inputs == [`rightsAndDuties.sourcedDuty])
  guard (states.all fun a =>
    plan.evaluate (fun key =>
      if key == `rightsAndDuties.sourcedDuty then a else
      .undetermined) == a)
  return true
#guard History.supportedEditions.all fun e => check33 e == some true
end SelectedScope33

open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def inputs33 := [GeneralPrinciple.article1,EthnicRelations.article4,RuleOfLaw.article5,PrivateProperty.article13,article33]
private def id33 (n : String) : ObjectId := ⟨"cn.constitution.art33." ++ n⟩
private def state : ObjectId := ⟨"cn-prc"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def nationality : ObjectId := ⟨"cn.constitution.nationality"⟩
private def humanRight : ObjectId := ⟨"cn.constitution.humanRights"⟩
private def law : ObjectId := ⟨"cn.constitution.art5.nationalLaw"⟩
private def constitution : ObjectId := ⟨"cn.constitution.art5.constitution"⟩
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs33 article33).getD []
private def identityFrom33 (articles : List (Article Edition Label Bindings)) (owner field : Lean.Name) (edition : Edition) : Option ObjectId := do
  let db ← (History.registryFor articles).toOption
  let s ← (db.atEdition (article33.key owner) edition).toOption
  let hit ← (query s field).toOption
  hit.cursor.objectId.toOption
-- The two occurrences resolve the same Article1 term; unrelated Articles4/5/13
-- are not needed to authenticate either of these two precise identity reads.
private def identity33 := identityFrom33 [GeneralPrinciple.article1,article33]
private theorem citizenshipCountryExact33 : identity33 `equalBeforeLaw `equalBeforeLaw.citizenshipCountry .enacted1982 = some state := by decide +kernel
private theorem citizenshipStateExact33 : identity33 `defineCitizenship `defineCitizenship.citizenshipState .enacted1982 = some state := by decide +kernel
example : identity33 `equalBeforeLaw `equalBeforeLaw.citizenshipCountry .enacted1982 =
    identity33 `defineCitizenship `defineCitizenship.citizenshipState .enacted1982 :=
  citizenshipCountryExact33.trans citizenshipStateExact33.symm
#guard History.supportedEditions.all fun e => identity33 `equalBeforeLaw `equalBeforeLaw.citizenshipCountry e == some state &&
  identity33 `defineCitizenship `defineCitizenship.citizenshipState e == some state &&
  identityFrom33 inputs33 `equalBeforeLaw `equalBeforeLaw.citizenshipCountry e == some state &&
  identityFrom33 inputs33 `defineCitizenship `defineCitizenship.citizenshipState e == some state
#guard sentences.length == 20
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def rights := sentences.filter (fun row => row.source.quotation.startsWith "任何")
#guard rights.map (·.source.provision.paragraph) == ["3", "3", "3", "3", "4", "4"]
#guard ((sentences.filter (fun row => row.source.quotation.startsWith "国家")).map (·.source.provision.edition)) == ["2004-03-14","2018-03-11"]
private def recognition33 (time : Nat) (who nation category : ObjectId) (force : FactStatus)
    (observe : FactRole → FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let modal ← (query s `defineCitizenship.definitionKind).toOption
  let country ← (query s `defineCitizenship.citizenshipState).toOption
  let kind ← (query s `defineCitizenship.citizenClass).toOption
  let nationId ← country.cursor.objectId.toOption
  let categoryId ← kind.cursor.objectId.toOption
  guard (modal.cursor.modality == some .definition && nationId == state && categoryId == citizen)
  let demands ← (root.locatedConditionDemands time who).toOption
  guard (demands.demands.length == 2)
  if nationId != nation || categoryId != category then return .negated
  return demands.evaluate force (demands.demands.map fun (_,k) => (k,observe k.role))).getD .undetermined
private def recognition := recognition33 2018 ⟨"case.person"⟩
#guard recognition state citizen .established (fun _ => .undetermined) == .undetermined
private def equalityFrame33 (person event : ObjectId) : Option (FactKey ObjectId × FactKey ObjectId) := do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `equalBeforeLaw) .amended2018).toOption
  let root ← (query s `equalBeforeLaw).toOption
  let h ← (query s `equalBeforeLaw.equalityKind).toOption
  let p ← h.cursor.predicateContentFor none |>.toOption
  let modal ← (query s `equalBeforeLaw.equality).toOption
  guard (p.object.isNone && p.modal.any (fun m => m.id == modal.id && m.modality == some .right))
  let [scope] := p.obliques | none
  let (_,target) ← scope.adposition .obl
  let (treatment,qualifiers) ← target.qualifiedConditionObject.toOption
  let [source] := qualifiers | none
  let demands ← (root.locatedConditionDemands event person).toOption
  let [(_,member)] := demands.demands | none
  return (member,⟨s.record.site,h.id,event,.qualifiedRelation person (← h.cursor.objectId.toOption) source.member.identity treatment.identity⟩)
#guard (equalityFrame33 ⟨"case.person"⟩ ⟨"case.treatment"⟩).isSome
private def rightsDemand33 {T : Type} (edition : Edition) (event : T) : Option (List (FactKey T)) := do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `respectHumanRights) edition).toOption
  let shared ← (query s `respectHumanRights.protection).toOption
  let rows ← [`respectHumanRights.respect,`respectHumanRights.protect].mapM fun field => do
    let h ← (query s field).toOption
    let p ← h.cursor.predication.toOption
    guard (p.modal.any (fun m => m.id == shared.id && m.modality == some .duty))
    let keys ← (p.participationDemands event).toOption
    let [key] := keys | none
    let .participation actual := key.role | none
    guard (actual.subject.identity == .object state && actual.target.identity == humanRight && actual.predicate.occurrence == h.id)
    return key
  return rows
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999].all (fun e => (rightsDemand33 e (⟨"event"⟩ : ObjectId)).isNone)
#guard [Edition.amended2004,.amended2018].all fun e => (rightsDemand33 e (⟨"event"⟩ : ObjectId)).any (fun rows => rows.length == 2)
private def rightsRows33 (party : ObjectId) (scope : FactStatus)
    (observe : ParticipationEvidence → FactStatus) : Option (List (ObjectId × FactStatus)) := do
  let keys ← rightsDemand33 .amended2018 (⟨"event"⟩ : ObjectId)
  keys.mapM fun key => do
    let .participation actual := key.role | none
    let act ← actual.predicate.identity
    let report ← key.participationReport (scope.and (.ofBool (.object party == actual.subject.identity))) [(key,observe actual)]
    return (act,report.applicability.and report.observed)

-- An existential applies only to selecting which actual duty is asked
-- about; each row remains independent and never certifies another duty's
-- fulfillment. This replaces the old condition-shaped actor/action lookup.
#guard
  let statuses := [FactStatus.established,.negated,.undetermined]
  statuses.all fun scope => statuses.all fun respect => statuses.all fun protect =>
    let rows := rightsRows33 state scope
      (fun frame => if frame.predicate.identity == some (id33 "respectHumanRights") then respect
        else if frame.predicate.identity == some (id33 "protectHumanRights") then protect else .undetermined)
    rows == some [((id33 "respectHumanRights"),scope.and respect),
      ((id33 "protectHumanRights"),scope.and protect)] &&
    rows.map (fun actual => FactStatus.any (actual.map Prod.snd)) == some (scope.and (respect.or protect))


open CnLaw.Objects

private def termCheck33 (owner field : Lean.Name) (spelling : String) (exported : Bool) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key owner) .amended2018).toOption
  if exported then return ((s.term field).toOption.any (·.spelling == spelling))
  let hit ← (query s field).toOption
  let [name] := hit.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let origin ← (hit.cursor.resolve name).toOption
  return hit.cursor.spelling == spelling && origin.origin.spelling == spelling && hit.node.row.exports.isEmpty).getD false
#guard termCheck33 `defineCitizenship `defineCitizenship.citizenClass "公民" false
#guard termCheck33 `defineCitizenship `defineCitizenship.nationalityTerm "国籍" true
#guard termCheck33 `respectHumanRights `respectHumanRights.humanRightsTerm "人权" true
-- Independent source operands cannot be swapped or satisfy each other.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let demand ← (root.locatedConditionDemands (4 : Nat) ⟨"case.binding"⟩).toOption
  let person ← demand.demands.lookup `defineCitizenship.person
  let nation ← demand.demands.lookup `defineCitizenship.nationality
  let .qualifiedMembership _ category _ := person.role | none
  let .qualifiedCondition _ pred obj qualifications := nation.role | none
  return category.identity == id33 "person" && pred.identity == some (id33 "holdsNationality") && obj.identity == nationality &&
    qualifications.any (fun q => q.member.identity == state) && person.read [(person,.established),(nation,.negated)] == .established &&
    nation.read [(person,.established),(nation,.negated)] == .negated && nation.read [({nation with instanceId := 5},.negated)] == .undetermined).getD false
#guard recognition state citizen .established (fun _ => .established) == .established
#guard recognition state citizen .established (fun role => match role with | .qualifiedCondition .. => .undetermined | _ => .established) == .undetermined
#guard recognition ⟨"not-PRC"⟩ citizen .established (fun _ => .established) == .negated

private def responsibility (party action : ObjectId) (scope : FactStatus) (evidence : ObjectId → FactStatus) :=
  (rightsRows33 party scope (fun frame => if frame.predicate.identity == some action then evidence frame.target.identity else .negated)).map (fun rows => FactStatus.any (rows.map Prod.snd))
#guard responsibility (state) (id33 "respectHumanRights") .established
  (fun key => if key == (humanRight) then .established else .negated) == some .established
#guard responsibility (state) (id33 "protectHumanRights") .established
  (fun key => if key == (humanRight) then .undetermined else .established) == some .undetermined
#guard responsibility (state) ⟨"other-act"⟩ .established
  (fun _ => .established) == some .negated

-- A selected rule gets its genuine predicate, the object-relative
-- prescription and the latter's actual legal source members. No law author
-- has to declare a second table of matching ObjectIds.
private def prescribedFrame33 (duty : Bool) :
    Option (ObjectId × ObjectId × ObjectId × List ObjectId) := do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `rightsAndDuties) .amended2018).toOption
  let verb := if duty then `rightsAndDuties.perform else `rightsAndDuties.enjoy
  let p ← (← (Static.query s verb).toOption).cursor.predication.toOption
  let item ← p.object.nominalHead.toOption
  let acl ← p.object.role .acl
  let sources ← (← acl.role .nsubj).coordination
  let instruments ← sources.members.mapM fun member => member.objectId.toOption
  let prescription := if duty then `rightsAndDuties.dutyPrescription else `rightsAndDuties.rightPrescription
  let basis := (← (Static.query s prescription).toOption).cursor
  guard (acl.node.start ≤ basis.id && basis.id < acl.id)
  return (← p.predicate.identity, ← item.identity, ← basis.identity, instruments)

private def activity33 (duty : Bool) (scope : FactStatus)
    (subject : ObjectId → FactStatus) (observe : ObjectId → FactStatus) : FactStatus :=
  (do
    let db ← (History.registryFor inputs33).toOption
    let s ← (db.atEdition (article33.key `rightsAndDuties) .amended2018).toOption
    let holder ← (← (Static.query s `rightsAndDuties.entitledCitizen).toOption).cursor.identity
    let branch := if duty then `rightsAndDuties.dutyClause else `rightsAndDuties.right
    let plan ← (Static.interpret (← (Static.query s branch).toOption)).toOption
    let slot := if duty then `rightsAndDuties.sourcedDuty else `rightsAndDuties.sourcedRight
    let content ← (← (Static.query s slot).toOption).cursor.identity
    ScopeEvidence.observe plan (scope.and (subject holder)) [(slot,observe content)]).getD .undetermined

private def prescribedAt33 (duty : Bool) (scope : FactStatus) (person item : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  (do
    let (act, _, prescription, _) ← prescribedFrame33 duty
    return activity33 duty scope (classify person) (fun _ => basis person item act prescription)).getD .undetermined

private def prescribedUnder33 (duty : Bool) (scope : FactStatus) (person item instrument : ObjectId)
    (classify : ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus :=
  (do
    let (_, _, _, sources) ← prescribedFrame33 duty
    return Observation.onMember sources instrument fun actual =>
      prescribedAt33 duty scope person item classify (basis actual)).getD .undetermined

#guard prescribedFrame33 false == some ((id33 "enjoyRight"), (id33 "sourcedRight"),
  (id33 "rightPrescription"), [(constitution),(law)])
#guard prescribedFrame33 true == some ((id33 "performDuty"), (id33 "sourcedDuty"),
  (id33 "dutyPrescription"), [(constitution),(law)])
#guard activity33 false .established (fun key => if key == (id33 "sourcedDuty") then .negated else .established)
  (fun key => if key == (id33 "sourcedDuty") then .negated else .established) == .established
#guard activity33 true .established (fun key => if key == (id33 "sourcedRight") then .negated else .established)
  (fun key => if key == (id33 "sourcedRight") then .negated else .established) == .established

private def recognizedPerson : ObjectId := ⟨"case.person"⟩
private def otherPerson : ObjectId := ⟨"case.other-person"⟩
private def datedCitizenship (certified : ObjectId) (atTime : Nat) (status : FactStatus) := (show Option FactStatus from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .amended2018).toOption
  let root ← (query s `defineCitizenship).toOption
  let requested ← (root.locatedConditionDemands (2018 : Nat) recognizedPerson).toOption
  let recorded ← (root.locatedConditionDemands atTime certified).toOption
  let member ← requested.demands.lookup `defineCitizenship.person
  let relation ← recorded.demands.lookup `defineCitizenship.nationality
  return requested.evaluate .established [(member,.established),(relation,status)]).getD .undetermined

#guard datedCitizenship recognizedPerson 2018 .established == .established
#guard datedCitizenship recognizedPerson 2017 .established == .undetermined
#guard datedCitizenship otherPerson 2018 .established == .undetermined
#guard prescribedAt33 false .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == (id33 "performDuty") && basis == (id33 "dutyPrescription") then .established else .undetermined)
  == .undetermined
#guard prescribedAt33 true .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == (id33 "performDuty") && basis == (id33 "dutyPrescription") then .established else .undetermined)
  == .established

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs33 article33 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    if site.source.quotation.startsWith "凡" then
      groups.contains ["凡", "具有中华人民共和国国籍的", "人"] && groups.contains ["都", "是", "中华人民共和国公民"]
    else if site.source.quotation.startsWith "中华人民共和国" then
      groups.contains ["在法律面前", "一律", "平等"]
    else if site.source.quotation.startsWith "国家" then
      groups.contains ["尊重和保障", "人权"]
    else
      groups.contains ["享有宪法和法律规定的权利", "，", "同时必须履行宪法和法律规定的义务"] &&
      groups.contains ["宪法和法律规定的", "权利"] && groups.contains ["宪法和法律规定的", "义务"])).isSome

private def citizenEvidence (person kind : ObjectId) : FactStatus :=
  if person == recognizedPerson && kind == (citizen) then
    .established else .undetermined

private def equalityAt (person : ObjectId) (status : FactStatus) : FactStatus := (show Option FactStatus from do
  let (member,comparison) ← equalityFrame33 person ⟨"case.treatment"⟩
  let .qualifiedMembership actual category qualifiers := member.role | none
  let .qualifiedRelation actual2 relation source treatment := comparison.role | none
  guard (actual == person && actual2 == person && qualifiers.any (fun q => q.member.identity == state) && source == law &&
    relation == id33 "equalBeforeLaw" && treatment == id33 "legalTreatment")
  return (member.read [(member,citizenEvidence person category.identity)]).and (comparison.read [(comparison,status)])).getD .undetermined
#guard [.established, .negated, .undetermined].all fun status =>
  equalityAt recognizedPerson status == status && datedCitizenship recognizedPerson 2018 status == status
#guard equalityAt otherPerson .established == .undetermined

-- 无公民身份证据仍可独立查询人权职责。一个行为的证据不能替代另一行为。
private structure HumanRightsCase33 where
  holder : ObjectId
  claim : ObjectId
  deriving DecidableEq
private def humanFacts (second : FactStatus) := (show Option (List (ObjectId × FactStatus)) from do
  let recorded : HumanRightsCase33 := ⟨otherPerson,⟨"case.claim"⟩⟩
  let keys ← rightsDemand33 .amended2018 recorded
  let facts ← keys.mapM fun k => do
    let .participation actual := k.role | none
    guard (actual.subject.identity == .object state && actual.target.identity == humanRight)
    return (k,if actual.predicate.identity == some (id33 "respectHumanRights") then .established else second)
  let wrong ← rightsDemand33 .amended2018 {recorded with holder := recognizedPerson}
  let wrongClaim ← rightsDemand33 .amended2018 {recorded with claim := ⟨"other.claim"⟩}
  guard ((wrong ++ wrongClaim).all (fun key => key.read facts == .undetermined))
  keys.mapM fun k => do
    let .participation actual := k.role | none
    let predicate ← actual.predicate.identity
    return (predicate,k.read facts))
#guard [.established,.negated,.undetermined].all fun status =>
  humanFacts status == some [((id33 "respectHumanRights"),.established),((id33 "protectHumanRights"),status)]
#guard responsibility ⟨"other"⟩ (id33 "protectHumanRights") .established (fun _ => .established) == some .negated

#guard (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `respectHumanRights) .amended2018).toOption
  let hit ← (query s `respectHumanRights.humanRight).toOption
  let changed := s.record.tree.rows.zipIdx.map fun (row,i) => if i == hit.id then
    {row with grammar := {row.grammar with dependency := some .obl}} else row
  let cert ← certify changed
  return cert.index.text == s.record.tree.index.text && !validate s s.record.site changed).getD false
-- Identical default identity does not authorize a different source term.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `respectHumanRights) .amended2004).toOption
  let h ← (query s `respectHumanRights.responsibleState).toOption
  let other ← (db.atEdition (article33.key `defineCitizenship) .amended2004).toOption
  let q ← (query other `defineCitizenship.citizenshipState).toOption
  let [name] := h.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let [proper] := q.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let actor ← (h.cursor.resolve name).toOption
  let actual ← (q.cursor.resolve proper).toOption
  return actor.origin.identity == actual.origin.identity && name != proper && (h.cursor.resolve proper).toOption.isNone &&
    (db.atEdition (article33.key `respectHumanRights) .amended1999).toOption.isNone &&
    (responsibility state ⟨"fixture.unrelated"⟩ .established (fun _ => .established)) == some .negated).getD false

private def rightEvidence (sourceId person item action basis : ObjectId) : FactStatus :=
  if sourceId == (law) && person == recognizedPerson &&
     item == ⟨"case.item"⟩ && action == (id33 "enjoyRight") && basis == (id33 "rightPrescription")
  then .established else .undetermined
private def claimUnder (sourceId : ObjectId) :=
  prescribedUnder33 false .established recognizedPerson ⟨"case.item"⟩ sourceId citizenEvidence rightEvidence
#guard claimUnder (law) == .established
#guard claimUnder (constitution) == .undetermined
#guard claimUnder ⟨"other"⟩ == .negated
#guard prescribedUnder33 true .established recognizedPerson ⟨"case.item"⟩
  (law) citizenEvidence rightEvidence == .undetermined
#guard prescribedUnder33 true .established recognizedPerson ⟨"case.item"⟩
  (constitution) citizenEvidence
  (fun sourceId person item act basis => .ofBool (sourceId == (constitution) &&
    person == recognizedPerson && item == ⟨"case.item"⟩ && act == (id33 "performDuty") &&
    basis == (id33 "dutyPrescription"))) == .established

-- Same sentence and spelling, two distinct occurrences. The deliberately
-- different value tests selection only and is not an interpretation of law.
-- Two actual distinct same-edition uses of the same proper name. No
-- arbitrary alternative is declared for either source occurrence.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .enacted1982).toOption
  let a ← (query s `defineCitizenship.nationalityState).toOption
  let b ← (query s `defineCitizenship.citizenshipState).toOption
  let [name] := a.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
  let aa ← (a.cursor.resolve name).toOption
  let bb ← (b.cursor.resolve name).toOption
  let other ← (db.atEdition (article33.key `defineCitizenship) .amended1988).toOption
  return a.id != b.id && a.cursor.spelling == b.cursor.spelling && aa.targetKey == bb.targetKey && aa.origin.id == bb.origin.id &&
    aa.origin.identity == some state && bb.origin.identity == some state &&
    (a.cursor.resolveIn name db (.unique other.edition other.ref)).toOption.isNone &&
    (a.cursor.referents (some `fixture)).toOption.isNone && (b.cursor.referents (some `fixture)).toOption.isNone &&
    (prepare (s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == b.id then {row with names := `defineCitizenship.nationalityState :: row.names} else row)).isNone).getD false

-- Compare the independently requested source operand observations with
-- the same native condition plan, including unknown evidence.
#guard (show Option Bool from do
  let db ← (History.registryFor inputs33).toOption
  let s ← (db.atEdition (article33.key `defineCitizenship) .enacted1982).toOption
  let root ← (query s `defineCitizenship).toOption
  let demand ← (root.locatedConditionDemands (0 : Nat) ⟨"case.person"⟩).toOption
  let person ← demand.demands.lookup `defineCitizenship.person
  let nationality ← demand.demands.lookup `defineCitizenship.nationality
  let states := [FactStatus.established,.negated,.undetermined]
  return states.all fun a => states.all fun b => demand.evaluate .established [(person,a),(nationality,b)] == a.and b).getD false

#guard (History.registryFor inputs33).toOption.any fun db =>
  History.supportedEditions.all fun e =>
    (db.atEdition (article33.key `rightsAndDuties) e).toOption.any fun s =>
      (do
        let holder := (← (Static.query s `rightsAndDuties.entitledCitizen).toOption).cursor
        guard ((← holder.identity).key == "cn.constitution.citizen")
        let states : List FactStatus := [.established,.negated,.undetermined]
        for (branch,endpoint,slot,other,kind) in
            [(`rightsAndDuties.right,`rightsAndDuties.right,`rightsAndDuties.sourcedRight,
                `rightsAndDuties.sourcedDuty,NKind.right),
             (`rightsAndDuties.dutyClause,`rightsAndDuties.mandatory,`rightsAndDuties.sourcedDuty,
                `rightsAndDuties.sourcedRight,NKind.duty)] do
          let part ← (Static.query s branch).toOption
          let modal ← (Static.query s endpoint).toOption
          guard (modal.cursor.modality == some kind && holder.id < part.node.start)
          let plan ← (Static.interpret part).toOption
          for who in states do
            for observed in states do
              guard ((ScopeEvidence.observe plan who [(other,observed)]).isNone &&
                ScopeEvidence.observe plan who [(slot,observed)] == some (who.and observed))
        return true : Option Bool) == some true

#guard
  let states : List FactStatus := [.established, .negated, .undetermined]
  states.all fun citizen => states.all fun right => states.all fun duty =>
    let read := fun (k : ObjectId) => if k.key == "cn.constitution.citizen" then citizen
      else if k.key == "cn.constitution.art33.sourcedRight" then right
      else if k.key == "cn.constitution.art33.sourcedDuty" then duty else .undetermined
    activity33 false .established read read == citizen.and right &&
      activity33 true .established read read == citizen.and duty

CNLAW-END-TESTS -/
