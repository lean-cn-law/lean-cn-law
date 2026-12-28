import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：公民身份、平等和人权

国籍证据、公民身份的适用、公民平等和国家人权职责分别记录。
2004 年新增第三款，原权利义务句顺移而未改，不把人权职责限制为公民专属。
-/
namespace CnLaw.Semantics.Constitution.CitizenshipAndRights

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article33
  retained_from .enacted1982
  where
  | S defineCitizenship source 33 "1"  -- AI 层级原文：句子｜凡具有中华人民共和国国籍的人都是中华人民共和国公民。
    | NOUN model recognition := defineCitizenship.definitionKind condition  -- AI 层级原文：名词短语｜凡具有中华人民共和国国籍的人
      | ADV "凡", { explanation := "凡指符合后述条件的人。", value := .term defineCitizenship.person }
      | VERB .adjunction condition nationality  -- AI 层级原文：动词短语·修饰｜具有中华人民共和国国籍的
        | VERB "具有" =>
            model hasNationality : ObjectId := ⟨"cn.constitution.art33.holdsNationality"⟩ =>
              { explanation := "只以同一人的有效国籍作为本款认定的关系。" }
        | NOUN  -- AI 层级原文：名词短语｜中华人民共和国国籍
          | PROPN "中华人民共和国" => use_term stateNature.prcTerm as nationalityState =>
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
      | AUX "是" => model definitionKind : NKind := .definition => { explanation := "国籍判定公民身份。" }
      | NOUN  -- AI 层级原文：名词短语｜中华人民共和国公民
        | PROPN "中华人民共和国" => use_term stateNature.prcTerm as citizenshipState =>
            { explanation := "公民身份所属国家。" }
        | NOUN "公民" =>
            use_term protectListedOwnership.citizenTerm =>
              model citizenClass := protectListedOwnership.citizen =>
                { explanation := "原有公民标识在这里取得国籍定义，不另造同名类别。" }
      , { description := "国籍已证成即可依本定义确认公民身份；缺乏国籍资料不证明没有国籍，也不由本句确定取得或丧失程序。未通过本定义确认不是反向认定非公民。",
          formalization := fun node =>
            model recognizeFrom : (ObjectId → ObjectId → Observation.ScopeEvidence FactStatus) :=
              (fun country category inScope evidence =>
                Observation.onMember [(defineCitizenship.nationalityState, defineCitizenship.citizenClass)]
                  (country, category) fun _ =>
                    Observation.onMember [defineCitizenship.citizenshipState] country fun _ =>
                      defineCitizenship.recognition.activeStatus
                        (inScope, Observation.read defineCitizenship.nationality evidence,
                         Observation.read defineCitizenship.person evidence)) =>
            model recognizeAt :=
              (fun (Time : Type) (instant : Time) who scope classify nationalityRecord =>
                Observation.subjectQualificationAt defineCitizenship.recognition Prod.swap
                  defineCitizenship.person
                  (defineCitizenship.nationalityState, defineCitizenship.hasNationality, defineCitizenship.nationality)
                  instant who scope classify nationalityRecord) => node }
    | PUNCT "。"

  | S equalBeforeLaw source 33 "2"  -- AI 层级原文：句子｜中华人民共和国公民在法律面前一律平等。
    model equality := NKind.right
    | NOUN condition equalityCitizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" => use_term stateNature.prcTerm as citizenshipCountry =>
          { explanation := "本国公民适用平等保障。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model equalityCitizen := protectListedOwnership.citizen =>
              { explanation := "复用第十三条的公民类别，身份判断依第一款。" }
    | ADJ  -- AI 层级原文：形容词短语｜在法律面前一律平等
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜在法律面前
        | ADP "在", { explanation := "限定法律面前的待遇。", value := .term equalBeforeLaw.lawContext }
        | NOUN  -- AI 层级原文：名词短语｜法律面前
          | NOUN "法律" =>
              model lawContext := constitutionalSupremacy.nationalLaw =>
                { explanation := "平等的语境是法律，不代替核查具体待遇。" }
          | NOUN "面前" =>
              model legalTreatment : ObjectId := ⟨"cn.constitution.art33.legalTreatment"⟩ =>
                { explanation := "说明平等适用的法律语境，不等同于个案待遇已经相同。" }
      | ADV "一律", { explanation := "平等适用于全体该国公民。", value := .term equalBeforeLaw.equalityKind }
      | ADJ "平等" =>
          model equalityKind : ObjectId := ⟨"cn.constitution.art33.equalBeforeLaw"⟩ =>
            { explanation := "法律面前的平等，不由条文推出个案待遇已经相同。" }
      , { description := "确认公民在法律面前的平等保障，不从形式分类反推具体待遇已经相同。",
          formalization := fun node =>
            model equalityFor : Observation.MemberQualification :=
              (Observation.qualifiedMember equalBeforeLaw.equality
                (fun _ => [equalBeforeLaw.equalityKind]) equalBeforeLaw.equalityCitizen) =>
            model equalityInLegalContext :=
              (fun (who context : ObjectId) (scope : FactStatus) (classify : ObjectId → _) legalContext =>
                equalityFor equalBeforeLaw.equalityKind
                  (scope.and (Observation.read (context, equalBeforeLaw.lawContext, equalBeforeLaw.legalTreatment) legalContext))
                  (classify who)) =>
            model equalityForCitizen :=
              (fun who context scope (classify : ObjectId → _) =>
                equalityInLegalContext who context scope (classify equalBeforeLaw.citizenshipCountry)) => node }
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
      | VERB .conj model duty := rightsAndDuties.mandatory  -- AI 层级原文：动词短语｜同时必须履行宪法和法律规定的义务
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
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«033-CitizenshipAndRights»

open CnLaw CnLaw.Organization CnLaw.Syntax CnLaw.Objects
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CitizenshipAndRights

private def sentences := article33.reviewProjection.get.sentences
example : CnLaw.Semantics.Constitution.CitizenshipAndRights.equalBeforeLaw.citizenshipCountry =
    CnLaw.Semantics.Constitution.CitizenshipAndRights.defineCitizenship.citizenshipState := rfl

#guard sentences.length == 20
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def rights := sentences.filter (·.legacyDeclarationKey == `rightsAndDuties)
#guard rights.map (·.source.provision.paragraph) == ["3", "3", "3", "3", "4", "4"]
#guard ((sentences.filter (·.legacyDeclarationKey == `respectHumanRights)).map (·.source.provision.edition))
  == ["2004-03-14", "2018-03-11"]

#guard defineCitizenship.recognition.effect == .definition
#guard defineCitizenship.recognition.activeStatus (.established, .established, .undetermined)
  == .undetermined
#guard equalBeforeLaw.equality.effect == .right
#guard equalBeforeLaw.equality.activeStatus (.established, .established) == .established

#guard respectHumanRights.protection == .duty
#guard respectHumanRights.frames.map (·.predicate) ==
  [some respectHumanRights.respect,some respectHumanRights.protect]
#guard respectHumanRights.frames.all (fun frame =>
  frame.subjectBinding?.bind (·.value) == some respectHumanRights.responsibleState &&
    frame.scopedModalities.map (·.value) == [.duty] &&
    frame.membersAt? .obj == some [respectHumanRights.humanRight])
#guard [Edition.enacted1982,.amended1988,.amended1993,.amended1999].all
  (fun edition => (respectHumanRights.frames.queryAt edition).isNone)
#guard [Edition.amended2004,.amended2018].all fun edition =>
  (respectHumanRights.frames.queryAt edition).any fun q => q.value == respectHumanRights.frames

private def rightsRows33 (party : ObjectId) (scope : FactStatus)
    (observe : SourcePredicateFrame → SourceBinding (Option ObjectId) → FactStatus) :
    Option (List (ObjectId × FactStatus)) := do
  let rows ← (respectHumanRights.frames.query.evaluate
    (PredicateMemberCase.mk party (.dependency .obj) observe (some scope))).toOption
  rows.mapM fun (frame,members) => do
    let act ← frame.predicate
    let [member] := members | none
    return (act,member.status)

-- An existential applies only to selecting which actual duty is asked
-- about; each row remains independent and never certifies another duty's
-- fulfillment. This replaces the old condition-shaped actor/action lookup.
#guard
  let statuses := [FactStatus.established,.negated,.undetermined]
  statuses.all fun state => statuses.all fun respect => statuses.all fun protect =>
    let rows := rightsRows33 respectHumanRights.responsibleState state
      (fun frame _ => if frame.predicate == some respectHumanRights.respect then respect
        else if frame.predicate == some respectHumanRights.protect then protect else .undetermined)
    rows == some [(respectHumanRights.respect,state.and respect),
      (respectHumanRights.protect,state.and protect)] &&
    rows.map (fun actual => FactStatus.any (actual.map Prod.snd)) == some (state.and (respect.or protect))

#guard rightsAndDuties.right.activeStatus (.established, (fun _ => .established), .established)
  == .established
#guard rightsAndDuties.duty.activeStatus (.established, (fun _ => .established), .undetermined)
  == .undetermined

open CnLaw.Objects

#guard defineCitizenship.termEntries.get.any (fun row => !row.declaresTerm && row.spelling == "公民")
#guard defineCitizenship.termEntries.get.any (fun row => row.declaresTerm && row.spelling == "国籍")
#guard respectHumanRights.termEntries.get.any (fun row => row.declaresTerm && row.spelling == "人权")

-- Keeping one claimant and instant is independent of which condition slot
-- the supplied interpretation uses. An asymmetric rule exposes a swap.
private def typedWitnessRule : CnLaw.RulePair.Rule (FactStatus × FactStatus × FactStatus) Unit FactStatus :=
  ⟨fun (scope, first, _) => scope.and first, fun _ => .negated, ()⟩

#guard
  let person : ObjectId := ⟨"case.binding"⟩
  let readRecord (day : Nat) (who state act kind : ObjectId) :=
    if day == 4 && who == person &&
      (state, act, kind) == (defineCitizenship.nationalityState,
        defineCitizenship.hasNationality, defineCitizenship.nationality)
    then FactStatus.negated else .undetermined
  let readPerson who kind := FactStatus.ofBool (who == person && kind == defineCitizenship.person)
  let check order day := CnLaw.Syntax.Observation.subjectQualificationAt typedWitnessRule
    order defineCitizenship.person
    (defineCitizenship.nationalityState, defineCitizenship.hasNationality, defineCitizenship.nationality)
    day person .established readPerson readRecord
  check id 4 == .established && check Prod.swap 4 == .negated && check Prod.swap 5 == .undetermined

private def recognition := defineCitizenship.model.expected.recognizeFrom
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun _ => .established) == .established
#guard recognition defineCitizenship.nationalityState defineCitizenship.citizenClass .established
  (fun key => if key == defineCitizenship.nationality then .undetermined else .established) == .undetermined
#guard recognition ⟨"not-PRC"⟩ defineCitizenship.citizenClass .established
  (fun _ => .established) == .negated

private def responsibility (party action : ObjectId) (scope : FactStatus) (evidence : ObjectId → FactStatus) :=
  (rightsRows33 party scope (fun frame member =>
    if frame.predicate == some action then member.value.map evidence |>.getD .undetermined
    else .negated)).map (fun rows => FactStatus.any (rows.map Prod.snd))
#guard responsibility respectHumanRights.responsibleState respectHumanRights.respect .established
  (fun key => if key == respectHumanRights.humanRight then .established else .negated) == some .established
#guard responsibility respectHumanRights.responsibleState respectHumanRights.protect .established
  (fun key => if key == respectHumanRights.humanRight then .undetermined else .established) == some .undetermined
#guard responsibility respectHumanRights.responsibleState ⟨"other-act"⟩ .established
  (fun _ => .established) == some .negated

-- A selected rule gets its genuine predicate, the object-relative
-- prescription and the latter's actual legal source members. No law author
-- has to declare a second table of matching ObjectIds.
private def prescribed33 (duty : Bool) := if duty then rightsAndDuties.duty.query else rightsAndDuties.right.query

private def prescribedFrame33 (duty : Bool) :
    Option (ObjectId × ObjectId × ObjectId × List ObjectId) := do
  let q := prescribed33 duty
  let frame ← q.tree.predicateFrameFor? (sourceNode q.name)
  let action ← frame.predicate
  let arg ← frame.argumentAt? .obj
  let [member] := arg.nominalStructure | none
  let head ← member.headBinding
  let item ← head.value
  let [edge] := member.attachments.filter (·.role == .acl) | none
  let group ← q.tree.nominalPredicateGroup? head edge.role edge.attachment
  let [relative] := group.predicates | none
  let prescription ← relative.predicate
  let instruments ← relative.membersAt? .nsubj
  return (action, item, prescription, instruments)

private def activity33 (duty : Bool) (scope : FactStatus)
    (subject : ObjectId → FactStatus) (observe : ObjectId → FactStatus) : FactStatus :=
  ((do
    let q := prescribed33 duty
    let (_, item, _, _) ← prescribedFrame33 duty
    let slot := if duty then `sourcedDuty else `sourcedRight
    let result ← (q.tree.queryRule (evidence := .withSubject (.tuple slot []))
      q.model q.field scope (subject, observe item)).toOption
    return result.status) : Option FactStatus).getD .undetermined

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

#guard prescribedFrame33 false == some (rightsAndDuties.enjoy, rightsAndDuties.sourcedRight,
  rightsAndDuties.rightPrescription, [rightsAndDuties.rightConstitution,rightsAndDuties.rightLaw])
#guard prescribedFrame33 true == some (rightsAndDuties.perform, rightsAndDuties.sourcedDuty,
  rightsAndDuties.dutyPrescription, [rightsAndDuties.dutyConstitution,rightsAndDuties.dutyLaw])
#guard activity33 false .established (fun key => if key == rightsAndDuties.sourcedDuty then .negated else .established)
  (fun key => if key == rightsAndDuties.sourcedDuty then .negated else .established) == .established
#guard activity33 true .established (fun key => if key == rightsAndDuties.sourcedRight then .negated else .established)
  (fun key => if key == rightsAndDuties.sourcedRight then .negated else .established) == .established

private def recognizedPerson : ObjectId := ⟨"case.person"⟩
private def otherPerson : ObjectId := ⟨"case.other-person"⟩
private def datedCitizenship (certified : ObjectId) (atTime : Nat) (status : FactStatus) :=
  defineCitizenship.recognizeAt Nat 2018 recognizedPerson .established
    (fun id kind => if id == recognizedPerson && kind == defineCitizenship.person then .established else .negated)
    (fun time person nation relation category =>
      if time == atTime && person == certified && nation == defineCitizenship.nationalityState &&
         relation == defineCitizenship.hasNationality && category == defineCitizenship.nationality then status else .undetermined)

#guard datedCitizenship recognizedPerson 2018 .established == .established
#guard datedCitizenship recognizedPerson 2017 .established == .undetermined
#guard datedCitizenship otherPerson 2018 .established == .undetermined
#guard prescribedAt33 false .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .undetermined
#guard prescribedAt33 true .established recognizedPerson otherPerson (fun _ _ => .established)
  (fun _ _ act basis =>
    if act == rightsAndDuties.perform && basis == rightsAndDuties.dutyPrescription then .established else .undetermined)
  == .established

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ CnLaw.Syntax.Tree.tokens)
  if row.source.quotation.startsWith "凡" then
    groups.contains ["凡", "具有中华人民共和国国籍的", "人"] &&
    groups.contains ["都", "是", "中华人民共和国公民"]
  else if row.source.quotation.startsWith "中华人民共和国" then
    groups.contains ["在法律面前", "一律", "平等"]
  else if row.source.quotation.startsWith "国家" then
    groups.contains ["尊重和保障", "人权"]
  else
    groups.contains ["享有宪法和法律规定的权利", "，", "同时必须履行宪法和法律规定的义务"] &&
    groups.contains ["宪法和法律规定的", "权利"] && groups.contains ["宪法和法律规定的", "义务"]

private def citizenEvidence (person kind : ObjectId) : FactStatus :=
  if person == recognizedPerson && kind == PrivateProperty.protectListedOwnership.citizen then
    .established else .undetermined

private def equalityAt (person : ObjectId) (status : FactStatus) :=
  equalBeforeLaw.equalityForCitizen person ⟨"case.treatment"⟩ .established
    (fun country id kind => if country == GeneralPrinciple.stateNature.subject then
      citizenEvidence id kind else .undetermined)
    (fun context law treatment =>
      if context == ⟨"case.treatment"⟩ && law == RuleOfLaw.constitutionalSupremacy.nationalLaw &&
        treatment == equalBeforeLaw.legalTreatment then status else .undetermined)
#guard [.established, .negated, .undetermined].all fun status =>
  equalityAt recognizedPerson status == status && datedCitizenship recognizedPerson 2018 status == status
#guard equalityAt otherPerson .established == .undetermined

-- 无公民身份证据仍可独立查询人权职责。一个行为的证据不能替代另一行为。
private def humanFacts (second : FactStatus) :=
  let evidence := fun actor act holder kind claim =>
    if actor == GeneralPrinciple.stateNature.subject && holder == otherPerson &&
       kind == respectHumanRights.humanRight && claim == (⟨"case.claim"⟩ : ObjectId) then
      if act == respectHumanRights.respect then .established else second else .undetermined
  rightsRows33 respectHumanRights.responsibleState .established (fun frame member => Id.run do
    let some actor := frame.subjectBinding?.bind (·.value) | return .undetermined
    let some act := frame.predicate | return .undetermined
    let some kind := member.value | return .undetermined
    return evidence actor act otherPerson kind ⟨"case.claim"⟩)
#guard [.established,.negated,.undetermined].all fun status =>
  humanFacts status == some [(respectHumanRights.respect,.established),(respectHumanRights.protect,status)]
#guard responsibility ⟨"other"⟩ respectHumanRights.protect .established (fun _ => .established) == some .negated

#guard
  let q := respectHumanRights.frames.query
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := q.tree.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``respectHumanRights.humanRight then node.withDependency .obl else node
  let modified := {q with originCertificate := none, tree := changed}
  q.tree.components.map (·.text) == changed.components.map (·.text) &&
    (modified.evaluate
      (PredicateMemberCase.mk respectHumanRights.responsibleState (.dependency .obj)
        (fun _ _ => .established) (some .established))).toOption.isNone

-- An identical default ObjectId does not make the proper name and
-- the state acting under a duty interchangeable terms at this occurrence.
open CnLaw.Syntax.Terminology in
#guard
  let origin := EthnicRelations.protectionAndRelations.stateActorTerm.exportedModel
  let proper := GeneralPrinciple.stateNature.prcTerm.exportedModel
  let query : QueryContext ObjectId ObjectId Nat FactStatus :=
    ⟨respectHumanRights.model.reading, fun _ _ _ => true, fun _ _ _ _ => true,
      fun who _ action => responsibility who action .established (fun _ => .established)⟩
  let check := fun (term : ExportedModel ObjectId) day action =>
    term.queryUseAt query respectHumanRights.termEntries.get none CnLaw.TemporalValidity.dateClock day action
  origin.value == proper.value && origin.term != proper.term &&
    [respectHumanRights.respect, respectHumanRights.protect].all fun action =>
      check origin 20040314 action == some .established &&
      check proper 20040314 action == none &&
      check origin 19990315 action == none &&
      check origin 20040314 ⟨"fixture.unrelated"⟩ == some .negated

private def rightEvidence (sourceId person item action basis : ObjectId) : FactStatus :=
  if sourceId == RuleOfLaw.constitutionalSupremacy.nationalLaw && person == recognizedPerson &&
     item == ⟨"case.item"⟩ && action == rightsAndDuties.enjoy && basis == rightsAndDuties.rightPrescription
  then .established else .undetermined
private def claimUnder (sourceId : ObjectId) :=
  prescribedUnder33 false .established recognizedPerson ⟨"case.item"⟩ sourceId citizenEvidence rightEvidence
#guard claimUnder RuleOfLaw.constitutionalSupremacy.nationalLaw == .established
#guard claimUnder RuleOfLaw.constitutionalSupremacy.constitution == .undetermined
#guard claimUnder ⟨"other"⟩ == .negated
#guard prescribedUnder33 true .established recognizedPerson ⟨"case.item"⟩
  RuleOfLaw.constitutionalSupremacy.nationalLaw citizenEvidence rightEvidence == .undetermined
#guard prescribedUnder33 true .established recognizedPerson ⟨"case.item"⟩
  RuleOfLaw.constitutionalSupremacy.constitution citizenEvidence
  (fun sourceId person item act basis => .ofBool (sourceId == RuleOfLaw.constitutionalSupremacy.constitution &&
    person == recognizedPerson && item == ⟨"case.item"⟩ && act == rightsAndDuties.perform &&
    basis == rightsAndDuties.dutyPrescription)) == .established

-- Same sentence and spelling, two distinct occurrences. The deliberately
-- different value tests selection only and is not an interpretation of law.
namespace CitizenshipUseChecks
open CnLaw.Syntax.Terminology CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple
private def origin := stateNature.prcTerm.exportedModel
private def sites := defineCitizenship.termEntries.get.filter (·.term == stateNature.prcTerm)
private def alternative : Candidate ObjectId := ⟨stateNature.prcTerm, `fixture, fun _ => ⟨"fixture"⟩⟩
private def context : QueryContext ObjectId Bool Nat ObjectId :=
  ⟨defineCitizenship.model.reading, fun _ _ _ => true,
    fun c _ _ evidence => c.key == origin.term.declaration || evidence,
    fun value _ _ => some value⟩
private def overrideAt (site : Entry) : LocalReading origin context :=
  ⟨site, alternative, by
    refine ⟨19821204, true, rfl, by decide, by decide, ?_⟩
    change stateNature.subject ≠ (⟨"fixture"⟩ : ObjectId)
    decide⟩
#guard match sites with
  | [a,b] =>
    let ask := fun site choice day evidence =>
      origin.queryUseAt context sites site CnLaw.TemporalValidity.dateClock day evidence choice
    let changeA := some (overrideAt a)
    ask none none 19821204 true == none &&
    ask none changeA 19821204 true == none &&
    ask a none 19821204 true == some defineCitizenship.nationalityState &&
    ask a changeA 19821204 true == some ⟨"fixture"⟩ &&
    ask b changeA 19821204 true == some defineCitizenship.citizenshipState &&
    ask a changeA 19821204 false == none &&
    ask a none 19880412 true == none &&
    ask a (some (overrideAt { a with firstToken := b.firstToken + 1 })) 19821204 true == none &&
    origin.queryUseAt context [a,a] a CnLaw.TemporalValidity.dateClock 19821204 true == none
  | _ => false
end CitizenshipUseChecks

-- Compare the generated rule with the source group, including unknown evidence.
open CnLaw.Syntax in
#guard (defineCitizenship.syntax.fieldOccurrence? ``defineCitizenship.recognition).any fun (_, part) =>
  part.value.cat.conditionGrouping == some .all &&
  (ClauseTree.compileTuple part `nationality [`person]).toOption.any fun plan =>
    let states := [FactStatus.established, .negated, .undetermined]
    states.all fun a => states.all fun b =>
      defineCitizenship.recognition.activeStatus (.established, a, b) ==
        plan.evaluate (a, b)

-- The two predicates share citizenship, but each must keep its own
-- qualification when this paragraph moves from 3 to 4.
#guard (rightsAndDuties.syntax.fieldOccurrence? ``rightsAndDuties.right).any fun (_, rightPart) =>
  (rightsAndDuties.syntax.fieldOccurrence? ``rightsAndDuties.duty).any fun (_, dutyPart) =>
    (rightPart.compileTuple `sourcedRight []).toOption.isSome &&
    (rightPart.compileTuple `sourcedDuty []).toOption.isNone &&
    (dutyPart.compileTuple `sourcedDuty []).toOption.isSome &&
    (dutyPart.compileTuple `sourcedRight []).toOption.isNone
#guard
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun citizen => states.all fun right => states.all fun duty =>
    let read := fun k => if k == rightsAndDuties.entitledCitizen then citizen
      else if k == rightsAndDuties.sourcedRight then right
      else if k == rightsAndDuties.sourcedDuty then duty else .undetermined
    activity33 false .established read read == citizen.and right &&
      activity33 true .established read read == citizen.and duty

-- Each direct node model must retain the common identity check while
-- rejecting the other predicate's local slot, even for equal observations.
#guard
  let tree := rightsAndDuties.syntax
  let ask := fun key
      (rule : CnLaw.RulePair.Rule (FactStatus × (ObjectId → FactStatus) × FactStatus) NKind FactStatus)
      slot (read : ObjectId → FactStatus) (fact : FactStatus) =>
    tree.queryRule (evidence := .withSubject (.tuple slot []))
      ⟨rightsAndDuties.model.reading, rule⟩ ⟨key, id⟩ .established (read, fact)
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun citizen => states.all fun qualification =>
    let read := fun key => if key == rightsAndDuties.entitledCitizen then citizen else .negated
    [(``rightsAndDuties.right, rightsAndDuties.right, `sourcedRight, `sourcedDuty, NKind.right),
     (``rightsAndDuties.duty, rightsAndDuties.duty, `sourcedDuty, `sourcedRight, NKind.duty)].all
      fun (key, rule, slot, wrong, kind) =>
        (ask key rule wrong read qualification).toOption.isNone &&
        (ask key rule slot read qualification).toOption.any fun answer =>
          answer.status == citizen.and qualification && answer.candidate.expected == kind &&
          answer.observations == [(`entitledCitizen, citizen), (slot, qualification)]

CNLAW-END-TESTS -/
