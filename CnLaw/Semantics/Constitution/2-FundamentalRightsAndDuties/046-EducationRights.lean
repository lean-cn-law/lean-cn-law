import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法第二章：受教育的权利义务和全面发展

第一款并列规定公民受教育的权利和义务。第二款规定国家培养青年、
少年、儿童全面发展，列举品德、智力、体质三个方面；不因「等」把
未核实的方面直接纳入，也不以第二款对象限制第一款的公民。
-/
namespace CnLaw.Semantics.Constitution.EducationRights
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article46
  retained_from .enacted1982
  where
  | S educationOfCitizens source 46 "1" model educationRule  -- AI 层级原文：句子｜中华人民共和国公民有受教育的权利和义务。
    | NOUN .nsubj condition citizen  -- AI 层级原文：名词短语｜中华人民共和国公民
      | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
          { explanation := "按中华人民共和国公民身份核对。" }
      | NOUN "公民" =>
          use_term protectListedOwnership.citizenTerm =>
            model citizen := protectListedOwnership.citizen =>
              { explanation := "第一款适用公民，不限于第二款的青年、少年和儿童。" }
    | VERB  -- AI 层级原文：动词短语｜有受教育的权利和义务
      | VERB "有" => model ascription : NormativeAscription := .ascribes => { explanation := "同一公民身份是两项规范共同的适用范围。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜受教育的权利和义务
        | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜受教育的
          | VERB "受" =>
              model receives : ArgumentStructure.ThetaRole := .recipient =>
                { explanation := "公民是接受教育的一方，不是提供教育的一方。" }
          | NOUN "教育" .obj =>
              model education := developEducation.educationDomain =>
                { explanation := "复用第十九条教育领域；此处是公民接受教育。" }
          | PART "的", { explanation := "受教育同时修饰权利和义务。", value := .term educationOfCitizens.education }
          , { description := "受教育分别限定权利和义务。", adjunctDistribution := .distributive }
        | NOUN  -- AI 层级原文：名词短语｜权利和义务
          | NOUN "权利" => model educationRight : NKind := .right => { explanation := "确认公民有受教育的权利。" }
          | CCONJ "和", { explanation := "权利与义务并存，分别核对。" }
          | NOUN "义务" .conj =>
              model educationDuty : NKind := .duty =>
                { explanation := "同时规定受教育义务，不在本句确定具体学段和处罚。" }
    | PUNCT "。"
  | S cultivateFullDevelopment source 46 "2" model cultivationRule
    -- AI 层级原文：句子｜国家培养青年、少年、儿童在品德、智力、体质等方面全面发展。
    | NOUN .nsubj condition  -- AI 层级原文：名词短语｜国家
      | NOUN "国家" => use_term protectionAndRelations.stateActorTerm as state =>
          { explanation := "是本款的义务主体，不直接指定某一学校或机关。" }
    | VERB
      -- AI 层级原文：动词短语｜培养青年、少年、儿童在品德、智力、体质等方面全面发展
      | VERB "培养" =>
          model cultivation : NKind := .duty =>
            { explanation := "确认全面培养的国家职责，不由本款推定实际培养结果。" }
      | NOUN .obj .any as groups condition  -- AI 层级原文：名词短语｜青年、少年、儿童
        | NOUN "青年" =>
            model youth : ObjectId := ⟨"cn.constitution.art46.youth"⟩ =>
              { explanation := "并列对象之一；本条不设具体年龄阈值。" }
        | PUNCT "、"
        | NOUN "少年" .conj =>
            model adolescents : ObjectId := ⟨"cn.constitution.art46.adolescents"⟩ =>
              { explanation := "并列对象之一，不要求还属于青年或儿童。" }
        | PUNCT "、"
        | NOUN "儿童" .conj =>
            model children : ObjectId := ⟨"cn.constitution.art46.children"⟩ =>
              { explanation := "并列对象之一；具体资格按适用依据核对。" }
      | VERB .xcomp  -- AI 层级原文：动词短语｜在品德、智力、体质等方面全面发展
        | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜在品德、智力、体质等方面
          | ADP "在", { explanation := "限定全面发展的方面；列举之外仍要另核依据。" }
          | NOUN .obl as aspectRange  -- AI 层级原文：名词短语｜品德、智力、体质等方面
            | NOUN .nmod  -- AI 层级原文：名词短语｜品德、智力、体质
              | NOUN "品德" =>
                  model character : ObjectId := ⟨"cn.constitution.art46.character"⟩ =>
                    { explanation := "列举方面之一。" }
              | PUNCT "、"
              | NOUN "智力" .conj =>
                  model intellect : ObjectId := ⟨"cn.constitution.art46.intellect"⟩ =>
                    { explanation := "列举方面之一，不替代品德和体质。" }
              | PUNCT "、"
              | NOUN "体质" .conj =>
                  model physical : ObjectId := ⟨"cn.constitution.art46.physical"⟩ =>
                    { explanation := "列举方面之一。" }
            | PART "等" .det =>
                model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive =>
                  { explanation := "列举非穷尽；未列事项须另有依据，不能自动纳入。" }
            | NOUN "方面" =>
                model aspects : ObjectId := ⟨"cn.constitution.art46.dimensions"⟩ =>
                  { explanation := "整个并列组共同限定全面发展。" }
        | VERB  -- AI 层级原文：动词短语｜全面发展
          | ADV "全面" .advmod =>
              model comprehensive : ObjectId := ⟨"cn.constitution.art46.comprehensive"⟩ =>
                { explanation := "并列方面不互相排斥，也不能用一项取代另外两项。" }
          | VERB "发展" =>
              model development : ObjectId := ⟨"cn.constitution.art46.development"⟩ =>
                { explanation := "培养的目标，不等于已达到某项发展指标。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.EducationRights

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«046-EducationRights»
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»

namespace VerifiedRight46
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.Semantics.Constitution
open Tests.InstitutionEvidence Tests EducationRights
private def registry46 := (History.registryFor [GeneralPrinciple.article1,EthnicRelations.article4,PrivateProperty.article13,Education.article19,EducationRights.article46]).toOption
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article46] article46).getD []
private def national := CnLawNational.N.Constitution.S001.i_108.rules ++ CnLawNational.N.Constitution.S001.i_109.rules
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)

private def student : ObjectId := ⟨"article46.case.student"⟩
private def event46 : ObjectId := ⟨"event"⟩
private def states46 : List FactStatus := [.established,.negated,.undetermined]
private def ages46 : List ObjectId :=
  [⟨"cn.constitution.art46.youth"⟩, ⟨"cn.constitution.art46.adolescents"⟩, ⟨"cn.constitution.art46.children"⟩]
private def listed46 : List ObjectId :=
  [⟨"cn.constitution.art46.character"⟩, ⟨"cn.constitution.art46.intellect"⟩, ⟨"cn.constitution.art46.physical"⟩]

private def education46 (epoch : Edition) (event who : ObjectId)
    (member access compliance : FactStatus) : Option (FactStatus × List (NKind × List FactStatus)) := do
  let db ← registry46
  let s ← (db.atEdition (article46.key `educationOfCitizens) epoch).toOption
  let root ← (query s `educationOfCitizens).toOption
  let positions ← root.cursor.ascriptions
  let [r,d] := positions | none
  let [content] := r.modifiers | none
  guard (d.modifiers.map (·.id) == [content.id] && r.holder.id == d.holder.id &&
    r.nominal.id != d.nominal.id && r.kind == .right && d.kind == .duty)
  let [recipient,target,_] ← content.children | none
  guard ((← recipient.binding).meaning == some (.participantRole .recipient) && recipient.identity.isNone &&
    target.node.row.grammar.dependency == some .obj && idAt target == some ⟨"cn.constitution.art19.educationDomain"⟩)
  let owner ← idAt (← r.holder.role .nmod)
  let citizen ← idAt r.holder
  let identity : FactKey ObjectId := ⟨s.record.site,r.holder.id,event46,.membership who owner citizen⟩
  let actual : FactKey ObjectId := ⟨s.record.site,r.holder.id,event46,
    .membership student ⟨"cn-prc"⟩ ⟨"cn.constitution.citizen"⟩⟩
  let plan ← (interpret root).toOption
  guard (plan.inputs == [`educationOfCitizens.citizen])
  let eligible := plan.evaluate (fun _ => identity.read [(actual,member)])
  let holder : SourceObjectOccurrence := ⟨(← r.holder.nominalHead.toOption).id,citizen⟩
  let patient : SourceObjectOccurrence := ⟨target.id,← idAt target⟩
  let observed := fun (n : Nat) (e p : ObjectId) =>
    (⟨s.record.site,n,e,.participation {
      predicate := ⟨recipient.id,recipient.identity⟩, subject := holder.asReference, role := .thematic .recipient,
      participant := holder.asReference, target := patient, nominalQualifications := [], beneficiary := some p }⟩ : FactKey ObjectId)
  let facts := [(observed r.nominal.id event46 student,access),(observed d.nominal.id event46 student,compliance)]
  return (eligible,positions.map fun pos => (pos.kind,[(observed pos.nominal.id event who).read facts]))

private def check46 (e who : ObjectId) (access compliance : FactStatus) :=
  education46 .amended2018 e who .established access compliance

private structure Development where
  actor : ObjectId
  ages : List ObjectId
  aspects : List ObjectId
  kind : NKind
  plan : CompiledCondition Facts

private def context46 {db : Registry Edition} {k : ProvisionId} (s : Selected db k) :
    Option Development := do
  let top ← (query s `cultivateFullDevelopment).toOption
  let p ← (← loc s `cultivateFullDevelopment.cultivation).predication.toOption
  let groups ← loc s `cultivateFullDevelopment.groups
  guard (p.object.id == groups.id && groups.node.row.group == some .any)
  let ages ← (pieces p.object).mapM idAt
  let complement ← (← p.predicate.parent?).role .xcomp
  let [adverb,action] ← complement.children | none
  let [degree,develop] ← action.children | none
  guard (idAt degree == some ⟨"cn.constitution.art46.comprehensive"⟩ &&
    degree.node.row.grammar.dependency == some .advmod &&
    idAt develop == some ⟨"cn.constitution.art46.development"⟩)
  let [_,aspects] ← adverb.children | none
  guard (adverb.node.row.grammar.dependency == some .advmod &&
    aspects.id == (← loc s `cultivateFullDevelopment.aspectRange).id)
  let [members,extent,head] ← aspects.children | none
  guard ((← extent.binding).meaning == some (.enumerationExtent .nonExhaustive) &&
    idAt head == some ⟨"cn.constitution.art46.dimensions"⟩)
  return ⟨← idAt p.subject,ages,← (pieces members).mapM idAt,← p.modality,← (interpret top).toOption⟩

private def at46 (e : Edition) := do
  let db ← registry46
  context46 (← (db.atEdition (article46.key `cultivateFullDevelopment) e).toOption)

private def dimension (candidate : ObjectId) (extra : ObjectId → FactStatus) : Except Failure FactStatus := do
  let some d := at46 .amended2018 | throw .wrongSource
  return if d.aspects.contains candidate then .established else extra candidate

#guard History.supportedEditions.all fun e =>
  (at46 e).any fun d => national.map (·.kind) == [.right,d.kind]
#guard History.supportedEditions.all fun e =>
  (education46 e event46 student .established .negated .established).any fun (_,rows) =>
    rows.map (·.1) == [.right,.duty]
#guard History.supportedEditions.all fun e =>
  (education46 e event46 student .established .established .negated).any fun (_,rows) =>
    rows == [(.right,[.established]),(.duty,[.negated])]
#guard History.supportedEditions.all fun e => states46.all fun status =>
  education46 e event46 student .established status status == some (.established,[(.right,[status]),(.duty,[status])])
#guard states46.all fun status =>
  education46 .amended2018 event46 student status .undetermined .undetermined ==
    some (status,[(.right,[.undetermined]),(.duty,[.undetermined])])
#guard states46.all fun status => check46 event46 student status status ==
  some (.established,[(.right,[status]),(.duty,[status])])
#guard check46 event46 ⟨"article46.case.other"⟩ .established .established ==
  some (.undetermined,[(.right,[.undetermined]),(.duty,[.undetermined])])

private def state (id : ObjectId) := FactStatus.ofBool (id == ⟨"cn-prc"⟩)

private def cultivationStatus (actor member : ObjectId → FactStatus) : Except Failure FactStatus := do
  let some d := at46 .amended2018 | throw .wrongSource
  let labels := [`cultivateFullDevelopment.state,`cultivateFullDevelopment.youth,
    `cultivateFullDevelopment.adolescents,`cultivateFullDevelopment.children]
  unless d.plan.inputs == labels && d.ages == ages46 do throw .wrongSource
  let entries := labels.zip (actor d.actor :: d.ages.map member)
  return d.plan.evaluate fun name => (entries.lookup name).getD .undetermined

#guard [(⟨"cn.constitution.art46.youth"⟩ : ObjectId), (⟨"cn.constitution.art46.adolescents"⟩ : ObjectId),
    (⟨"cn.constitution.art46.children"⟩ : ObjectId)].all (fun ageGroup =>
  cultivationStatus state (fun k => if k == ageGroup then .established else .negated) == .ok .established)
#guard cultivationStatus state (fun _ => .undetermined) == .ok .undetermined
#guard cultivationStatus state (fun _ => .negated) == .ok .negated
#guard cultivationStatus (fun _ => .negated) (fun _ => .established) == .ok .negated

#guard
  let statuses := [FactStatus.established, .negated, .undetermined]
  statuses.all fun actor => statuses.all fun youth => statuses.all fun teen => statuses.all fun child =>
    let read := fun k =>
      if k == (⟨"cn.constitution.art46.youth"⟩ : ObjectId) then youth
      else if k == (⟨"cn.constitution.art46.adolescents"⟩ : ObjectId) then teen
      else if k == (⟨"cn.constitution.art46.children"⟩ : ObjectId) then child else .undetermined
    let result := cultivationStatus (fun k => if k == (⟨"cn-prc"⟩ : ObjectId) then actor else .undetermined) read

    result == .ok (actor.and (youth.or (teen.or child)))
private def dimensions46 := (at46 .amended2018).map (·.aspects)
#guard dimensions46.any (fun kinds => kinds.eraseDups.length == 3 &&
  kinds.all (fun kind => dimension kind (fun _ => .negated) == .ok .established))
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .undetermined) == .ok .undetermined
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .negated) == .ok .negated
#guard dimension ⟨"separately-evidenced"⟩ (fun _ => .established) == .ok .established

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article46] article46 (fun site index =>
  if site.source.provision.paragraph == "2" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun audience =>
      geo.text audience == "青年、少年、儿童" &&
      geo.positions.any (fun development =>
        geo.text development == "在品德、智力、体质等方面全面发展" &&
          development.parent == audience.parent)
  else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article46] article46 (fun site index =>
  if site.source.provision.paragraph == "1" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.markerUnder "受教育的" "的" && geo.markerUnder "权利和义务" "和" &&
    geo.positions.any (fun subjectMatter =>
      geo.text subjectMatter == "受教育的" && subjectMatter.parent.isSome &&
      geo.positions.any (fun scope =>
        geo.text scope == "权利和义务" && scope.parent == subjectMatter.parent &&
        ["权利", "义务"].all (fun label => geo.positions.any (fun node =>
          geo.text node == label && node.parent == some scope.id))))
  else true)).isSome

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article46] article46 (fun site index =>
  if site.source.provision.paragraph == "2" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.markerUnder "青年、少年、儿童" "、" &&
    geo.markerUnder "品德、智力、体质" "、" &&
    geo.markerUnder "品德、智力、体质等方面" "等" &&
    geo.markerUnder "在品德、智力、体质等方面" "在"
  else true)).isSome

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article46] article46 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun parts =>
    let p := site.source.provision
    if p.paragraph == "1" then parts.contains ["受教育的", "权利和义务"]
    else parts.contains ["培养", "青年、少年、儿童", "在品德、智力、体质等方面全面发展"] &&
      parts.contains ["品德、智力、体质", "等", "方面"] &&
      parts.contains ["在品德、智力、体质等方面", "全面发展"]
)).isSome

#guard History.supportedEditions.all fun e => states46.all fun status =>
  education46 e event46 student .established status status ==
    some (.established,[(.right,[status]),(.duty,[status])])
#guard states46.all fun a => states46.all fun b =>
  (check46 event46 student a b) == some (.established, [(.right,[a]), (.duty,[b])])
#guard (check46 student student .established .established) ==
  some (.established, [(.right,[.undetermined]), (.duty,[.undetermined])])
#guard (check46 event46 event46 .established .established) ==
  some (.undetermined, [(.right,[.undetermined]), (.duty,[.undetermined])])

#guard History.supportedEditions.all fun e => (at46 e).any fun d =>
  d.ages == ages46 && d.aspects == listed46 && d.actor == ⟨"cn-prc"⟩ && d.kind == .duty

private def cultivate46 (e who age field : ObjectId) (other : FactStatus) :
    Except Failure (FactStatus × FactStatus) := do
  let target ← cultivationStatus state fun k =>
    if e != event46 || who != student then .undetermined else FactStatus.ofBool (age == k)
  let included ← dimension field (fun _ => other)
  return (target.and included,if e == event46 && who == student && field == (⟨"cn.constitution.art46.character"⟩ : ObjectId)
    then .established else .undetermined)
#guard ages46.all fun age => listed46.all fun field =>
  cultivate46 event46 student age field .negated ==
    .ok (.established, if field == (⟨"cn.constitution.art46.character"⟩ : ObjectId) then .established else .undetermined)
#guard ages46.all fun age => states46.all fun other =>
  cultivate46 event46 student age ⟨"unlisted"⟩ other == .ok (other,.undetermined)
#guard cultivate46 student student (⟨"cn.constitution.art46.youth"⟩ : ObjectId) (⟨"cn.constitution.art46.character"⟩ : ObjectId) .negated ==
  .ok (.undetermined,.undetermined)

private def rejected46 (e : Edition) (clause : Bool) : Option Bool := do
  let db ← registry46
  let s ← (db.atEdition (article46.key `cultivateFullDevelopment) e).toOption
  let p ← (← loc s `cultivateFullDevelopment.cultivation).predication.toOption
  let changed ← if clause then (← p.predicate.parent?).role .xcomp else some p.object
  changedLabel changed (fun g => {g with dependency := some (if clause then .advmod else .iobj)})
    (fun edited => some (context46 edited).isSome)
#guard History.supportedEditions.all fun e => rejected46 e true == some true
#guard History.supportedEditions.all fun e => rejected46 e false == some true
end VerifiedRight46
CNLAW-END-TESTS -/
