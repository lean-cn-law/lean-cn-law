import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«019-Education»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：受教育的权利义务和全面发展

第一款并列规定公民受教育的权利和义务。第二款规定国家培养青年、
少年、儿童全面发展，列举品德、智力、体质三个方面；不因「等」把
未核实的方面直接纳入，也不以第二款对象限制第一款的公民。
-/
namespace CnLaw.Semantics.Constitution.EducationRights

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.PrivateProperty (protectListedOwnership)
open CnLaw.Semantics.Constitution.Education
open CnLaw.Semantics.Constitution.EthnicRelations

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
import CnLaw.Kernel.Syntax.Query.SourceQueries.Contracts
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«046-EducationRights»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax
open CnLaw.Semantics.Constitution.EducationRights

private def sentences := article46.reviewProjection.get.sentences
private def national := CnLawNational.N.Constitution.S001.i_108.rules ++ CnLawNational.N.Constitution.S001.i_109.rules
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "1")).length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)

private def education := educationOfCitizens.educationRule
private def cultivation := cultivateFullDevelopment.cultivationRule
private def dimension (candidate : ObjectId) (extra : ObjectId → FactStatus) :=
  cultivateFullDevelopment.aspectRange.query.evaluate (EnumerationMembershipCase.mk candidate
    (fun scope member => if scope == cultivateFullDevelopment.aspects then extra member else .undetermined))
-- The independent data groups the first sentence under a right; the exact
-- original explicitly includes a duty as well.
#guard national.map (·.kind) == [.right] ++ cultivation.effect.positions.map (·.modality.value)
#guard education.effect.positions.map (·.modality.value) == [.right, .duty]
private def receivingContent (frame : SourcePredicateFrame) : Bool :=
  (frame.participantRole?).map (·.value) == some .recipient &&
    frame.predicate.isNone &&
    frame.membersAt? .obj == some [educationOfCitizens.education]
#guard education.effect.positions.all (fun position =>
  position.contents.length == 1 && position.contents.all receivingContent)
#guard (education.effect.positions.map (·.contents)).eraseDups.length == 1

private def student : ObjectId := ⟨"article46.case.student"⟩
private def studentIdentity (person : ObjectId) (status : FactStatus) : QualifiedNominalEvidence :=
  ⟨person, fun _ _ => .undetermined, fun actual role country =>
    if actual == student && role == educationOfCitizens.citizen &&
      country == educationOfCitizens.country then status else .undetermined⟩
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (educationOfCitizens.educationRule.query.evaluate (NormativeAscriptionCase.mk .established
    (studentIdentity student status) (fun _ _ => .undetermined))).toOption ==
      some (status, [(.right, [.undetermined]), (.duty, [.undetermined])])
private def observedEducation (person : ObjectId) (status : FactStatus) :=
  educationOfCitizens.educationRule.query.evaluate (NormativeAscriptionCase.mk .established
    (studentIdentity person .established) (fun _ content =>
      if person == student && receivingContent content then status else .undetermined))
#guard [FactStatus.established, .negated, .undetermined].all fun status =>
  (observedEducation student status).toOption == some (.established, [(.right, [status]), (.duty, [status])])
#guard (observedEducation ⟨"article46.case.other"⟩ .established).toOption ==
  some (.undetermined, [(.right, [.undetermined]), (.duty, [.undetermined])])

private def state (id : ObjectId) : FactStatus :=
  if id == cultivateFullDevelopment.state then .established else .negated
private def cultivationFacts (actor member : ObjectId → FactStatus) : RoleConditionEvidence :=
  ⟨fun role object => if role == .nsubj then actor object
    else if role == .obj then member object else .undetermined⟩
private def cultivationStatus (actor member : ObjectId → FactStatus) :=
  (cultivateFullDevelopment.cultivationRule.query.evaluate (RuleCase.mk .established
      (cultivationFacts actor member))).map (·.status)
#guard [cultivateFullDevelopment.youth, cultivateFullDevelopment.adolescents,
    cultivateFullDevelopment.children].all (fun ageGroup =>
  cultivationStatus state (fun k => if k == ageGroup then .established else .negated) == .ok .established)
#guard cultivationStatus state (fun _ => .undetermined) == .ok .undetermined
#guard cultivationStatus state (fun _ => .negated) == .ok .negated
#guard cultivationStatus (fun _ => .negated) (fun _ => .established) == .ok .negated

#guard (cultivateFullDevelopment.syntax.compileTuple `state
    [`youth, `adolescents, `children]).toOption.any fun plan =>
  let statuses := [FactStatus.established, .negated, .undetermined]
  statuses.all fun actor => statuses.all fun youth => statuses.all fun teen => statuses.all fun child =>
    let read := fun k =>
      if k == cultivateFullDevelopment.youth then youth
      else if k == cultivateFullDevelopment.adolescents then teen
      else if k == cultivateFullDevelopment.children then child else .undetermined
    let result := cultivationStatus (fun k => if k == cultivateFullDevelopment.state then actor else .undetermined) read
    result == .ok (plan.evaluate (actor, youth, teen, child)) && result == .ok (actor.and (youth.or (teen.or child)))

private def dimensions46 : Option (List ObjectId) :=
  (cultivateFullDevelopment.syntax.enumerationFor? cultivateFullDevelopment.aspectRange).map
    (fun (_, members) => members.map (fun member : SourceBinding ObjectId => member.value))
#guard dimensions46.any (fun kinds => kinds.eraseDups.length == 3 &&
  kinds.all (fun kind => dimension kind (fun _ => .negated) == .ok .established))
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .undetermined) == .ok .undetermined
#guard dimension ⟨"not-enumerated"⟩ (fun _ => .negated) == .ok .negated
#guard dimension ⟨"separately-evidenced"⟩ (fun _ => .established) == .ok .established

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  row.tree.constituentSpans.any fun audience =>
    spanText row audience.span == "青年、少年、儿童" &&
    row.tree.constituentSpans.any (fun development =>
      spanText row development.span == "在品德、智力、体质等方面全面发展" &&
        development.parent == audience.parent)


private def markerUnder (row : SentenceProjection) (phrase marker : String) : Bool :=
  row.tree.constituentSpans.any fun parent =>
    parent.phrase && spanText row parent.span == phrase &&
    row.tree.constituentSpans.any (fun child =>
      !child.phrase && spanText row child.span == marker && child.parent == some parent.id)

#guard (sentences.filter (·.source.provision.paragraph == "1")).all fun row =>
  markerUnder row "受教育的" "的" && markerUnder row "权利和义务" "和" &&
  row.tree.constituentSpans.any (fun subjectMatter =>
    spanText row subjectMatter.span == "受教育的" && subjectMatter.parent.isSome &&
    row.tree.constituentSpans.any (fun scope =>
      spanText row scope.span == "权利和义务" && scope.parent == subjectMatter.parent &&
      ["权利", "义务"].all (fun label => row.tree.constituentSpans.any (fun node =>
        spanText row node.span == label && node.parent == some scope.id))))

#guard (sentences.filter (·.source.provision.paragraph == "2")).all fun row =>
  markerUnder row "青年、少年、儿童" "、" &&
  markerUnder row "品德、智力、体质" "、" &&
  markerUnder row "品德、智力、体质等方面" "等" &&
  markerUnder row "在品德、智力、体质等方面" "在"

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let p := row.source.provision
  let parts := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  if p.paragraph == "1" then parts.contains ["受教育的", "权利和义务"]
  else parts.contains ["培养", "青年、少年、儿童", "在品德、智力、体质等方面全面发展"] &&
    parts.contains ["品德、智力、体质", "等", "方面"] &&
    parts.contains ["在品德、智力、体质等方面", "全面发展"]
#guard education.effect.positions.all (fun position => position.contents.all (fun frame =>
  frame.membersAt? .obj == some [Education.developEducation.educationDomain]))
private def event46 : ObjectId := ⟨"event"⟩
private def states46 : List FactStatus := [.established,.negated,.undetermined]
private def check46 (e who : ObjectId) (access compliance : FactStatus) :=
  educationOfCitizens.educationRule.query.evaluate (NormativeAscriptionCase.mk .established
    (studentIdentity who .established)
    (fun modality frame => if e != event46 || who != student || !receivingContent frame then .undetermined
      else if modality.value == .right then access else if modality.value == .duty then compliance else .undetermined))
#guard states46.all fun a => states46.all fun b =>
  (check46 event46 student a b).toOption == some (.established, [(.right,[a]), (.duty,[b])])
#guard (check46 student student .established .established).toOption ==
  some (.established, [(.right,[.undetermined]), (.duty,[.undetermined])])
#guard (check46 event46 event46 .established .established).toOption ==
  some (.undetermined, [(.right,[.undetermined]), (.duty,[.undetermined])])

private def ages46 : List ObjectId :=
  [⟨"cn.constitution.art46.youth"⟩, ⟨"cn.constitution.art46.adolescents"⟩, ⟨"cn.constitution.art46.children"⟩]
private def listed46 : List ObjectId :=
  [⟨"cn.constitution.art46.character"⟩, ⟨"cn.constitution.art46.intellect"⟩, ⟨"cn.constitution.art46.physical"⟩]
#guard cultivateFullDevelopment.groups == ages46 && dimensions46 == some listed46

private def cultivate46 (e who age field : ObjectId) (other : FactStatus) :=
  cultivateFullDevelopment.cultivationRule.query.evaluate
    (ScopedNormativeCase.mk .established
      (cultivationFacts state (fun k => if e != event46 || who != student then .undetermined
        else if age == k then .established else .negated))
      ⟨field, fun category k => if category == cultivateFullDevelopment.aspects && k == field then other else .undetermined⟩
      (fun norm content scope candidate =>
        let outer := norm.governing
        if e == event46 && who == student && outer.subjectBinding?.any (fun subject => subject.value == some GeneralPrinciple.stateNature.subject) &&
          content.predicate == some ⟨"cn.constitution.art46.development"⟩ &&
          content.arguments.any (fun arg => arg.role == .advmod && arg.bindings.any (fun binding =>
            binding.value == some ⟨"cn.constitution.art46.comprehensive"⟩)) &&
          scope.head == cultivateFullDevelopment.aspects && candidate == cultivateFullDevelopment.character
        then .established else .undetermined))
#guard ages46.all fun age => listed46.all fun field =>
  cultivate46 event46 student age field .negated ==
    .ok (.established, if field == cultivateFullDevelopment.character then .established else .undetermined)
#guard ages46.all fun age => states46.all fun other =>
  cultivate46 event46 student age ⟨"unlisted"⟩ other == .ok (other,.undetermined)
#guard cultivate46 student student cultivateFullDevelopment.youth cultivateFullDevelopment.character .negated ==
  .ok (.undetermined,.undetermined)

-- Same source words and object IDs, but the complement is no longer
-- governed by the actual cultivation predicate. A stale norm model
-- must not evaluate against the relocated coverage.
#guard
  let original := cultivateFullDevelopment.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .xcomp then node.withDependency .advmod else node
  let query := { cultivateFullDevelopment.cultivationRule.query with originCertificate := none, tree := changed }
  let facts := ScopedNormativeCase.mk .established
    (cultivationFacts state (fun _ => .established))
    ⟨cultivateFullDevelopment.character, fun _ _ => .established⟩
    (fun _ _ _ _ => .established)
  changed.components.map (·.text) == original.components.map (·.text) &&
    (query.evaluate facts).toOption.isNone

-- An actual direct object qualification cannot be reinterpreted as
-- an indirect argument merely by retaining its three labels and values.
#guard
  let original := cultivateFullDevelopment.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``cultivateFullDevelopment.groups then node.withDependency .iobj else node
  let query := { cultivateFullDevelopment.cultivationRule.query with originCertificate := none, tree := changed }
  let facts := ScopedNormativeCase.mk .established
    (cultivationFacts state (fun _ => .established))
    ⟨cultivateFullDevelopment.character, fun _ _ => .established⟩
    (fun _ _ _ _ => .established)
  changed.components.map (·.text) == original.components.map (·.text) &&
    (query.evaluate facts).toOption.isNone

CNLAW-END-TESTS -/
