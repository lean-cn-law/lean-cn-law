import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«041-CivicSupervision»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«043-RestAndLeave»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»

/-!
# 宪法第二章：退休制度和退休人员的生活保障

首句规定国家依法实行特定人员的退休制度；不直接确定退休年龄、
办理结果或待遇数额。第二句确认退休人员生活受国家和社会保障，
不把首句工作单位类型额外设为第二句的适用前提。
-/
namespace CnLaw.Semantics.Constitution.RetirementAndSupport

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.CivicSupervision
open CnLaw.Semantics.Constitution.RestAndLeave
open CnLaw.Semantics.Constitution.EthnicRelations

formalized_article article44
  retained_from .enacted1982
  where
  | S implementRetirement source 44 "1"
    -- AI 层级原文：句子｜国家依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度。
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "实行退休制度的国家职责，不指定由哪一机关办理。" }
    | VERB as implementationFrame  -- AI 层级原文：动词短语｜依照法律规定实行企业事业组织的职工和国家机关工作人员的退休制度
      | ADP .adjunction .advmod  -- AI 层级原文：介词短语·修饰｜依照法律规定
        | ADP "依照" =>
            model basisMarker : NormativeBasis := .sourceRequired =>
              { explanation := "把法律及其具体依据接到实行退休制度的条件；存在职责不证明已办妥退休。" }
        | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" .nmod =>
              use_term constitutionalSupremacy.nationalLawTerm as law =>
                { explanation := "退休制度的具体条件和程序由法律规定。" }
          | VERB "规定" =>
              model legalBasis : ObjectId := ⟨"cn.constitution.art44.legalBasis"⟩ =>
                { explanation := "核对本次实行的制度是否有对应法律依据。" }
      | VERB "实行" =>
          model implementationModality : NKind := .duty =>
            { explanation := "国家有依法实行制度的职责，不能直接视为已经办妥退休。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员的退休制度
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜企业事业组织的职工和国家机关工作人员的
          | NOUN  -- AI 层级原文：名词短语｜企业事业组织的职工和国家机关工作人员
            | NOUN  -- AI 层级原文：名词短语｜企业事业组织的职工
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜企业事业组织的
                | NOUN  -- AI 层级原文：名词短语｜企业事业组织
                  | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜企业事业
                    | NOUN "企业" =>
                        model enterprise : ObjectId := ⟨"cn.constitution.art44.enterprise"⟩ =>
                          { explanation := "没有「国有」限定；须核有关职工是否属于企业组织。" }
                    | NOUN "事业" .conj =>
                        model institution : ObjectId := ⟨"cn.constitution.art44.publicServiceInstitution"⟩ =>
                          { explanation := "事业组织与企业组织并列，不要求同时具有双重任职。" }
                  | NOUN "组织" =>
                      model organizationalScope : ObjectId := ⟨"cn.constitution.art44.employingOrganization"⟩ =>
                        { explanation := "企业与事业共用组织中心语。" }
                | PART "的",
                  { explanation := "两类组织共用职工这一中心词。" }
              | NOUN "职工" =>
                  model employees := supportRest.employee =>
                    { explanation := "职工须属于该类组织；与国家机关工作人员分列。" }
            | CCONJ "和",
              { explanation := "职工与机关工作人员都列入制度范围。" }
            | NOUN .conj  -- AI 层级原文：名词短语｜国家机关工作人员
              | NOUN "国家机关" .nmod =>
                  model stateOrgan := oversight.criticizedOrgan =>
                    { explanation := "限定工作人员所在机关。" }
              | NOUN "工作人员" =>
                  model officials := oversight.criticizedOfficial =>
                    { explanation := "核受雇或任职于国家机关，不以职工分支同行为前提。" }
          | PART "的",
            { explanation := "退休制度覆盖前列两类人员。" }
        | NOUN export_term retirementSystemTerm  -- AI 层级原文：名词短语｜退休制度
          | VERB "退休" .compound =>
              model retirement : ObjectId := ⟨"cn.constitution.art44.retirement"⟩ =>
                { explanation := "作为制度调整的退休状态，不带法定退休年龄假设。" }
          | NOUN "制度" =>
              model retirementSystem : ObjectId := ⟨"cn.constitution.art44.retirementSystem"⟩ =>
                { explanation := "两类对象共用退休制度这一中心语；不保证各类具体规定相同。" }
      , { description := "依法实行退休制度，职工与机关工作人员的任职情形分别核对。" }
    | PUNCT "。"
  | S protectRetiredLife source 44 "1" model protection  -- AI 层级原文：句子｜退休人员的生活受到国家和社会的保障。
    | NOUN .nsubj  -- AI 层级原文：名词短语｜退休人员的生活
      | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜退休人员的
        | NOUN condition retiredPerson  -- AI 层级原文：名词短语｜退休人员
          | VERB "退休" .acl =>
              model actualRetirement := implementRetirement.retirement =>
                { explanation := "须核此人的实际退休身份；不能只据曾属某类单位。" }
          | NOUN "人员" =>
              model retiredPerson : ObjectId := ⟨"cn.constitution.art44.retiredPerson"⟩ =>
                { explanation := "第二句的受保护者。" }
        | PART "的", { explanation := "保障对象是退休人员的生活。", value := .term protectRetiredLife.retiredPerson }
      | NOUN "生活" =>
          model livelihood : ObjectId := ⟨"cn.constitution.art44.livelihood"⟩ =>
            { explanation := "保障标的是退休人员生活，不在本条直接决定待遇数额。" }
    | VERB  -- AI 层级原文：动词短语｜受到国家和社会的保障
      | VERB "受到" => model rightModality : NKind := .right =>
          { explanation := "退休人员生活受保障的权利，分别核对国家和社会的实际保障。" }
      | NOUN .obj  -- AI 层级原文：名词短语｜国家和社会的保障
        | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家和社会的
          | NOUN  -- AI 层级原文：名词短语｜国家和社会
            | NOUN "国家" => model state := implementRetirement.state => { explanation := "保障的国家一方。" }
            | CCONJ "和", { explanation := "分别核对国家和社会的保障。", value := .term protectRetiredLife.support }
            | NOUN "社会" .conj =>
                model society : ObjectId := ⟨"cn.constitution.art44.society"⟩ =>
                  { explanation := "社会一方与国家并列；未指定某个组织承担具体款项。" }
          | PART "的", { explanation := "两个主体共享保障这一中心词。", value := .term protectRetiredLife.support }
        | NOUN "保障" =>
            model support : ObjectId := ⟨"cn.constitution.art44.supportForRetiredLife"⟩ =>
              { explanation := "保障是针对退休人员生活的行为，不预判任何一方已经履行。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.RetirementAndSupport

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.QualifiedCases
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«044-RetirementAndSupport»
import CnLawNational.N.Constitution.S001.Part001

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax
open CnLaw.Semantics.Constitution.RetirementAndSupport

private def national := CnLawNational.N.Constitution.S001.i_104.rules
private def sentences := article44.reviewProjection.get.sentences
private def implementationStatus44 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (membership : ObjectId → ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let frame := implementRetirement.implementationFrame
  guard (frame.modality? == some .duty)
  let subject ← frame.subjectBinding?.bind (·.value)
  let (law, provision) ← frame.legalProvision?
  let argument ← frame.argumentAt? .obj
  let [system] := argument.nominalFrames | none
  let candidates ← (system.directQualifications.filter (·.role == .nmod)).mapM fun edge => do
    let [owner] := system.qualifications.filter (fun owner => owner.governed == edge.modifier) | none
    let kinds := system.qualifications.filter (fun kind => kind.governed == owner.modifier)
    let options := if kinds.isEmpty then [owner.modifier.value] else kinds.map (·.modifier.value)
    return FactStatus.any (options.map (fun kind => membership edge.modifier.value kind owner.modifier.value))
  return scope.and ((actor subject).and ((basis law provision).and (FactStatus.any candidates)))

private def simpleImplementation44 (scope : FactStatus) (actor : ObjectId → FactStatus)
    (membership : ObjectId → ObjectId → FactStatus)
    (basis : ObjectId → ObjectId → FactStatus) : FactStatus :=
  (implementationStatus44 scope actor (fun job kind _ => membership job kind) basis).getD .undetermined

private def protection := protectRetiredLife.model.expected.protection
#guard
  [("1982-12-04", "1"), ("1988-04-12", "1"),
   ("1993-03-29", "1"), ("1999-03-15", "1"),
   ("2004-03-14", "1"), ("2018-03-11", "1")].all fun (edition, paragraph) =>
    let citing := { implementRetirement.model.reading.source with provision.edition := edition }
    (implementRetirement.retirementRef.resolve? citing).any fun use =>
      use.value == implementRetirement.retirement && use.target.provision.edition == edition &&
        use.target.provision.paragraph == paragraph
#guard (implementRetirement.retirementRef.resolve?
    { implementRetirement.model.reading.source with provision.edition := "unregistered" }).isNone

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.map (·.source.quotation)).eraseDups == national.map (·.quote)
#guard sentences.all (·.source.provision.paragraph == "1")
#guard national.map (·.kind) == ([implementRetirement.implementationFrame.modality?.getD .purpose] ++ protection.effect.positions.map (·.modality.value))

private def actor (id : ObjectId) : FactStatus :=
  if id == implementRetirement.state then .established else .negated
private def membership (worker employer : ObjectId) (status : FactStatus := .established) :
    ObjectId → ObjectId → FactStatus :=
  fun a b => if a == worker && b == employer then status else .negated
private def law (kind prescription : ObjectId) : FactStatus :=
  if kind == implementRetirement.law && prescription == implementRetirement.legalBasis
  then .established else .negated
#guard simpleImplementation44 .established actor
  (membership implementRetirement.employees implementRetirement.enterprise) law == .established
#guard simpleImplementation44 .established actor
  (membership implementRetirement.employees implementRetirement.institution) law == .established
#guard simpleImplementation44 .established actor
  (membership implementRetirement.officials implementRetirement.stateOrgan) law == .established
#guard simpleImplementation44 .established actor
  (membership implementRetirement.officials implementRetirement.enterprise) law == .negated
#guard simpleImplementation44 .established actor
  (membership implementRetirement.employees implementRetirement.stateOrgan) law == .negated
#guard simpleImplementation44 .established actor
  (membership implementRetirement.officials implementRetirement.stateOrgan) (fun _ _ => .undetermined) == .undetermined
#guard protection.effect.positions.map (·.modality.value) == [.right]
#guard protection.effect.governing.subjectBinding?.bind (·.value) == some protectRetiredLife.livelihood
#guard (protection.effect.governing.argumentAt? .obj).any fun arg =>
  arg.nominalFrames.any (fun nominal => nominal.head == protectRetiredLife.support &&
    nominal.directQualifications.map (·.modifier.value) ==
      [implementRetirement.state, protectRetiredLife.society])

private def retiree : ObjectId := ⟨"article44.case.retiree"⟩
private def otherRetiree : ObjectId := ⟨"article44.case.other"⟩
private def nativeProtection44 (who : ObjectId) (scope : FactStatus)
    (retirement : ObjectId → ObjectId → ObjectId → FactStatus)
    (observe : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) : Except ConditionError (FactStatus × List ScopedQualifiedMemberReport) :=
  let facts : ScopedQualifiedMemberCase :=
    { scope := scope
      holder := ⟨who, fun _ _ => .undetermined, retirement⟩
      memberRole := .obj
      qualifierRole := .nmod
      referent := fun edge => some edge.modifier.value
      identity := fun _ edge actual => FactStatus.ofBool (actual == edge.modifier.value)
      qualification := fun _ _ _ => .undetermined
      reference := fun _ => none
      observe := fun modality content edge provider =>
        if modality.value == .right then
          match content.subjectBinding?.bind (·.value) with
          | some livelihood => observe who provider livelihood edge.governed.value
          | none => .undetermined
        else .undetermined }
  protectRetiredLife.protection.query.evaluate facts

private def observedMeasures (subject : ObjectId) (retired stateStatus societyStatus : FactStatus) :=
  (nativeProtection44 subject .established
    (fun who kind action => if who == retiree && kind == protectRetiredLife.retiredPerson &&
      action == protectRetiredLife.actualRetirement then retired else .undetermined)
    (fun who actor target action =>
      if who != retiree || target != protectRetiredLife.livelihood || action != protectRetiredLife.support then .undetermined
      else if actor == implementRetirement.state then stateStatus
      else if actor == protectRetiredLife.society then societyStatus else .undetermined)).toOption.map fun (due,reports) =>
      (due, reports.map (fun (report : ScopedQualifiedMemberReport) => report.observation))

private def evidenceStatuses : List FactStatus := [.established, .negated, .undetermined]
#guard evidenceStatuses.all fun retired => evidenceStatuses.all fun a => evidenceStatuses.all fun b =>
  observedMeasures retiree retired a b == some (retired, [a,b])
#guard observedMeasures otherRetiree .established .established .established ==
  some (.undetermined,[.undetermined,.undetermined])
#guard protection.activeStatus (.established,.established) == .established
#guard protection.activeStatus (.established,.undetermined) == .undetermined
#guard protection.activeStatus (.established,.negated) == .negated

#guard implementRetirement.termEntries.get.any (fun r => r.spelling == "退休制度" && r.declaresTerm)

private def spanText (row : SentenceProjection) (span : Nat × Nat) : String :=
  ((row.source.quotation.drop span.1).take (span.2 - span.1)).toString
#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  row.tree.constituentSpans.any fun first =>
    spanText row first.span == "企业事业组织的职工" &&
    row.tree.constituentSpans.any (fun second =>
      spanText row second.span == "国家机关工作人员" && second.parent == first.parent)
private def governanceEvidence (fact : FactStatus) (lawKey basisKey : ObjectId) : FactStatus :=
  simpleImplementation44 .established actor
    (membership implementRetirement.officials implementRetirement.stateOrgan)
    (fun l b => if l == lawKey && b == basisKey then fact else .undetermined)
#guard [.established, .negated, .undetermined].all (fun evidence =>
  governanceEvidence evidence implementRetirement.law implementRetirement.legalBasis == evidence)
#guard governanceEvidence .established implementRetirement.legalBasis implementRetirement.law == .undetermined

private def markerUnder (row : SentenceProjection) (phrase marker : String) : Bool :=
  row.tree.constituentSpans.any fun parent =>
    parent.phrase && spanText row parent.span == phrase &&
    row.tree.constituentSpans.any (fun child =>
      !child.phrase && spanText row child.span == marker && child.parent == some parent.id)

#guard (sentences.filter (·.source.quotation.startsWith "国家依照")).all fun row =>
  markerUnder row "依照法律规定" "依照" &&
  markerUnder row "企业事业组织的" "的" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员" "和" &&
  markerUnder row "企业事业组织的职工和国家机关工作人员的" "的"
#guard (sentences.filter (·.source.quotation.startsWith "退休人员的")).all fun row =>
  markerUnder row "退休人员的" "的" && markerUnder row "国家和社会" "和" &&
  markerUnder row "国家和社会的" "的"

#print axioms implementRetirement.implementationFrame

open CnLaw.Semantics.Constitution
#guard sentences.all fun row =>
  let p := row.source.provision
  let pair := sentences.filter (·.source.provision.edition == p.edition)
  let groups := row.tree.subtrees.map fun n => n.children.map (String.join ∘ Tree.tokens)
  pair.length == 2 &&
    if row.source.quotation.startsWith "国家依照" then
      groups.contains ["依照", "法律规定"] && groups.contains ["企业", "事业"] &&
      groups.contains ["企业事业", "组织"] &&
      groups.contains ["企业事业组织的职工和国家机关工作人员的", "退休制度"]
    else groups.contains ["退休人员的", "生活"] && groups.contains ["国家", "和", "社会"]
#guard implementRetirement.termEntries.get.any fun r =>
  !r.declaresTerm && r.term == RuleOfLaw.constitutionalSupremacy.nationalLawTerm

private def event44 : ObjectId := ⟨"case"⟩
private def unit44 : ObjectId := ⟨"unit"⟩
private def system44 (e who employer role kind : ObjectId) (done : FactStatus) :=
  let frame := implementRetirement.implementationFrame
  let member := (fun (event person unit job group head : ObjectId) =>
      if event != event44 || person != retiree || unit != unit44 then .undetermined
      else if job == role && group == kind &&
        head == (if role == RestAndLeave.supportRest.employee then implementRetirement.organizationalScope
          else CivicSupervision.oversight.criticizedOrgan) then .established else .negated)
  let basis := (fun (event system l b : ObjectId) => if event == event44 && system == implementRetirement.retirementSystem
      then law l b else .undetermined)
  let performed := (fun (event g system : ObjectId) => if event == event44 && actor g == .established &&
      system == implementRetirement.retirementSystem then .established else .undetermined)
  let retired := (fun (event person action : ObjectId) => if event == event44 && person == retiree &&
      action == implementRetirement.retirement then done else .undetermined)
  ((do
    let argument ← frame.argumentAt? .obj
    let [target] := argument.nominalFrames | none
    let actual ← frame.subjectBinding?.bind (·.value)
    let [retirement] := target.directQualifications.filter (·.role == .compound) | none
    let due ← implementationStatus44 .established actor
      (member e who employer) (basis e target.head)
    return (due, performed e actual target.head, retired e who retirement.modifier.value)) :
      Option (FactStatus × FactStatus × FactStatus)).getD (.undetermined,.undetermined,.undetermined)

open implementRetirement (enterprise institution employees stateOrgan officials)
#guard enterprise != institution && employees != officials && stateOrgan != enterprise && stateOrgan != institution
#guard evidenceStatuses.all fun done =>
  [(employees, enterprise), (employees, institution), (officials, stateOrgan)].all fun (role, kind) =>
    let query := fun event person unit => system44 event person unit role kind done
    query event44 retiree unit44 == (.established, .established, done) &&
    query event44 otherRetiree unit44 == (.undetermined, .established, .undetermined) &&
    query unit44 retiree unit44 == (.undetermined, .undetermined, .undetermined) &&
    (query event44 retiree event44).1 == .undetermined
#guard [(officials, enterprise), (officials, institution), (employees, stateOrgan)].all fun (role, kind) =>
  (system44 event44 retiree unit44 role kind .established).1 == .negated

-- 保障只核退休人员身份，履行情况分别取自同一事件中对同一人的保障。
private def security44 (e who : ObjectId) (retired publicAid socialAid : FactStatus) :=
  (nativeProtection44 who .established
    (fun person k act => if e == event44 && person == retiree &&
      k == protectRetiredLife.retiredPerson && act == implementRetirement.retirement then retired else .undetermined)
    (fun person g obj act => if e != event44 || person != retiree ||
      obj != protectRetiredLife.livelihood || act != protectRetiredLife.support then .undetermined
      else if actor g == .established then publicAid
      else if g == protectRetiredLife.society then socialAid else .undetermined)).toOption.map fun (due,reports) =>
      (due, reports.map (fun (report : ScopedQualifiedMemberReport) => report.observation))
#guard evidenceStatuses.all fun r => evidenceStatuses.all fun a => evidenceStatuses.all fun b =>
  security44 event44 retiree r a b == some (r,[a,b])
#guard [(unit44, retiree), (event44, otherRetiree)].all fun (e,p) =>
  security44 e p .established .established .established ==
    some (.undetermined,[.undetermined,.undetermined])

-- Retired modifies the actual bound person; neither a generic action
-- nor a neighboring source condition supplies the classification.
#guard protectRetiredLife.syntax.qualifiedNominalAt `retiredPerson ==
  some (protectRetiredLife.retiredPerson,[implementRetirement.retirement])
#guard (protectRetiredLife.syntax.qualifiedNominalAt `actualRetirement).isNone
#guard
  let original := protectRetiredLife.syntax
  let changed : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree CnLaw.LegalModel.ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``protectRetiredLife.actualRetirement then node.withDependency .obj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.qualifiedNominalAt `retiredPerson).isNone

#guard article44.retainedEditions.all fun edition =>
  (implementRetirement.implementationFrame.queryAt edition).any fun query =>
    query.value.modality? == some .duty &&
    query.value.subjectBinding?.bind (·.value) == some implementRetirement.state &&
    query.value.legalProvision? == some (implementRetirement.law,implementRetirement.legalBasis) &&
    (query.value.argumentAt? .obj).any fun argument => argument.nominalFrames.any fun frame =>
      frame.head == implementRetirement.retirementSystem &&
      (frame.directQualifications.filter (·.role == .nmod)).map (·.modifier.value) ==
        [implementRetirement.employees,implementRetirement.officials]
CNLAW-END-TESTS -/
