import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»

/-!
# 宪法总纲：集体经济组织的自主与民主管理

1993 年删除接受国家计划指导的前提，保留遵守有关法律。
同年改写第二款主体及「依照法律规定」的位置；不把旧版明确的全体劳动者主体自动带入新版。
-/
namespace CnLaw.Semantics.Constitution.CollectiveEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel
open CnLaw.Semantics.Constitution.StateEnterprise
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)
open CnLaw.Semantics.Constitution.EconomicSystem (publicOwnershipFoundation)

formalized_article article17
  retained_from .enacted1982
  where
  | S economicAutonomy source 17 "1"
    -- AI 层级原文：句子｜集体经济组织在接受国家计划指导和遵守有关法律的前提下，有独立进行经济活动的自主权。
      ({ conclusion := "符合当版所列条件的集体经济组织有独立进行经济活动的自主权。",
         scopeNote := "1993 年删除接受国家计划指导的前提；保留须遵守有关法律。",
         value := assessAutonomy organization domain collectiveCharacter prerequisites })
    | NOUN export_term collectiveOrganizationTerm  -- AI 层级原文：名词短语｜集体经济组织
      | ADJ "集体" =>
          model collectiveCharacter : ObjectId := ⟨"cn.constitution.art17.collectiveCharacter"⟩ =>
            { explanation := "限定组织的集体性质，不要求是第八条的农村组织。" }
      | NOUN "经济" =>
          model domain := publicOwnershipFoundation.economicDomain =>
            { explanation := "限定组织所在的经济领域。" }
      | NOUN "组织" =>
          model organization : ObjectId := ⟨"cn.constitution.art17.collectiveEconomicOrganization"⟩ =>
              { explanation := "这里是一般组织类别，不限于第八条农村经济组织，也不由名称推定已归类。" }
    | ADP .adjunction model prerequisites :=  -- AI 层级原文：介词短语·修饰｜在接受国家计划指导和遵守有关法律的前提下
        (if historical.isSome != legacyConjunction.isSome then none else
          some (legacyConjunction, fun (scope : FactStatus) (lawEvidence : ObjectId → ObjectId → ObjectId → FactStatus)
              (planEvidence : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) =>
            (withinScope scope, underCondition (asCondition precondition
              (lawEvidence compatibleLaw law relevance)),
              historical.elim .established (fun (accept, target, plan, issuer) =>
                planEvidence accept target plan issuer))))
      | ADP "在" =>
          model withinScope := FactStatus.and =>
            { explanation := "在该前提下的权利限于本款活动。" }
      | NOUN  -- AI 层级原文：名词短语｜接受国家计划指导和遵守有关法律的前提
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜接受国家计划指导和遵守有关法律的
          | VERB through .amended1988 model historical :=  -- AI 层级原文：动词短语｜接受国家计划指导
              (planDirection, guidance, guidancePlan, guidanceIssuer)
            | VERB "接受" =>
                model planDirection : ObjectId := ⟨"cn.constitution.art17.planGuidance"⟩ =>
                  { explanation := "旧版额外要求接受国家计划指导，删除后不再是本句条件。" }
            | NOUN  -- AI 层级原文：名词短语｜国家计划指导
              | NOUN "国家" =>
                  model guidanceIssuer := stateNature.subject =>
                    { explanation := "国家为旧版计划指导所属主体。" }
              | NOUN "计划" =>
                  model guidancePlan : ObjectId := ⟨"cn.constitution.art17.guidancePlan"⟩ =>
                    { explanation := "旧版的计划对象，不延续到 1993 年后的本款条件。" }
              | NOUN "指导" =>
                  model guidance : ObjectId := ⟨"cn.constitution.art17.nationalPlanGuidance"⟩ =>
                    { explanation := "接受的客体是计划指导，不是全面完成计划。" }
          | CCONJ "和" through .amended1988 =>
              model legacyConjunction := FactStatus.and =>
                { explanation := "旧版的两项前提共同成立。" }
          | VERB  -- AI 层级原文：动词短语｜遵守有关法律
            | VERB "遵守" =>
                model compatibleLaw : ObjectId := ⟨"cn.constitution.art17.complyRelevantLaw"⟩ =>
                    { explanation := "各版均要求遵守有关法律。" }
            | NOUN  -- AI 层级原文：名词短语｜有关法律
              | ADJ "有关" =>
                  model relevance : ObjectId := ⟨"cn.constitution.art17.legalRelevance"⟩ =>
                    { explanation := "只要求遵守有关法律，不把不相干的法律当证据。" }
              | NOUN "法律" =>
                  model law : ObjectId := ⟨"cn.constitution.art17.relevantStatute"⟩ =>
                    { explanation := "与该经济活动有关的法律。" }
          | PART "的" =>
              model asCondition : (ObjectId → FactStatus → PropertyAttribution ObjectId FactStatus) :=
                (fun key status => ⟨key, status⟩) =>
                  { explanation := "前提所限定的是本款自主权，不是第二款的管理职责。" }
        | NOUN "前提" =>
            model precondition : ObjectId := ⟨"cn.constitution.art17.autonomyPrecondition"⟩ =>
              { explanation := "新旧版列明的前提不同，不能自动沿用已删条件。" }
      | ADP "下" =>
          model underCondition : (PropertyAttribution ObjectId FactStatus → FactStatus) :=
            (fun premise => if premise.subject == economicAutonomy.precondition then premise.property else .negated) =>
            { explanation := "回指在字引出的整组前提。" }
    | PUNCT "，"
    | VERB model assessAutonomy :=  -- AI 层级原文：动词短语｜有独立进行经济活动的自主权
        (fun organization domain collectiveCharacter (prerequisites :
            Option (Option (FactStatus → FactStatus → FactStatus) ×
              (FactStatus → (ObjectId → ObjectId → ObjectId → FactStatus) →
                (ObjectId → ObjectId → ObjectId → ObjectId → FactStatus) →
                (FactStatus → FactStatus) × FactStatus × FactStatus))) => do
          guard (domain == activityDomain && collectiveCharacter == economicAutonomy.collectiveCharacter)
          let (joinConditions, evidence) ← prerequisites
          let entitlement := attributed conduct autonomyModality
          let effective := { (autonomy joinConditions) with effect := entitlement.property }
          return (organization, effective, fun (scope : FactStatus) (identity : ObjectId → FactStatus)
              lawEvidence planEvidence (requested : ObjectId → ObjectId → ObjectId → FactStatus) =>
            let (restrictedScope, lawful, planned) := evidence scope lawEvidence planEvidence
            effective.activeStatus
              (restrictedScope (independent requested entitlement.subject activity activityDomain),
                identity organization, lawful, planned)))
      | VERB "有" =>
          model autonomy :=
            (fun (joinConditions : Option (FactStatus → FactStatus → FactStatus)) => scopedRule NKind.right
              (fun (actor, law, plan) => FactStatus.and actor ((joinConditions.getD fun law _ => law) law plan))) =>
              { explanation := "旧版两项前提须共同具备；新版不使用计划指导证据作为本句前提。" }
      | NOUN  -- AI 层级原文：名词短语｜独立进行经济活动的自主权
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜独立进行经济活动的
          | ADV "独立" =>
              model independent :=
                (fun requested (act target field : ObjectId) =>
                  Observation.read (act, target, field) requested) =>
                  { explanation := "核所问是否属独立进行经济活动；不以已实际进行为享有权利的条件。" }
          | VERB "进行" =>
              model conduct : ObjectId := ⟨"cn.constitution.art17.conductActivity"⟩ =>
                { explanation := "自主权指行为的独立进行，不另设给付。" }
          | NOUN  -- AI 层级原文：名词短语｜经济活动
            | NOUN "经济" =>
                model activityDomain := publicOwnershipFoundation.economicDomain =>
                  { explanation := "所进行的是经济活动。" }
            | NOUN "活动" =>
                model activity : ObjectId := ⟨"cn.constitution.art17.economicActivity"⟩ =>
                  { explanation := "是权利指向的活动，不等同于企业身份。" }
          | PART "的" =>
              model attributed : (ObjectId → NKind → PropertyAttribution ObjectId NKind) :=
                (fun act kind => ⟨act, kind⟩) =>
                  { explanation := "将自主权限于独立进行经济活动。" }
        | NOUN "自主权" =>
            model autonomyModality : NKind := .right =>
              { explanation := "组织有独立进行经济活动的自主权，适用条件取各版原文。" }
    | PUNCT "。"

  | S democraticGovernance source 17 "2"
    -- AI 层级原文：句子｜集体经济组织依照法律规定实行民主管理，由它的全体劳动者选举和罢免管理人员，决定经营管理的重大问题。
      ({ conclusion := "集体经济组织实行民主管理；选举罢免和重大决策按实际版次核对。", scopeNote := "旧版明确全体劳动者。新版主体不据本句自动认定；法律依据按实际附着读法。", value := some governanceFrames })
    | S as governanceFrames
      | S
        | NOUN .nsubj use_term economicAutonomy.collectiveOrganizationTerm  -- AI 层级原文：名词短语｜集体经济组织
          | ADJ "集体" .amod =>
              model collectiveCharacter := economicAutonomy.collectiveCharacter =>
                { explanation := "复用首款的集体性质。" }
          | NOUN "经济" .compound =>
              model domain := publicOwnershipFoundation.economicDomain =>
                { explanation := "与首款是同一组织所属领域。" }
          | NOUN "组织" =>
              model organization := economicAutonomy.organization =>
                  { explanation := "直接复用首款的同一组织类别。" }
        | VERB model democracy : NKind := .duty  -- AI 层级原文：动词短语｜依照法律规定实行民主管理
          | ADP .adjunction .obl through .amended1988
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            | ADP "依照",
                { explanation := "旧版直接限定实行民主管理。", value := .term democraticGovernance.oldLaw }
            | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  model oldStatute : ObjectId := ⟨"cn.constitution.art17.managementStatute"⟩ =>
                    { explanation := "旧版法律限定实行民主管理这一支。" }
              | NOUN "规定" =>
                  model oldLaw : ObjectId := ⟨"cn.constitution.art17.managementLegalBasis"⟩ =>
                    { explanation := "旧版「依照法律规定」直接连接实行民主管理。" }
          | VERB "实行" =>
              model manage : ObjectId := ⟨"cn.constitution.art17.practiceDemocraticManagement"⟩ =>
                { explanation := "各版保留实行民主管理职责。" }
          | NOUN .obj use_term democraticManagement.democraticManagementTerm  -- AI 层级原文：名词短语｜民主管理
            | ADJ "民主" .amod =>
                model democraticCharacter : ObjectId := ⟨"cn.constitution.art17.democraticCharacter"⟩ =>
                  { explanation := "限定实行的是民主管理。" }
            | NOUN "管理" =>
                model management : ObjectId := ⟨"cn.constitution.art17.democraticManagement"⟩ =>
                  { explanation := "制度性管理不代替具体人事和经营管理决定。" }
          , { description := "实行民主管理的职责按其实际法源范围。",
              formalization := fun node => model democracy : NKind := .duty => node }
      | PUNCT "，"
      | S .conj
        | VERB
          | ADP .adjunction .obl through .amended1988  -- AI 层级原文：介词短语·修饰｜由它的全体劳动者
            | ADP "由" => model actorRole : ArgumentStructure.ThetaRole := .agent =>
                { explanation := "旧版明确后续行为由该组织的全体劳动者实施。" }
            | NOUN .obl  -- AI 层级原文：名词短语｜它的全体劳动者
              | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜它的
                | PRON "它" =>
                    model antecedent := democraticGovernance.organization =>
                      { explanation := "指本句的集体经济组织。" }
                | PART "的" .case, { explanation := "劳动者须属于代词回指的那个组织。" }
              | NOUN  -- AI 层级原文：名词短语｜全体劳动者
                | DET "全体" .det =>
                    model everyone : ScopeQuantifier := .universal =>
                      { explanation := "限定该组织劳动者整体，未规定表决一致。" }
                | NOUN "劳动者" =>
                    model workers : ObjectId := ⟨"cn.constitution.art17.allWorkersOfOrganization"⟩ =>
                      { explanation := "旧版明列该组织全体劳动者共同参与，不指每一个人可单独决定。" }
          | ADP .adjunction .obl retained_from .amended1993
            -- AI 层级原文：介词短语·修饰｜依照法律规定
            , { description := "新版「依照法律规定」的可比较修饰范围。"
                syntaxCandidates := [{
                  key := some `personnelOnly
                  fromTargets := [`collectiveOperations]
                  target := `personnelOperations
                  reason := "近接「选举和罢免」允许较窄读法；默认把两个并列谓语都放入同一修饰范围。" }] }
            | ADP "依照",
                { explanation := "新版限定后续人事行为，是否及于重大问题按句法读法选择。", value := .term democraticGovernance.newLaw }
            | NOUN .obl  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  model newStatute : ObjectId := ⟨"cn.constitution.art17.decisionStatute"⟩ =>
                    { explanation := "新版法律依据关联后续人事与决定。" }
              | NOUN "规定" =>
                  model newLaw : ObjectId := ⟨"cn.constitution.art17.decisionLegalBasis"⟩ =>
                    { explanation := "新版明确给人事和重大决策组留下法定依据。" }
          | VERB  -- AI 层级原文：动词短语｜选举和罢免管理人员，决定经营管理的重大问题
            | VERB  -- AI 层级原文：动词短语｜选举和罢免管理人员
              | VERB  -- AI 层级原文：动词短语｜选举和罢免
                | VERB "选举" =>
                    model elect : ObjectId := ⟨"cn.constitution.art17.elect"⟩ =>
                        { explanation := "选举管理人员。" }
                | CCONJ "和", { explanation := "两种行为各自取证。" }
                | VERB "罢免" .conj =>
                    model remove : ObjectId := ⟨"cn.constitution.art17.remove"⟩ =>
                        { explanation := "罢免管理人员；与选举分开。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜管理人员
                | NOUN "管理" .compound =>
                    model personnelRole : ObjectId := ⟨"cn.constitution.art17.managingPersonnelRole"⟩ =>
                      { explanation := "选任和罢免限于具有管理角色的人员。" }
                | NOUN "人员" =>
                    model personnel : ObjectId := ⟨"cn.constitution.art17.managingPersonnel"⟩ =>
                      { explanation := "两项人事行为共享这个客体。" }
              , { description := "选举、罢免共用管理人员这一对象。"
                  syntaxRef := some `personnelOperations }
            | PUNCT "，"
            | VERB .conj  -- AI 层级原文：动词短语｜决定经营管理的重大问题
              | VERB "决定" =>
                  model decisionAction : ObjectId := ⟨"cn.constitution.art17.decide"⟩ =>
                    { explanation := "决定重大经营管理问题，和选举罢免分开核对。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜经营管理的重大问题
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜经营管理的
                  | NOUN  -- AI 层级原文：名词短语｜经营管理
                    | NOUN "经营" =>
                        model operations : ObjectId := ⟨"cn.constitution.art17.businessOperations"⟩ =>
                          { explanation := "限定重大问题涉及经营管理。" }
                    | NOUN "管理" .conj =>
                        model administration : ObjectId := ⟨"cn.constitution.art17.businessAdministration"⟩ =>
                          { explanation := "与经营共同限定重大问题。" }
                  | PART "的" .case, { explanation := "问题限于经营管理中的重大事项。" }
                | ADJ "重大" .amod =>
                    model major : ObjectId := ⟨"cn.constitution.art17.majorCharacter"⟩ =>
                      { explanation := "不是任意日常经营管理问题。" }
                | NOUN "问题" =>
                    model majorQuestion : ObjectId := ⟨"cn.constitution.art17.majorQuestion"⟩ =>
                        { explanation := "决策限于经营管理的重大问题。" }
            , { description := "人事与重大经营决策构成并列谓语组。"
                syntaxRef := some `collectiveOperations }

      | PUNCT "。"

end CnLaw.Semantics.Constitution.CollectiveEnterprise

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.Quantifiers
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CollectiveEnterprise

private def sentences := article17.reviewProjection.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6

#guard (economicAutonomy.modelAt .enacted1982).any (fun m =>
  m.expected.2.1.effect == .right &&
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .negated)
#guard (economicAutonomy.modelAt .amended1993).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .established, .negated) == .established)
#guard (economicAutonomy.modelAt .amended2018).any (fun m =>
  m.expected.2.1.activeStatus (.established, .established, .undetermined, .established) == .undetermined)

private def economicActivity (e : Edition) (law plan : FactStatus) :=
  (economicAutonomy.modelAt e).map fun m =>
    m.expected.2.2 .established (fun id => if id == economicAutonomy.organization then .established else .negated)
      (fun condition statute scope =>
        if condition == economicAutonomy.compatibleLaw && statute == economicAutonomy.law &&
          scope == economicAutonomy.relevance then law else .negated)
      (fun condition guidance planId issuer =>
        if condition == economicAutonomy.planDirection && guidance == economicAutonomy.guidance &&
          planId == economicAutonomy.guidancePlan && issuer == economicAutonomy.guidanceIssuer then plan else .negated)
      (fun act obj field => if act == economicAutonomy.conduct && obj == economicAutonomy.activity &&
        field == CnLaw.Semantics.Constitution.EconomicSystem.publicOwnershipFoundation.economicDomain then .established else .negated)


#guard economicActivity .enacted1982 .established .undetermined == some .undetermined
#guard economicActivity .amended1993 .established .undetermined == some .established
#guard economicActivity .amended2018 .undetermined .established == some .undetermined
#guard (economicAutonomy.termOccurrencesAt .enacted1982).any
  (fun e => e.declaresTerm && e.spelling == "集体经济组织")
#guard (democraticGovernance.termOccurrencesAt .amended2018).any
  (fun e => !e.declaresTerm && e.spelling == "民主管理")

private def nativeGovernanceSource (edition : Edition) : Option NativeSentenceSource :=
  ((article17.nativeSourcesAt edition).filter (·.name == `democraticGovernance)).head?

private def governanceForSyntax (edition : Edition) (choice : Option Lean.Name) :
    Except SyntaxSelectionError
      (FactStatus → (ObjectId → FactStatus) → (ObjectId → ObjectId → ScopeQuantifier → FactStatus) →
       (ObjectId → ObjectId → FactStatus) → (ObjectId → ObjectId → List ObjectId → FactStatus) →
       FactStatus × FactStatus × FactStatus × FactStatus) := do
  let some source := nativeGovernanceSource edition | throw .invalidCandidateTree
  let some frames := source.predicateFramesForChoice? choice | throw .invalidCandidateTree
  let [management] := frames.filter (·.predicate == some democraticGovernance.manage) |
    throw .invalidCandidateTree
  let some organization := management.subjectBinding?.bind (·.value) | throw .invalidCandidateTree
  return fun scope identity body legal conduct =>
    let report := source.predicateObservations
      { party := .observed (fun _ => .established)
        scope := scope.and (identity organization)
        context := fun frame argument _ =>
          match argument.nominalFrames with
          | [target] =>
            if argument.role == .obl then
              if argument.adposition.any (fun head =>
                  head.2.any (·.meaning == some (.participantRole .agent))) then
                match target.modifierAt? .nmod, frame.quantifiedArguments? with
                | some owner, some [binder] =>
                  if binder.role == .obl && binder.domain == target.headBinding.optionalObject
                  then body owner.value target.head binder.quantifier.value else .undetermined
                | _, _ => .undetermined
              else
                match target.modifierAt? .nmod with
                | some statute => legal statute.value target.head
                | none => .undetermined
            else .undetermined
          | _ => .undetermined
        performed := fun frame target =>
          if frame.predicate == some democraticGovernance.manage then .established
          else frame.predicate.map (fun action =>
            conduct action target.head target.qualifiers) |>.getD .undetermined
        qualification := fun _ _ _ => .established } choice
    let result := report.toOption.getD []
    let status := fun action => match result.filter (·.frame.predicate == some action) with
      | [row] => FactStatus.all (row.targets.map (·.observation))
      | _ => .undetermined
    (status democraticGovernance.manage,status democraticGovernance.elect,
      status democraticGovernance.remove,status democraticGovernance.decisionAction)

private def governance (edition : Edition) (which : Option Lean.Name) (basis workers : FactStatus) :=
  (governanceForSyntax edition which).toOption.map fun run =>
    run .established (fun id => if id == economicAutonomy.organization then .established
      else .negated)
      (fun group who quantifier => if group == economicAutonomy.organization &&
        who == democraticGovernance.workers && quantifier == .universal then workers else .negated)
      (fun statute law => if (law == democraticGovernance.oldLaw && statute == democraticGovernance.oldStatute) ||
          (law == democraticGovernance.newLaw && statute == democraticGovernance.newStatute)
        then basis else .negated)
      (fun act obj role => if obj == democraticGovernance.personnel && role == [democraticGovernance.personnelRole] &&
          [democraticGovernance.elect, democraticGovernance.remove].contains act then .established
        else if act == democraticGovernance.decisionAction && obj == democraticGovernance.majorQuestion &&
          role.length == 3 && [democraticGovernance.major, democraticGovernance.operations,
            democraticGovernance.administration].all role.contains then .established else .negated)

#guard governance .enacted1982 none .negated .established ==
  some (.negated, .established, .established, .established)
#guard governance .amended1993 none .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .undetermined)
#guard governance .amended1993 (some `personnelOnly) .undetermined .negated ==
  some (.established, .undetermined, .undetermined, .established)
#guard governance .enacted1982 (some `personnelOnly) .established .established == none
#guard governance .amended2018 (some `unknown) .established .established == none

private def removeSlot (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) : ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let newLabel := match label with
      | .terminal cat token =>
        if cat.anchor.any (·.slot == slot) then
          .terminal { cat with tokenLayout := .token, anchor := none } token else label
      | _ => label
    RoseTree.node newLabel children

#guard ((democraticGovernance.retainedSyntax .amended2018).join).any fun original =>
  let bad := removeSlot `newLaw original
  (original.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticGovernance.retainedSource.evaluate .amended2018 bad).isNone

private def redirectPersonnelTarget (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let text := String.join (children.flatMap fun (part : ClauseTree ReviewTypeBinding) =>
      part.components.map (·.text))
    let note := label.cat.note.getD { description := "" }
    let updated := if note.syntaxRef == some `personnelOperations then
      some { note with syntaxRef := none }
      else if text == "决定经营管理的重大问题" then some { note with syntaxRef := some `personnelOperations }
      else label.cat.note
    let result := match label with
      | .phrase category kind => .phrase { category with note := updated } kind
      | _ => label
    RoseTree.node result children

#guard (nativeGovernanceSource .amended2018).any fun source =>
  let redirected := redirectPersonnelTarget source.tree
  (source.tree.components.map (·.text)) == (redirected.components.map (·.text)) &&
  redirected.syntaxReferenceProblems.isEmpty &&
  ({source with originCertificate := none, tree := redirected}).predicateFramesForChoice? (some `personnelOnly) == none

#guard (governanceForSyntax .amended2018 none).toOption.any (fun query =>
  query .established
    (fun id => if id == economicAutonomy.organization then .established else .negated)
    (fun _ _ _ => .negated)
    (fun _ _ => .established)
    (fun act target kind =>
      if act == democraticGovernance.elect && target == democraticGovernance.majorQuestion then .established
      else if act == democraticGovernance.remove && target == democraticGovernance.personnel &&
          kind == [democraticGovernance.personnelRole] then .undetermined else .negated)
    == (.established, .negated, .undetermined, .negated))
#guard ((economicAutonomy.retainedSyntax .enacted1982).join).any fun original =>
  let damaged := removeSlot `guidance original
  (original.components.map (·.text)) == (damaged.components.map (·.text)) &&
  (economicAutonomy.retainedSource.evaluate .enacted1982 damaged).isNone

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard ((economicAutonomy.retainedSyntax .enacted1982).join).any fun old =>
  (economicAutonomy.retainedSource.evaluate .amended1993 old).isNone
#guard ((democraticGovernance.retainedSyntax .amended1993).join).any fun newer =>
  (democraticGovernance.retainedSource.evaluate .amended1988 newer).isNone

-- 同文错挂：把依照法律规定移作另一个角色，而不改变原文。
#guard (nativeGovernanceSource .amended2018).any fun source =>
  let bad : ClauseTree ReviewTypeBinding := source.tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if (node.value.cat.note.any (fun note => note.syntaxCandidates.any (·.key == some `personnelOnly)))
    then node.withDependency .obj else node
  source.tree.components.map (·.text) == bad.components.map (·.text) &&
    ({source with originCertificate := none, tree := bad}).predicateFramesForChoice? (some `personnelOnly) == none &&
    (democraticGovernance.retainedSource.evaluate .amended2018 bad).isNone

#guard [.enacted1982, .amended1988].all fun e =>
  governance e none .established .undetermined ==
    some (.established, .undetermined, .undetermined, .undetermined) &&
  economicActivity e .established .negated == some .negated &&
  governance e none .established .negated == some (.established, .negated, .negated, .negated)
#guard [.amended1993, .amended1999, .amended2004, .amended2018].all fun e =>
  governance e none .established .negated == some (.established, .established, .established, .established) &&
  economicActivity e .established .negated == some .established &&
  governance e (some `personnelOnly) .negated .negated == some (.established, .negated, .negated, .established)

open CnLaw.Semantics.Constitution.StateEnterprise in
#guard (economicAutonomy.modelAt .enacted1982).any fun m =>
  let assess := m.expected.2.2 .established
  let yes := fun (_ : ObjectId) => FactStatus.established
  let evidence := fun (_ _ _ : ObjectId) => FactStatus.established
  let planned := fun (_ _ _ : ObjectId) (_ : ObjectId) => FactStatus.established
  assess (fun id => if id == operateAutonomously.stateRun then .established else .negated)
    evidence planned evidence == .negated &&
  assess yes evidence (fun act _ _ _ =>
    if act == operateAutonomously.fulfill then .established else .negated) evidence == .negated &&
  assess yes evidence planned (fun _ _ _ => .undetermined) == .undetermined &&
  assess yes evidence planned (fun _ obj _ =>
    if obj == operateAutonomously.oldManagement then .established else .negated) == .negated

#guard (governanceForSyntax .amended2018 none).toOption.any fun query =>
  query .established (fun _ => .established) (fun _ _ _ => .negated)
    (fun key _ => if key == democraticGovernance.newStatute then .established else .negated)
    (fun act _ _ =>
      if act == democraticGovernance.elect then .established
      else if act == democraticGovernance.remove then .undetermined
      else if act == democraticGovernance.majorQuestion then .established else .negated)
    == (.established, .established, .undetermined, .negated)
open democraticGovernance in
#guard article17.retainedEditions.all fun ed =>
  (nativeGovernanceSource ed).any fun source =>
    source.predicateFrames?.any fun frames =>
      frames.map (·.predicate) == [some manage,some elect,some remove,some decisionAction] &&
      (frames[0]?).any (fun frame =>
        frame.modality?.isNone &&
        frame.subjectBinding?.any (·.value == some organization) &&
        match frame.scopedModalities with
        | [binding] =>
          binding.value == .duty &&
          binding.declaration == ``democraticGovernance.democracy &&
          binding.source.depth < frame.headSource.depth &&
          binding.source == frame.headSource.take binding.source.depth &&
          (source.tree.subtreeAt binding.source).any
            (fun actual => actual.value.cat.fields.contains binding.declaration)
        | _ => false) &&
      let remaining := frames.drop 1
      remaining.all (fun frame => frame.subjectBindings?.isNone &&
        frame.modality?.isNone && frame.scopedModalities.isEmpty) &&
      if [.enacted1982,.amended1988].contains ed then
        remaining.all (fun frame =>
          frame.quantifiedArguments?.any fun q => q.length == 1 && q.all
            (fun actor => actor.domain.value == some workers && actor.quantifier.value == .universal)) &&
        (source.predicateFramesForChoice? (some `personnelOnly)).isNone
      else remaining.all (fun frame =>
        frame.quantifiedArguments?.any List.isEmpty) &&
        (source.predicateFramesForChoice? (some `personnelOnly)).any fun selected =>
          selected.length == frames.length &&
          selected.all (fun frame =>
            let basis := frame.arguments.any (fun argument =>
              argument.bindings.any (·.value == some newLaw))
            basis == [elect,remove].contains (frame.predicate.getD manage))

#guard (governanceForSyntax .amended1988 none).toOption.any fun query =>
  [FactStatus.established,.negated,.undetermined].all fun election =>
  [FactStatus.established,.negated,.undetermined].all fun removal =>
  [FactStatus.established,.negated,.undetermined].all fun decision =>
    query .established (fun _ => .established) (fun _ _ _ => .established)
      (fun _ _ => .established)
      (fun action _ _ => if action == democraticGovernance.elect then election
        else if action == democraticGovernance.remove then removal else decision) ==
      (.established,election,removal,decision)

CNLAW-END-TESTS -/
