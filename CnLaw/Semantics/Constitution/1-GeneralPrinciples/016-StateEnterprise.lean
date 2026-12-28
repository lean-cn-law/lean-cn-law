import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Effects
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»

/-!
# 宪法总纲：国有企业经营自主与民主管理

1993 年两款均由「国营企业」改为「国有企业」，首款不再列原有的两项前提。
不据这处改文断言跨法等义，也不把第二款保障民主管理的方式清单读成封闭列举。
-/
namespace CnLaw.Semantics.Constitution.StateEnterprise

open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects
open CnLaw.Semantics.Constitution.GeneralPrinciple (stateNature)

formalized_article article16
  retained_from .enacted1982
  where
  | S operateAutonomously source 16 "1"
    -- AI 层级原文：句子｜国营企业在服从国家的统一领导和全面完成国家计划的前提下，在法律规定的范围内，有经营管理的自主权。
    model operatingRight
    | NOUN .nsubj through .amended1988 condition runEnterprise export_term stateRunTerm  -- AI 层级原文：名词短语｜国营企业
      | ADJ "国营" .amod =>
          model stateRun : ObjectId := ⟨"cn.constitution.art16.stateRunEnterprise"⟩ =>
              { explanation := "「国营」在「国营企业」中限定企业性质，可读作「国家经营」。本条规定适用范围，具体企业的经营关系另需证据。" }
      | NOUN "企业" =>
          model runEnterprise : ObjectId := ⟨"cn.constitution.art16.enterpriseCategory"⟩ =>
            { explanation := "旧版的主体仍是企业，须按国营性质核对。" }
    | NOUN .nsubj retained_from .amended1993 condition ownedEnterprise export_term stateOwnedTerm  -- AI 层级原文：名词短语｜国有企业
      | ADJ "国有" .amod =>
          model stateOwned : ObjectId := ⟨"cn.constitution.art16.stateOwnedEnterprise"⟩ =>
              { explanation := "「国有」在「国有企业」中限定企业性质，可读作「国家所有」。本条规定适用范围，具体企业的所有关系另需证据。" }
      | NOUN "企业" =>
          model ownedEnterprise := operateAutonomously.runEnterprise =>
            { explanation := "新版的主体仍是企业，不能以国有资产代替。" }
    | ADP .adjunction .advmod through .amended1988
      | ADP "在",
          { explanation := "引出同句旧版列明的两项共同前提。", value := .term operateAutonomously.precondition }
      | NOUN .obl  -- AI 层级原文：名词短语｜服从国家的统一领导和全面完成国家计划的前提
        | VERB .adjunction  -- AI 层级原文：动词短语·修饰｜服从国家的统一领导和全面完成国家计划的
          | VERB .all  -- 旧版两项并列前提；外层「的」限定整个词组。
            | VERB  -- AI 层级原文：动词短语｜服从国家的统一领导
              | VERB "服从" =>
                  model follow : ObjectId := ⟨"cn.constitution.art16.followUnifiedStateLeadership"⟩ =>
                      { explanation := "服从国家统一领导是旧版独立条件。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家的统一领导
                | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜国家的
                  | NOUN "国家" =>
                      model leader := stateNature.subject =>
                        { explanation := "旧版服从的是国家的统一领导。" }
                  | PART "的" .case , { explanation := "标明国家对领导的所属限定。" }
                | ADJ "统一" .amod =>
                    model unity : ObjectId := ⟨"cn.constitution.art16.unifiedLeadership"⟩ =>
                      { explanation := "限定被服从的领导的统一性。" }
                | NOUN "领导" =>
                    model leadership : ObjectId := ⟨"cn.constitution.art16.stateLeadership"⟩ =>
                      { explanation := "旧版第一项前提的客体。" }
            | CCONJ "和", { explanation := "旧版的两个前提共同成立。" }
            | VERB .conj  -- AI 层级原文：动词短语｜全面完成国家计划
              | ADV "全面" .advmod =>
                  model completePlan : ObjectId := ⟨"cn.constitution.art16.fulfillStatePlanCompletely"⟩ =>
                    { explanation := "限定所需完成国家计划的程度，不能以部分完成替代。" }
              | VERB "完成" =>
                  model fulfill := operateAutonomously.completePlan =>
                      { explanation := "全面完成国家计划是另一项旧版条件。" }
              | NOUN .obj  -- AI 层级原文：名词短语｜国家计划
                | NOUN "国家" .nmod =>
                    model planIssuer := stateNature.subject =>
                      { explanation := "限定计划所属的主体，而非完成计划的企业。" }
                | NOUN "计划" =>
                    model plan : ObjectId := ⟨"cn.constitution.art16.statePlan"⟩ =>
                      { explanation := "另一旧版前提要求全面完成国家计划。" }
          | PART "的"
        | NOUN "前提" =>
            model precondition : ObjectId := ⟨"cn.constitution.art16.historicalPreconditions"⟩ =>
              { explanation := "旧版并列的两个前提，不能只查其一。" }
      | ADP "下" .«case», { explanation := "旧版前提范围止于此。" }
      | PUNCT "，"
    | VERB
      | ADP .adjunction .advmod
        | ADP "在", { explanation := "在与内合读，适用范围须由该法律规定支持。" }
        | NOUN .obl condition legalScope  -- AI 层级原文：名词短语｜法律规定的范围
          | NOUN .adjunction .nmod  -- AI 层级原文：名词短语·修饰｜法律规定的
            | NOUN  -- AI 层级原文：名词短语｜法律规定
              | NOUN "法律" .nmod =>
                  model statute : ObjectId := ⟨"cn.constitution.art16.managementStatute"⟩ =>
                    { explanation := "法定范围来自适用的法律。" }
              | NOUN "规定" =>
                  model prescription : ObjectId := ⟨"cn.constitution.art16.managementPrescription"⟩ =>
                    { explanation := "须有适用于经营的规定。" }
            | PART "的" .case, { explanation := "范围限定在该法所作规定之内。" }
          | NOUN "范围" =>
              model legalScope : ObjectId := ⟨"cn.constitution.art16.statutoryManagementScope"⟩ =>
                  { explanation := "新版仍须在法律规定的范围内。" }
        | ADP "内" .«case», { explanation := "各版都保留法律范围。" }
      | VERB through .amended1988
        | PUNCT "，"
        | VERB "有" =>
            model holding : NormativeAscription := .ascribes =>
              { explanation := "动词指向旧版的自主权。" }
        | NOUN .obj  -- AI 层级原文：名词短语｜经营管理的自主权
          | VERB .adjunction .acl  -- AI 层级原文：动词短语·修饰｜经营管理的
            | VERB
              | VERB "经营" =>
                  model oldOperation : ObjectId := ⟨"cn.constitution.art16.enterpriseOperation"⟩ =>
                    { explanation := "旧版自主权的经营方面。" }
              | VERB "管理" .conj =>
                  model oldManagement : ObjectId := ⟨"cn.constitution.art16.enterpriseManagement"⟩ =>
                    { explanation := "旧版自主权的管理方面。" }
            | PART "的"
          | NOUN "自主权" =>
              model oldRight : NKind := .right =>
                { explanation := "旧版以名词「自主权」明示权利；条件仍由原文限定。" }
      | VERB retained_from .amended1993
        -- AI 层级原文：动词短语｜有权自主经营
        | AUX "有权" .aux => model newRight : NKind := .right => { explanation := "新版在法定范围内有自主经营的权利。" }
        | ADV "自主" .advmod =>
            model autonomous : ObjectId := ⟨"cn.constitution.art16.independentOperation"⟩ =>
                { explanation := "自主限定经营，权利不因此扩张到所有管理事项。" }
        | VERB "经营" =>
            model operation := operateAutonomously.oldOperation =>
              { explanation := "新版明确的是在法定范围内自主经营。" }
    | PUNCT "。"

  | S democraticManagement source 16 "2"
    -- AI 层级原文：句子｜国营企业依照法律规定，通过职工代表大会和其他形式，实行民主管理。
      ({ conclusion := "当版所指企业通过职工代表大会和其他形式依法实行民主管理。",
         scopeNote := "方式开放。这里只核某项方式是否适用，不由一项成立推得企业已全面履行职责。",
         value := match stateRunTerm, stateOwnedTerm with
           | some (kind, enterprise), none | none, some (kind, enterprise) =>
             managementAssessment kind enterprise
           | _, _ => none })
    | NOUN "国营企业" through .amended1988 use_term operateAutonomously.stateRunTerm
    | NOUN "国有企业" retained_from .amended1993 use_term operateAutonomously.stateOwnedTerm
    | VERB model managementAssessment :=
      -- AI 层级原文：动词短语｜依照法律规定，通过职工代表大会和其他形式，实行民主管理
        (fun kind enterprise =>
          (RetainedModelContext.conditions `law [`congress, `others, `democracy]).toOption.map fun plan =>
            (enterprise, democracy,
             (fun (facts : EvidenceTuple 2) => plan.evaluate (facts.1, facts.2.1, facts.2.2, facts.1)),
             Observation.assessQualification democracy (kind, enterprise) plan
               (fun dutyApplies legal modes =>
                 (Observation.read (statute, law) legal,
                  Observation.allClasses [democraticCharacter, workers, representation] modes congress,
                  Observation.allClasses [democraticCharacter, openForm] modes others, dutyApplies))))
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜依照法律规定
        | ADP "依照",
            { explanation := "所选方式须符合法律规定。", value := .term democraticManagement.law }
        | NOUN condition law  -- AI 层级原文：名词短语｜法律规定
          | NOUN "法律" =>
              model statute : ObjectId := ⟨"cn.constitution.art16.democraticManagementStatute"⟩ =>
                { explanation := "此法源约束实际管理方式。" }
          | NOUN "规定" =>
              model law : ObjectId := ⟨"cn.constitution.art16.democraticManagementLegalBasis"⟩ =>
                  { explanation := "具体方式合法所依据的规定，区别于实行民主管理的职责。" }
      | PUNCT "，"
      | ADP .adjunction  -- AI 层级原文：介词短语·修饰｜通过职工代表大会和其他形式
        , { description := "职工代表大会是明列方式；其他方式开放但仍须合法。" }
        | ADP "通过",
            { explanation := "实际方式必须具有民主管理性质。", value := .term democraticManagement.democraticCharacter }
        | NOUN .any  -- AI 层级原文：名词短语｜职工代表大会和其他形式
          | NOUN condition congress export_term workersCongressTerm  -- AI 层级原文：名词短语｜职工代表大会
            | NOUN "职工" =>
                model workers : ObjectId := ⟨"cn.constitution.art16.congressWorkers"⟩ =>
                  { explanation := "大会所代表的职工群体。" }
            | NOUN "代表" =>
                model representation : ObjectId := ⟨"cn.constitution.art16.congressRepresentation"⟩ =>
                  { explanation := "大会须具有职工代表关系，而非任意会议。" }
            | NOUN "大会" =>
                model congress : ObjectId := ⟨"cn.constitution.art16.workersCongress"⟩ =>
                    { explanation := "职工代表大会是明列方式，不是唯一方式。" }
          | CCONJ "和",
              { explanation := "保留两支各自证据，核某种方式时不要求两者同时采用。",
                value := .term democraticManagement.congress }
          | NOUN .conj condition others  -- AI 层级原文：名词短语｜其他形式
            | ADJ "其他" =>
                model openForm : ObjectId := ⟨"cn.constitution.art16.openManagementMethod"⟩ =>
                  { explanation := "方式开放，但具体其他方式仍须核证。" }
            | NOUN "形式" =>
                model others : ObjectId := ⟨"cn.constitution.art16.otherDemocraticManagementMethod"⟩ =>
                    { explanation := "是否存在并依法适用其他方式须取证，不列封闭清单。" }
      | PUNCT "，"
      | VERB "实行" =>
          model democracy := (CnLaw.Syntax.scopedRule NKind.duty) =>
              { explanation := "实行民主管理是一项职责，不以某次选择何种方式作为职责是否存在的前提。" }
      | NOUN export_term democraticManagementTerm  -- AI 层级原文：名词短语｜民主管理
        | ADJ "民主" =>
            model democraticCharacter : ObjectId := ⟨"cn.constitution.art16.democraticManagementCharacter"⟩ =>
              { explanation := "限定管理方式；不是企业权属。" }
        | NOUN "管理",
            { explanation := "区分职责本身与具体方式的合法适用；未知的其他方式不能视为被否定。",
              value := .term democraticManagement.democracy }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateEnterprise

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»

open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.LegalModel CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.StateEnterprise

private def sentences := article16.reviewProjection.get.sentences
#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
#guard (sentences.filter (·.source.provision.paragraph == "2")).length == 6
#guard operateAutonomously.stateRun != operateAutonomously.stateOwned

#guard (democraticManagement.modelAt .enacted1982).any (fun m => m.expected.1 == operateAutonomously.stateRun)
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.1 == operateAutonomously.stateOwned && m.expected.2.1.effect == .duty &&
  m.expected.2.1.activeStatus (.established, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .established) == .established &&
  m.expected.2.2.1 (.established, .negated, .undetermined) == .undetermined &&
  m.expected.2.2.1 (.negated, .established, .negated) == .negated)

private def autonomyObserved (edition : Edition) (scope : FactStatus)
    (category : ObjectId → ObjectId → FactStatus)
    (legal : ObjectId → ObjectId → ObjectId → FactStatus)
    (fulfills : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let some query := operateAutonomously.operatingRight.queryAt edition | none
  let facts : SourceConditionEvidence := ⟨fun source =>
    match source.role, source.content with
    | .nsubj, .nominal nominal =>
      match nominal.modifierAt? .amod with
      | some kind => category nominal.head kind.value
      | none => .undetermined
    | .advmod, .nominal nominal | .obl, .nominal nominal =>
      match nominal.modifierAt? .nmod with
      | some prescription =>
        match nominal.qualifications.filter (fun edge => edge.governed == prescription && edge.role == .nmod) with
        | [statute] => legal statute.modifier.value prescription.value nominal.head
        | _ => .undetermined
      | none => .undetermined
    | .obl, .predicate pred =>
      match pred.predicate, pred.qualifiedObject? with
      | some act, some target =>
        match target.modifierAt? .nmod with
        | some holder => fulfills act target.head holder.value
        | none => .undetermined
      | _, _ => .undetermined
    | _, _ => .undetermined⟩
  let (status,frame) ← (query.validatedNormativeFrame scope facts).toOption
  guard (frame.positions.map (·.modality.value) == [.right])
  return status

private def autonomy (e : Edition) (law leads plan : FactStatus) :=
  autonomyObserved e .established
    (fun kind id => if kind == operateAutonomously.runEnterprise &&
      id == (if e == .enacted1982 || e == .amended1988 then operateAutonomously.stateRun else operateAutonomously.stateOwned) then .established else .negated)
    (fun statute prescription id => if id == operateAutonomously.legalScope && statute == operateAutonomously.statute &&
      prescription == operateAutonomously.prescription then law else .negated)
    (fun id object who =>
      if id == operateAutonomously.follow && object == operateAutonomously.leadership &&
        who == operateAutonomously.leader then leads
      else if id == operateAutonomously.fulfill && object == operateAutonomously.plan &&
        who == operateAutonomously.planIssuer then plan else .negated)

-- The degree is a qualification of the actual completion predicate,
-- not a second independent proposition substituted for completion.
#guard [.enacted1982, .amended1988].all fun edition =>
  (operateAutonomously.operatingRight.queryAt edition).any fun query =>
    (query.tree.conditionSource? `fulfill).any (fun condition =>
      condition.role == .obl &&
      match condition.content with
      | .predicate frame =>
        frame.predicate == some operateAutonomously.fulfill &&
        frame.membersAt? .obj == some [operateAutonomously.plan] &&
        (frame.argumentAt? .advmod).any (fun argument =>
          argument.bindings.map (·.value) == [some operateAutonomously.completePlan])
      | _ => false) &&
    (query.tree.conditionSource? `completePlan).isNone
#guard [.amended1993,.amended1999,.amended2004,.amended2018].all fun edition =>
  (operateAutonomously.operatingRight.queryAt edition).any fun query =>
    (query.tree.conditionSource? `fulfill).isNone &&
    (query.tree.conditionSource? `completePlan).isNone

#guard autonomy .enacted1982 .established .established .negated == some .negated
#guard autonomy .amended1988 .established .undetermined .established == some .undetermined
#guard autonomy .amended1993 .established .undetermined .negated == some .established
#guard autonomy .amended2018 .undetermined .established .established == some .undetermined

#guard autonomy .amended1988 .established .negated .established == some .negated
#guard autonomy .amended1988 .established .established .undetermined == some .undetermined
#guard autonomy .amended1993 .established .negated .undetermined == some .established
#guard autonomy .amended2018 .undetermined .established .established == some .undetermined

private def management (e : Edition) (law congress other : FactStatus) :=
  (democraticManagement.modelAt e).map fun m =>
    m.expected.2.2.2 .established
      (fun kind id => if kind == democraticManagement.runEnterprise && id == m.expected.1 then .established else .negated)
      (fun statute id => if id == democraticManagement.law && statute == democraticManagement.statute
        then law else .negated)
      (fun id facet => if id == democraticManagement.congress &&
          [democraticManagement.workers, democraticManagement.representation, democraticManagement.democraticCharacter].contains facet
        then congress
        else if id == democraticManagement.others &&
          [democraticManagement.openForm, democraticManagement.democraticCharacter].contains facet then other else .negated)

#guard management .amended2018 .established .negated .established == some (.established, .established)
#guard management .amended2018 .undetermined .established .negated == some (.established, .undetermined)
#guard management .enacted1982 .established .established .negated == some (.established, .established)
#guard management .amended1993 .negated .established .established == some (.established, .negated)

#guard (operateAutonomously.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "国营企业"
#guard (operateAutonomously.termOccurrencesAt .amended1993).any fun e =>
  e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .amended2018).any fun e =>
  !e.declaresTerm && e.spelling == "国有企业"
#guard (democraticManagement.termOccurrencesAt .enacted1982).any fun e =>
  e.declaresTerm && e.spelling == "民主管理"

private def removeBound (slot : Lean.Name) (tree : ClauseTree ReviewTypeBinding) :
    ClauseTree ReviewTypeBinding :=
  tree.fold fun label children =>
    let result := match label with
      | .terminal category token =>
        if category.anchor.any (·.slot == slot) then
          .terminal { category with tokenLayout := .token, anchor := none } token
        else label
      | _ => label
    RoseTree.node result children

#guard [`follow, `fulfill, `oldRight].all fun slot =>
  ((operateAutonomously.retainedSyntax .enacted1982).join).any fun real =>
    let bad := removeBound slot real
    (real.components.map (·.text)) == (bad.components.map (·.text)) &&
    (operateAutonomously.retainedSource.evaluate .enacted1982 bad).isNone
#guard ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
  let bad := removeBound `others real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (democraticManagement.retainedSource.evaluate .amended2018 bad).isNone


#guard ((operateAutonomously.retainedSyntax .amended1993).join).any fun real =>
  let bad := removeBound `newRight real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1993 bad).isNone

#guard autonomyObserved .amended1988 .established (fun _ _ => .established) (fun _ _ _ => .established)
    (fun act target _ =>
      if act == operateAutonomously.follow && target == operateAutonomously.plan then .established
      else if act == operateAutonomously.fulfill && target == operateAutonomously.plan then .established
      else .negated) == some .negated
#guard (democraticManagement.modelAt .amended2018).any (fun m =>
  m.expected.2.2.2 .established (fun _ _ => .established) (fun _ _ => .established)
    (fun mode facet =>
      if mode == democraticManagement.congress then
        if facet == democraticManagement.representation then .undetermined else .established
      else .negated) == (.established, .undetermined))
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
  let bad := removeBound `plan real
  (real.components.map (·.text)) == (bad.components.map (·.text)) &&
  (operateAutonomously.retainedSource.evaluate .amended1988 bad).isNone

#guard sentences.all fun row => String.join (Tree.tokens row.tree) == row.source.quotation
#guard ((operateAutonomously.retainedSyntax .amended1988).join).any fun old =>
  (operateAutonomously.retainedSource.evaluate .amended1993 old).isNone
#guard ((democraticManagement.retainedSyntax .amended1993).join).any fun newer =>
  (democraticManagement.retainedSource.evaluate .amended1988 newer).isNone

-- 保持词序不变，错误地把法定范围从经营谓语中提到主语一层。
#guard ((operateAutonomously.retainedSyntax .amended2018).join).any fun tree => Id.run do
  let bad : ClauseTree ReviewTypeBinding := tree.fold fun root children =>
    match children with
    | [owner, RoseTree.node verb (scope :: rest), stop] =>
        if owner.value.cat.dependency == some .nsubj &&
            scope.value.cat.dependency == some .advmod &&
            (ClauseTree.components scope).map (·.text) == ["在", "法律", "规定", "的", "范围", "内"] then
          RoseTree.node root [owner, scope, RoseTree.node verb rest, stop]
        else RoseTree.node root children
    | _ => RoseTree.node root children
  return (tree.components.map (·.text)) == (ClauseTree.components bad).map (·.text) &&
    tree.conditionSignature != bad.conditionSignature &&
    (operateAutonomously.retainedSource.evaluate .amended2018 tree).isSome &&
    (operateAutonomously.retainedSource.evaluate .amended2018 bad).isNone

-- 以独立版次分界核对两款主体。旧版任一前提缺证不能按新版省去。
private def checkEnterprise (e : Edition) (early : Bool) : Bool := Id.run do
  let some second := democraticManagement.modelAt e | return false
  let owner := if early then operateAutonomously.stateRun else operateAutonomously.stateOwned
  let other := if early then operateAutonomously.stateOwned else operateAutonomously.stateRun
  let classify := fun (key value : ObjectId) =>
    if key == operateAutonomously.runEnterprise && value == other then FactStatus.established else .negated
  return second.expected.1 == owner && second.expected.2.1.effect == .duty &&
    autonomyObserved e .established classify (fun _ _ _ => .established)
      (fun _ _ _ => .established) == some .negated &&
    second.expected.2.2.2 .established classify (fun _ _ => .established)
      (fun _ _ => .established) == (.negated, .negated) &&
    autonomy e .established .undetermined .established == some (if early then .undetermined else .established) &&
    autonomy e .established .established .negated == some (if early then .negated else .established) &&
    autonomy e .negated .established .established == some .negated &&
    management e .established .negated .undetermined == some (.established, .undetermined) &&
    management e .established .established .undetermined == some (.established, .established) &&
    management e .negated .established .established == some (.established, .negated)

#guard [.enacted1982, .amended1988].all (fun e => checkEnterprise e true)
#guard [.amended1993, .amended1999, .amended2004, .amended2018].all (fun e => checkEnterprise e false)

#guard [`unity, `precondition, `oldManagement].all fun slot =>
  ((operateAutonomously.retainedSyntax .amended1988).join).any fun real =>
    (operateAutonomously.retainedSource.evaluate .amended1988 (removeBound slot real)).isNone
-- A different grouping on the same printed and anchored tree changes the
-- qualification only. A missing condition prevents issuing the model.
private def changedManagement (change : ClauseCategory LegalModel.ReviewTypeBinding →
    ClauseCategory LegalModel.ReviewTypeBinding) (tree : ClauseTree LegalModel.ReviewTypeBinding) :
    ClauseTree LegalModel.ReviewTypeBinding :=
  tree.fold fun label children =>
    match label with
    | .terminal c token => RoseTree.node (.terminal (change c) token) children
    | .phrase c kind => RoseTree.node (.phrase (change c) kind) children
    | .trace n c => RoseTree.node (.trace n (change c)) children
    | .bind n c => RoseTree.node (.bind n (change c)) children

#guard [Edition.enacted1982, .amended2018].all fun edition => Id.run do
  let some tree := (democraticManagement.retainedSyntax edition).join | return false
  let otherGrouping := changedManagement (fun c =>
    if c.conditionGrouping == some .any then { c with conditionGrouping := some .all } else c) tree
  let noBasis := changedManagement (fun c =>
    if c.conditionInput == some `law then { c with conditionInput := none } else c) tree
  let some original := democraticManagement.retainedSource.evaluate edition tree | return false
  let some altered := democraticManagement.retainedSource.evaluate edition otherGrouping | return false
  let assess := fun query => query .established (fun _ _ => .established) (fun _ _ => .established)
    (fun mode _ => FactStatus.ofBool (mode == democraticManagement.congress))
  return assess original.2.2.2 == (.established, .established) &&
    assess altered.2.2.2 == (.established, .negated) &&
    (democraticManagement.retainedSource.evaluate edition noBasis).isNone

#guard [`law, `democraticCharacter, `congress, `representation].all fun slot =>
  ((democraticManagement.retainedSyntax .amended2018).join).any fun real =>
    (democraticManagement.retainedSource.evaluate .amended2018 (removeBound slot real)).isNone
CNLAW-END-TESTS -/
