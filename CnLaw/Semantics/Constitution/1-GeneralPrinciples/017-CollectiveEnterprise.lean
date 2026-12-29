import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.EditionRegistry
/-!
# 宪法总纲：集体经济组织的自主与民主管理

1993 年删除接受国家计划指导的前提，保留遵守有关法律。
同年改写第二款主体及「依照法律规定」的位置；不把旧版明确的全体劳动者主体自动带入新版。
-/
namespace CnLaw.Semantics.Constitution.CollectiveEnterprise
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article17
  retained_from .enacted1982
  where
  | S economicAutonomy source 17 "1"
    -- AI 层级原文：句子｜集体经济组织在接受国家计划指导和遵守有关法律的前提下，有独立进行经济活动的自主权。
    | NOUN .nsubj condition collectiveCharacter export_term collectiveOrganizationTerm  -- AI 层级原文：名词短语｜集体经济组织
      | ADJ "集体" .amod =>
          model collectiveCharacter : ObjectId := ⟨"cn.constitution.art17.collectiveCharacter"⟩ =>
            { explanation := "限定组织的集体性质，不要求是第八条的农村组织。" }
      | NOUN "经济" .compound =>
          model domain := publicOwnershipFoundation.economicDomain =>
            { explanation := "限定组织所在的经济领域。" }
      | NOUN "组织" =>
          model organization : ObjectId := ⟨"cn.constitution.art17.collectiveEconomicOrganization"⟩ =>
            { explanation := "这里是一般组织类别，不限于第八条农村经济组织，也不由名称推定已归类。" }
    | ADP .adjunction .advmod
      | ADP "在", { explanation := "引出本句自主权的当版前提。" }
      | NOUN .obl
        | VERB .adjunction
          | VERB .all
            | VERB through .amended1988 condition planDirection
              | VERB "接受" =>
                  model planDirection : ObjectId := ⟨"cn.constitution.art17.planGuidance"⟩ =>
                    { explanation := "旧版额外要求接受国家计划指导，删除后不再是本句条件。" }
              | NOUN .obj
                | NOUN .nmod
                  | NOUN "国家" .nmod =>
                      model guidanceIssuer := stateNature.subject =>
                        { explanation := "国家为旧版计划指导所属主体。" }
                  | NOUN "计划" =>
                      model guidancePlan : ObjectId := ⟨"cn.constitution.art17.guidancePlan"⟩ =>
                        { explanation := "旧版的计划对象，不延续到 1993 年后的本款条件。" }
                | NOUN "指导" =>
                    model guidance : ObjectId := ⟨"cn.constitution.art17.nationalPlanGuidance"⟩ =>
                      { explanation := "接受的客体是计划指导，不是全面完成计划。" }
            | CCONJ "和" through .amended1988 => { explanation := "在当时版次连接两个共同成立的条件。" }
            | VERB .conj category VERB retained_from .amended1993 condition compatibleLaw
              | VERB "遵守" =>
                  model compatibleLaw : ObjectId := ⟨"cn.constitution.art17.complyRelevantLaw"⟩ =>
                    { explanation := "各版均要求遵守有关法律。" }
              | NOUN .obj
                | ADJ "有关" .amod =>
                    model relevance : ObjectId := ⟨"cn.constitution.art17.legalRelevance"⟩ =>
                      { explanation := "只要求遵守有关法律，不把不相干的法律当证据。" }
                | NOUN "法律" =>
                    model law : ObjectId := ⟨"cn.constitution.art17.relevantStatute"⟩ =>
                      { explanation := "与该经济活动有关的法律。" }
          | PART "的", { explanation := "前提所限定的是本款自主权，不是第二款的管理职责。" }
        | NOUN "前提" =>
            model precondition : ObjectId := ⟨"cn.constitution.art17.autonomyPrecondition"⟩ =>
              { explanation := "新旧版列明的前提不同，不能自动沿用已删条件。" }
      | ADP "下" .«case», { explanation := "回指在字引出的整组前提。" }
    | PUNCT "，"
    | VERB
      | VERB "有" =>
          model ascription : NormativeAscription := .ascribes =>
            { explanation := "符合当版前提时享有自主权。" }
      | NOUN .obj
        | VERB .adjunction .acl
          | VERB
            | ADV "独立" .advmod =>
                model independent : ObjectId := ⟨"cn.constitution.art17.independentConduct"⟩ =>
                  { explanation := "核所问是否属独立进行经济活动；不以已实际进行为享有权利的条件。" }
            | VERB "进行" =>
                model conduct : ObjectId := ⟨"cn.constitution.art17.conductActivity"⟩ =>
                  { explanation := "自主权指行为的独立进行，不另设给付。" }
            | NOUN .obj
              | NOUN "经济" .compound =>
                  model activityDomain := publicOwnershipFoundation.economicDomain =>
                    { explanation := "所进行的是经济活动。" }
              | NOUN "活动" =>
                  model activity : ObjectId := ⟨"cn.constitution.art17.economicActivity"⟩ =>
                    { explanation := "是权利指向的活动，不等同于企业身份。" }
          | PART "的", { explanation := "将自主权限于独立进行经济活动。" }
        | NOUN "自主权" =>
            model autonomyModality : NKind := .right =>
              { explanation := "组织有独立进行经济活动的自主权，适用条件取各版原文。" }
    | PUNCT "。"

  | S democraticGovernance source 17 "2"
    -- AI 层级原文：句子｜集体经济组织依照法律规定实行民主管理，由它的全体劳动者选举和罢免管理人员，决定经营管理的重大问题。
      ({ conclusion := "集体经济组织实行民主管理；选举罢免和重大决策按实际版次核对。", scopeNote := "旧版明确全体劳动者。新版主体不据本句自动认定；法律依据按实际附着读法。" })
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
            , { adjunctDistribution := .distributive }
            | ADP "依照" => model oldBasisMarker : NormativeBasis := .sourceRequired =>
                { explanation := "旧版直接限定实行民主管理。" }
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
          , { description := "实行民主管理的职责按其实际法源范围。" }
      | PUNCT "，"
      | S .conj
        | VERB
          | ADP .adjunction .obl through .amended1988  -- AI 层级原文：介词短语·修饰｜由它的全体劳动者
            , { adjunctDistribution := .distributive }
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
                adjunctDistribution := .distributive
                syntaxCandidates := [{
                  key := some `personnelOnly
                  fromTargets := [`collectiveOperations]
                  target := `personnelOperations
                  reason := "近接「选举和罢免」允许较窄读法；默认把两个并列谓语都放入同一修饰范围。" }] }
            | ADP "依照" => model decisionBasisMarker : NormativeBasis := .sourceRequired =>
                { explanation := "新版限定后续人事行为，是否及于重大问题按句法读法选择。" }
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
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«017-CollectiveEnterprise»
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«006-EconomicSystem»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«007-StateOwnershipEconomy»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«016-StateEnterprise»
import CnLaw.Kernel.Syntax.Tree.Qualification
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.GeneralPrinciple CnLaw.Semantics.Constitution.EthnicRelations
open CnLaw.Semantics.Constitution.EconomicSystem CnLaw.Semantics.Constitution.StateOwnershipEconomy

open CnLaw.Semantics.Constitution.CollectiveEnterprise CnLaw.Semantics.Constitution.StateEnterprise
private def inputs := [article1,article4,article6,article16,article17]
private def newer (e : Edition) := ![Edition.enacted1982,.amended1988].contains e
private def source17 := (HistoricalCorpus.checkedSites inputs article17).getD []
#guard source17.length == 12
#guard (source17.map (·.source.provision.edition)).eraseDups.length == 6
#guard (source17.filter (·.source.provision.paragraph == "2")).length == 6
#guard (HistoricalCorpus.checkedSites inputs article17).isSome
private def actual17 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `democraticGovernance) e).toOption
  let verbs ← [`democraticGovernance.manage, `democraticGovernance.elect,
    `democraticGovernance.remove, `democraticGovernance.decisionAction].mapM fun name =>
      return (← (query s name).toOption).cursor
  let [manage,elect,remove,decision] := verbs | none
  let defa ← verbs.mapM fun v => (v.predicateContentFor none).toOption
  let [m,el,re,de] := defa | none
  let declaration := (← (query s `democraticGovernance.democracy).toOption).cursor
  guard (m.subject.isSome && m.modal.any (fun modal => modal.modality == some .duty && modal.id == declaration.id &&
      modal.node.start ≤ manage.id && manage.id ≤ modal.id) &&
    [el,re,de].all (fun p => p.subject.isNone && p.modal.isNone) &&
    el.object.map (·.id) == re.object.map (·.id) &&
    de.object.map (·.id) != el.object.map (·.id))
  guard ((elect.predicationFor none).toOption.isNone &&
    (manage.predicationFor (some `unknown)).toOption.isNone &&
    (elect.predicateContentFor none).toOption.any (fun p => !p.distributed.isEmpty) &&
    (elect.predicateContentFor (some `unknown)).toOption.isNone)
  if newer e then
    let [choice] ← s.attachments.toOption | none
    guard (choice.key == `personnelOnly)
    let alt ← verbs.mapM fun v => (v.predicateContentFor (some `personnelOnly)).toOption
    let [am,ae,ar,ad] := alt | none
    let hasScope := fun (p : PredicateContent s) => p.distributed.any (·.id == choice.host.id)
    let hasOblique := fun (p : PredicateContent s) => p.obliques.any (·.id == choice.host.id)
    guard (![m,am].any hasScope && [el,re,de,ae,ar].all hasScope && !hasScope ad &&
      [el,re,de,ae,ar].all hasOblique && !hasOblique ad && ![m,am].any hasOblique &&
      (am.subject.map (·.id)) == m.subject.map (·.id) &&
      alt.map (fun p => p.object.map (·.id)) == defa.map (fun p => p.object.map (·.id)) &&
      choice.host.spelling == "依照法律规定")
    -- Same-text substitution cannot be accepted as evidence of this selection.
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == choice.host.id then {row with grammar.dependency := some .obj} else row
    let damaged ← certify rows
    guard (damaged.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    -- The decision phrase is another genuine verb-group member. Giving it
    -- the original target name does not authenticate it as the source's
    -- declared target. Compare against the *original* selected record.
    let some decisionPhrase := decision.parent? | none
    let redirectedRows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == choice.target.id then {row with grammar.details.syntaxRef := none}
      else if i == decisionPhrase.id then {row with grammar.details.syntaxRef := some `personnelOperations}
      else row
    let redirected ← certify redirectedRows
    guard (redirected.index.text == s.record.tree.index.text &&
      !validate s s.record.site redirectedRows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == article17.key `democraticGovernance && edition == e then .ok ⟨s.record.site,damaged⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let chosen ← (modified.atEdition (article17.key `democraticGovernance) e).toOption
    let verb := (← (query chosen `democraticGovernance.elect).toOption).cursor
    guard ((verb.predicateContentFor (some `personnelOnly)).toOption.isNone)
  else
    guard ((elect.predicateContentFor (some `personnelOnly)).toOption.isNone &&
      (decision.predicateContentFor (some `personnelOnly)).toOption.isNone)
    for frame in [el,re,de] do
      let [target] ← frame.targets.toOption | none
      let (_,contexts) ← (target.observationDemands (0 : Nat)).toOption
      let [(_,key)] := contexts | none
      let .adjunctObservation _ scope := key.role | none
      let [(_,quantifier)] := scope.quantifiers | none
      guard (scope.meaning == .participantRole .agent && quantifier == .universal &&
        scope.nominal.identity == ⟨"cn.constitution.art17.allWorkersOfOrganization"⟩)
  return true).getD false
#guard History.supportedEditions.all actual17


private def crossEdition17 (owner : Lean.Name) (a b : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let current ← (db.atEdition (article17.key owner) a).toOption
  let prior ← (db.atEdition (article17.key owner) b).toOption
  return !validate current prior.record.site prior.record.tree.rows).getD false
#guard crossEdition17 `economicAutonomy .amended1993 .enacted1982
#guard crossEdition17 `democraticGovernance .amended1988 .amended1993
private def damaged17 (owner field : Lean.Name) (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key owner) e).toOption
  let h ← (query s field).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) => if i == h.id then
    {r with value := none, names := [], grammar.references := []} else r
  let t ← certify rows
  return t.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false
#guard damaged17 `democraticGovernance `democraticGovernance.newLaw .amended2018
#guard damaged17 `economicAutonomy `economicAutonomy.guidance .enacted1982

private def id17 (s : String) : ObjectId := ⟨"cn.constitution.art17." ++ s⟩
private def economy17 : ObjectId := ⟨"cn.constitution.art6.economicDomain"⟩
private def states17 : List FactStatus := [.established,.negated,.undetermined]
private def scope17With (e : Edition) (scope : FactStatus)
    (identity : ObjectId → FactStatus) (legal : ObjectId → ObjectId → ObjectId → FactStatus)
    (planned : ObjectId → ObjectId → ObjectId → ObjectId → FactStatus)
    (requested : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `economicAutonomy) e).toOption
  let root ← (query s `economicAutonomy).toOption
  let verb := (← (query s `economicAutonomy.conduct).toOption).cursor
  let a ← (root.cursor.ascribedAction verb).toOption
  guard (a.position.kind == .right && a.subject.isNone)
  let person := (⟨"case.collective.organization"⟩ : ObjectId)
  let d ← (a.eligibilityDemands root (0 : Nat) person).toOption
  let request ← (a.conductDemand (0 : Nat) person).toOption
  let .qualifiedCondition who action target facets := request.role | none
  let [domain,manner] := facets | none
  let act ← action.identity
  guard (who == person && act == id17 "conductActivity" && target.identity == id17 "economicActivity" &&
    domain.member.identity == economy17 && domain.governor == target.occurrence && domain.relation == .compound &&
    manner.member.identity == id17 "independentConduct" && manner.governor == action.occurrence && manner.relation == .advmod)
  let mut observations : Observations Nat := []
  for (_,key) in d.demands do
    let status ← match key.role with
      | .qualifiedMembership actor category edges => do
        guard (actor == person && category.identity == id17 "collectiveEconomicOrganization" &&
          edges.map (·.member.identity) == [id17 "collectiveCharacter",economy17] &&
          edges.all (·.governor == category.occurrence))
        pure (identity category.identity)
      | .qualifiedCondition actor op target edges => do
        let operation ← op.identity
        if operation == id17 "complyRelevantLaw" then
          let [qualifier] := edges | none
          guard (actor == person && qualifier.member.identity == id17 "legalRelevance" &&
            qualifier.governor == target.occurrence && qualifier.relation == .amod && target.identity == id17 "relevantStatute")
          pure (legal operation target.identity qualifier.member.identity)
        else
          let [plan,issuer] := edges | none
          guard (actor == person && operation == id17 "planGuidance" && target.identity == id17 "nationalPlanGuidance" &&
            plan.member.identity == id17 "guidancePlan" && plan.governor == target.occurrence &&
            issuer.member.identity == ⟨"cn-prc"⟩ && issuer.governor == plan.member.occurrence)
          pure (planned operation target.identity plan.member.identity issuer.member.identity)
      | _ => none
    observations := observations ++ [(key,status)]
  guard (d.demands.length == if newer e then 2 else 3)
  let facts := observations ++ [(request,requested act target.identity domain.member.identity)]
  return (d.evaluate scope facts).and (request.read facts)
private def scope17 (e : Edition) (member law plan requested : FactStatus) :=
  scope17With e .established (fun _ => member) (fun _ _ _ => law) (fun _ _ _ _ => plan)
    (fun _ _ _ => requested)
#guard scope17 .enacted1982 .established .established .negated .established == some .negated
#guard scope17 .amended1993 .established .established .negated .established == some .established
#guard scope17 .amended2018 .established .undetermined .established .established == some .undetermined
#guard scope17 .enacted1982 .established .established .undetermined .established == some .undetermined
#guard scope17 .amended1993 .established .established .undetermined .established == some .established
#guard scope17 .amended2018 .established .undetermined .established .established == some .undetermined
#guard History.supportedEditions.all fun e => states17.all fun member => states17.all fun law =>
  states17.all fun plan => states17.all fun requested =>
    scope17 e member law plan requested == some ((member.and (law.and (if newer e then .established else plan))).and requested)
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `economicAutonomy) .enacted1982).toOption
  let t ← (s.term `economicAutonomy.collectiveOrganizationTerm).toOption
  return t.spelling == "集体经济组织").getD false
#guard (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `democraticGovernance) .amended2018).toOption
  let h := (← (query s `democraticGovernance.management).toOption).cursor
  let parent ← h.parent?
  let [name] := parent.node.row.grammar.references.filterMap (fun link => match link with | .exported name => some name | _ => none) | none
  let citation ← (parent.resolve name).toOption
  return parent.spelling == "民主管理" && citation.origin.spelling == "民主管理" &&
    citation.targetKey == article16.key `democraticManagement).getD false

private def governance17With (e : Edition) (choice : Option Lean.Name) (scope : FactStatus)
    (identity : ObjectId → FactStatus) (body : ObjectId → ObjectId → ScopeQuantifier → FactStatus)
    (legal : ObjectId → ObjectId → FactStatus) (conduct : ObjectId → ObjectId → List ObjectId → FactStatus) :
    Option (FactStatus × FactStatus × FactStatus × FactStatus) := do
  let db ← (History.registryFor inputs).toOption
  let s ← (db.atEdition (article17.key `democraticGovernance) e).toOption
  let org ← (← (query s `democraticGovernance.organization).toOption).cursor.identity
  guard (org == id17 "collectiveEconomicOrganization")
  let mut results := []
  for name in [`democraticGovernance.manage,`democraticGovernance.elect,`democraticGovernance.remove,`democraticGovernance.decisionAction] do
    let verb := (← (query s name).toOption).cursor
    let frame ← (verb.predicateContentFor choice).toOption
    let [target] ← frame.targets.toOption | none
    let (observe,contexts) ← (target.observationDemands (0 : Nat)).toOption
    let .predicateObservation evidence := observe.role | none
    let action ← evidence.predicate.identity
    let management := name == `democraticGovernance.manage
    guard (if management then evidence.subject.any (·.identity == org) && frame.modal.any (·.modality == some .duty)
      else evidence.subject.isNone && frame.modal.isNone)
    let status := if management then .established else conduct action evidence.target.identity (evidence.qualifications.map (·.member.identity))
    let mut facts : Observations Nat := [(observe,status)]
    for (_,key) in contexts do
      let .adjunctObservation governed adjunct := key.role | none
      guard (governed == evidence)
      let observed ← match adjunct.meaning with
        | .participantRole .agent => do
          let [owner] := adjunct.qualifications | none
          let [(_,quantifier)] := adjunct.quantifiers | none
          guard (owner.governor == adjunct.nominal.occurrence && owner.relation == .nmod)
          pure (body owner.member.identity adjunct.nominal.identity quantifier)
        | .legalBasis .sourceRequired => do
          let [statute] := adjunct.qualifications | none
          guard (adjunct.quantifiers.isEmpty && statute.governor == adjunct.nominal.occurrence && statute.relation == .nmod)
          pure (legal statute.member.identity adjunct.nominal.identity)
        | _ => none
      facts := facts ++ [(key,observed)]
    let result ← (target.observationStatus (0 : Nat) (scope.and (identity org)) facts).toOption
    results := results ++ [result]
  let [m,e,r,d] := results | none
  return (m,e,r,d)
private def governance17 (e : Edition) (which : Option Lean.Name) (basis workers : FactStatus) :=
  governance17With e which .established (fun id => .ofBool (id == id17 "collectiveEconomicOrganization"))
    (fun owner who quantifier => if owner == id17 "collectiveEconomicOrganization" && who == id17 "allWorkersOfOrganization" && quantifier == .universal then workers else .negated)
    (fun statute law => if (law == id17 "managementLegalBasis" && statute == id17 "managementStatute") ||
      (law == id17 "decisionLegalBasis" && statute == id17 "decisionStatute") then basis else .negated)
    (fun act obj fields => if obj == id17 "managingPersonnel" && fields == [id17 "managingPersonnelRole"] &&
      [id17 "elect",id17 "remove"].contains act then .established
      else if act == id17 "decide" && obj == id17 "majorQuestion" && fields.length == 3 &&
        [id17 "majorCharacter",id17 "businessOperations",id17 "businessAdministration"].all fields.contains then .established else .negated)
#guard governance17 .enacted1982 none .negated .established == some (.negated,.established,.established,.established)
#guard governance17 .amended1993 none .undetermined .negated == some (.established,.undetermined,.undetermined,.undetermined)
#guard governance17 .amended1993 (some `personnelOnly) .undetermined .negated == some (.established,.undetermined,.undetermined,.established)
#guard (governance17 .enacted1982 (some `personnelOnly) .established .established).isNone
#guard (governance17 .amended2018 (some `unknown) .established .established).isNone
#guard governance17With .amended2018 none .established (fun id => .ofBool (id == id17 "collectiveEconomicOrganization"))
  (fun _ _ _ => .negated) (fun _ _ => .established)
  (fun act target fields => if act == id17 "elect" && target == id17 "majorQuestion" then .established
    else if act == id17 "remove" && target == id17 "managingPersonnel" && fields == [id17 "managingPersonnelRole"] then .undetermined else .negated)
  == some (.established,.negated,.undetermined,.negated)
#guard [.enacted1982,.amended1988].all fun e => governance17 e none .established .undetermined == some (.established,.undetermined,.undetermined,.undetermined) &&
  scope17 e .established .established .negated .established == some .negated &&
  governance17 e none .established .negated == some (.established,.negated,.negated,.negated)
#guard [.amended1993,.amended1999,.amended2004,.amended2018].all fun e =>
  governance17 e none .established .negated == some (.established,.established,.established,.established) &&
  scope17 e .established .established .negated .established == some .established &&
  governance17 e (some `personnelOnly) .negated .negated == some (.established,.negated,.negated,.established)
#guard
  let yes := fun (_ : ObjectId) => FactStatus.established
  let evidence := fun (_ _ _ : ObjectId) => FactStatus.established
  let plan := fun (_ _ _ _ : ObjectId) => FactStatus.established
  let run := scope17With .enacted1982 .established
  run (fun id => .ofBool (id == ⟨"cn.constitution.art16.stateRunEnterprise"⟩)) evidence plan evidence == some .negated &&
  run yes evidence (fun act _ _ _ => .ofBool (act == ⟨"cn.constitution.art16.fulfillStatePlanCompletely"⟩)) evidence == some .negated &&
  run yes evidence plan (fun _ _ _ => .undetermined) == some .undetermined &&
  run yes evidence plan (fun _ obj _ => .ofBool (obj == ⟨"cn.constitution.art16.enterpriseManagement"⟩)) == some .negated
#guard governance17With .amended2018 none .established (fun _ => .established) (fun _ _ _ => .negated)
  (fun statute _ => .ofBool (statute == id17 "decisionStatute"))
  (fun act _ _ => if act == id17 "elect" then .established else if act == id17 "remove" then .undetermined
    else if act == id17 "majorQuestion" then .established else .negated) == some (.established,.established,.undetermined,.negated)
#guard states17.all fun election => states17.all fun removal => states17.all fun decision =>
  governance17With .amended1988 none .established (fun _ => .established) (fun _ _ _ => .established)
    (fun _ _ => .established) (fun action _ _ => if action == id17 "elect" then election else if action == id17 "remove" then removal else decision)
    == some (.established,election,removal,decision)

-- The surviving legal prerequisite is one node with a dated dependency.
-- Removing the old conjunct mark keeps the words but must reject its
-- original source and cannot treat the second premise as a free argument.
private def premiseRole17 (e : Edition) : Bool := (show Option Bool from do
  let db ← (History.registryFor inputs).toOption
  let key := article17.key `economicAutonomy
  let s ← (db.atEdition key e).toOption
  let root ← (query s `economicAutonomy).toOption
  let word := (← (query s `economicAutonomy.compatibleLaw).toOption).cursor
  let branch ← word.parent?
  let predicate := (← (query s `economicAutonomy.conduct).toOption).cursor
  let a ← (root.cursor.ascribedAction predicate).toOption
  guard (branch.node.row.grammar.dependency == (if newer e then none else some .conj) &&
    (a.eligibilityDemands root (0 : Nat) ⟨"case.collective.organization"⟩).toOption.isSome)
  if !newer e then
    let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
      if i == branch.id then {r with grammar.dependency := none} else r
    let changed ← certify rows
    guard (changed.index.text == s.record.tree.index.text && !validate s s.record.site rows)
    let alternate (id : ProvisionId) (edition : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && edition == e then .ok ⟨s.record.site,changed⟩ else db.record id edition
    let modified : Registry Edition := {db with record := alternate}
    let choice ← (modified.atEdition key e).toOption
    let hit ← (query choice `economicAutonomy).toOption
    let verb := (← (query choice `economicAutonomy.conduct).toOption).cursor
    let action ← (hit.cursor.ascribedAction verb).toOption
    guard ((action.eligibilityDemands hit (0 : Nat) ⟨"case.collective.organization"⟩).toOption.isNone)
  return true).getD false
#guard History.supportedEditions.all premiseRole17
CNLAW-END-TESTS -/
