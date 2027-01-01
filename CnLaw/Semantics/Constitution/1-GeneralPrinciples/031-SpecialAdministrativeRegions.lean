import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法总纲：特别行政区的设立和制度

设立的必要性与区内制度依具体情况由全国人大以法律规定，是两个不同的问题。
本条不将普通地方区划规则直接套用至特别行政区，也不推定个案中的设立事实或制度内容。
-/
namespace CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article31
  retained_from .enacted1982
  where
  | S establishSpecialRegion source 31 "1"
    | NOUN "国家" .nsubj => use_term protectionAndRelations.stateActorTerm as state =>
        { explanation := "设立主体的国家层面表述；本句不直接指明具体作出设立决定的机关。" }
    | VERB as establishmentFrame
      | ADP .adjunction .advmod condition requirement
        | ADP "在", { explanation := "引入设立的必要性条件。", value := .term establishSpecialRegion.requirement }
        | NOUN .obl
          | ADJ "必要" =>
              model requirement : ObjectId := ⟨"cn.constitution.art31.necessityToEstablish"⟩ =>
                { explanation := "是否必要须就拟设立事项提供证据。" }
          | PART "时" .mark, { explanation := "必要性须就具体设立事项核实，法条规定条件不等于该条件已满足。" }
      | AUX "得" .aux => model power : NKind := .power => { explanation := "设立权力以必要为条件，不是必须设立或已经设立。" }
      | VERB "设立" =>
          model establish : ObjectId := ⟨"cn.constitution.art31.establishRegion"⟩ =>
            { explanation := "设立不同于规定区内制度。" }
      | NOUN .obj export_term specialRegionTerm
        | ADJ "特别" .amod =>
            model specialCategory : ObjectId := ⟨"cn.constitution.art31.specialCharacter"⟩ =>
              { explanation := "特区的类别性质，不适用一般行政分类的当然推定。" }
        | NOUN "行政区" =>
            model region : ObjectRef := (.category divisionOutline.system ⟨"cn.category.administrative-division.special-administrative-region"⟩) =>
              { explanation := "特别行政区类别，不是某个具体地区的设立决定。" }
    | PUNCT "。"

  | S prescribeSpecialRegionSystem source 31 "1"
    | NOUN
      | VERB .adjunction
        | ADP .adjunction
          | ADP "在", { explanation := "引出实行制度的地域。", value := .term prescribeSpecialRegionSystem.region }
          | NOUN use_term establishSpecialRegion.specialRegionTerm
            | ADJ "特别" =>
                model specialCategory := establishSpecialRegion.specialCategory =>
                  { explanation := "沿用首句的特区类别性质，不确认制度已经实施。" }
            | NOUN "行政区" =>
                model region := establishSpecialRegion.region =>
                  { explanation := "复用首句类别；这里限定区内实行的制度。" }
          | ADP "内", { explanation := "范围限于该特别行政区内。", value := .term prescribeSpecialRegionSystem.region }
        | VERB "实行" =>
            model implementedRegime : ObjectId := ⟨"cn.constitution.art31.regionImplementation"⟩ =>
              { explanation := "制度在本区实行是客体限定，不表示立法已经完成。" }
        | PART "的",
          { explanation := "区内实行限定制度。", value := .term prescribeSpecialRegionSystem.implementedRegime }
      | NOUN "制度" =>
          model regime : ObjectId := ⟨"cn.constitution.art31.regionRegime"⟩ =>
            { explanation := "在特别行政区内实行的制度；本句不指定具体制度。" }
    | VERB
      | ADP .adjunction condition circumstances
        | ADP "按照",
            { explanation := "查询拟定该区制度的具体情况，不把设立必要性当作此项证据。", value := .term prescribeSpecialRegionSystem.circumstances }
        | NOUN
          | ADJ "具体" =>
              model particular : ObjectId := ⟨"cn.constitution.art31.particularCircumstances"⟩ =>
                { explanation := "针对该特区及其制度方案的具体情况。" }
          | NOUN "情况" =>
              model circumstances : ObjectId := ⟨"cn.constitution.art31.specificCircumstances"⟩ =>
                { explanation := "只限定后句规定区内制度，不与前句必要性混同。" }
      | ADP .adjunction condition legislator
        | ADP "由" ,
              { explanation := "对照原文明定的全国人大，而不是一切国家机关。" }
        | PROPN "全国人民代表大会" => use_term powerOrgans.npcTerm =>
            model legislator := powerOrgans.npc =>
            { explanation := "全国人大是此句明文指定的立法主体；不扩为其他机关。" }
      | ADP .adjunction condition law
        | ADP "以" ,
              { explanation := "分别核对立法形式，不以立法机关正确替代法律形式。" }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as law =>
              { explanation := "形式限于法律，不能以某机关的其他文件替代。" }
      | VERB "规定" =>
          model prescribe : ObjectId := ⟨"cn.constitution.art31.prescribeRegime"⟩ =>
            { explanation := "本句规定立法途径，既不设立具体特区，也不直接决定已制定的制度。" }
      , { description := "具体情况、立法主体及法律形式分别核证；不由本条直接确定某特别行政区应实行的具体制度。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.GeneralPrinciple

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Semantics.ScopeEvidence
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.GeneralPrinciples.AdministrativeDivisions
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.StateInstitutions.InstitutionalPowers
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»

open CnLaw.Semantics.Constitution.Tests.Sources
namespace SelectedScope31
open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Semantics.Constitution
open GeneralPrinciple

private def check31 (epoch : Edition) : Option Bool := do
  let db ← (HistoricalCorpus.registryFor [article30,article31]).toOption
  let s ← (db.atEdition (article31.key `establishSpecialRegion) epoch).toOption
  let region ← (query s `establishSpecialRegion.establishmentFrame).toOption
  let endpoint ← (query s `establishSpecialRegion.power).toOption
  guard (endpoint.cursor.modality == some .power)
  let plan ← (interpretFormula region).toOption
  guard (plan.2 == [`establishSpecialRegion.requirement] &&
    decide (plan.1 = (.atom `establishSpecialRegion.requirement)))

  let subject ← (query s `establishSpecialRegion.state).toOption
  let act ← (query s `establishSpecialRegion.establish).toOption
  let category ← (query s `establishSpecialRegion.region).toOption
  let specialModifier ← (query s `establishSpecialRegion.specialCategory).toOption
  let target ← region.cursor.role .obj
  guard (subject.id < region.node.start && region.node.start ≤ act.id && act.id < region.id)
  guard (target.node.start ≤ specialModifier.id && specialModifier.id < category.id && category.id < target.id)
  guard (category.cursor.identity == some ⟨"cn.category.administrative-division.special-administrative-region"⟩ &&
    category.cursor.objectReference.toOption == some (.category ⟨"cn.classification.administrative-division"⟩
      ⟨"cn.category.administrative-division.special-administrative-region"⟩) && category.cursor.objectId.toOption.isNone)
  guard (plan.1.evaluate (fun key => if key == `prescribeSpecialRegionSystem.circumstances
    then .established else .undetermined) == .undetermined)
  let s ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) epoch).toOption
  let region ← (query s `prescribeSpecialRegionSystem).toOption
  let endpoint ← (query s `prescribeSpecialRegionSystem.prescribe).toOption
  guard endpoint.cursor.identity.isSome
  let plan ← (interpretFormula region).toOption
  guard (plan.2 == [`prescribeSpecialRegionSystem.circumstances, `prescribeSpecialRegionSystem.legislator, `prescribeSpecialRegionSystem.law] &&
    decide (plan.1 = (.conjunction (.conjunction (.atom `prescribeSpecialRegionSystem.circumstances) (.atom `prescribeSpecialRegionSystem.legislator)) (.atom `prescribeSpecialRegionSystem.law))))

  guard (plan.1.evaluate (fun key => if key == `establishSpecialRegion.requirement
    then .established else .undetermined) == .undetermined)
  guard (!plan.2.contains `prescribeSpecialRegionSystem.prescribe)
  let first ← (db.atEdition (article31.key `establishSpecialRegion) epoch).toOption
  let term ← (first.term `establishSpecialRegion.specialRegionTerm).toOption
  guard (term.spelling == "特别行政区" && first.record.site != s.record.site)
  return true
#guard HistoricalCorpus.supportedEditions.all fun e => check31 e == some true
end SelectedScope31

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests.Sources
open CnLaw.Semantics.Constitution.GeneralPrinciple
open CnLaw.Semantics.Constitution.EthnicRelations CnLaw.Semantics.Constitution.RuleOfLaw
open CnLaw.Semantics.Constitution.LocalOrgans CnLaw.Semantics.Constitution.Tests
open CnLaw.Semantics.OrganizationAuthority (npcOrgId)
private def inputsWithoutFirstSource := [article1,article2,article4,article5,article30,article31]
private def articles31 : List (Article Edition Label Bindings) := registered_articles%
private def registry31 := (HistoricalCorpus.registryFor articles31).toOption

-- The actual country's first source is needed in addition to the Art4
-- relay. A selected power's actor cannot be supplied by an omitted owner.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let present ← registry31
  let absent ← (HistoricalCorpus.registryFor inputsWithoutFirstSource).toOption
  let source ← (present.atEdition (article31.key `establishSpecialRegion) e).toOption
  let missing ← (absent.atEdition (article31.key `establishSpecialRegion) e).toOption
  let actual ← (query source `establishSpecialRegion.state).toOption
  let unavailable ← (query missing `establishSpecialRegion.state).toOption
  return actual.cursor.objectId.toOption == some ⟨"cn-prc"⟩ &&
    unavailable.cursor.objectId.toOption.isNone &&
    source.record.site == missing.record.site).getD false
private def classification31 (db : Registry Edition) (e : Edition) : Option ObjectId := do
  let selected ← (db.atEdition (article30.key `divisionOutline) e).toOption
  let system ← (query selected `divisionOutline.system).toOption
  let id ← system.cursor.objectId.toOption
  guard (id.key == "cn.classification.administrative-division")
  return id
private def sites31 := (HistoricalCorpus.checkedSites articles31 article31).getD []
#guard sites31.length == 12
#guard (sites31.map (·.source.provision.edition)).eraseDups.length == 6
#guard sites31.all (·.source.provision.paragraph == "1")
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article31] article31 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    if site.source.quotation.startsWith "国家" then
      groups.contains ["在必要时", "得", "设立", "特别行政区"]
    else
      groups.contains ["在特别行政区内", "实行", "的"] &&
      groups.contains ["在特别行政区内实行的", "制度"] &&
      groups.contains ["按照具体情况", "由全国人民代表大会", "以法律", "规定"]
)).isSome

private def field31 (e : Edition) (owner name : Lean.Name) : Option ObjectId := do
  let db ← registry31
  let s ← (db.atEdition (article31.key owner) e).toOption
  let q ← (query s name).toOption
  let ref ← q.cursor.objectReference.toOption
  match ref with
  | .object id => some id
  | .category .. => ref.categoryKeyFor? (← classification31 db e)
  | .unidentified => none
private def present31 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← registry31
  let s ← (db.atEdition (article31.key owner) e).toOption
  return (query s name).toOption.isSome).getD false
private def term31 (e : Edition) (owner name : Lean.Name) : Option (String × String) := do
  let db ← registry31
  let s ← (db.atEdition (article31.key owner) e).toOption
  let term ← (s.term name).toOption
  return (term.spelling,s.record.site.source.provision.edition)
private def damaged31 (e : Edition) (owner name : Lean.Name) : Bool := (show Option Bool from do
  let db ← registry31
  let s ← (db.atEdition (article31.key owner) e).toOption
  let q ← (query s name).toOption
  let rows := s.record.tree.rows.zipIdx.map fun (r,i) =>
    if i == q.id then {r with value := none, names := [], grammar.references := []} else r
  let tree ← certify rows
  return tree.index.text == s.record.tree.index.text && !validate s s.record.site rows).getD false

#guard field31 .amended2018 `establishSpecialRegion `establishSpecialRegion.region == some ⟨"cn.category.administrative-division.special-administrative-region"⟩
#guard field31 .amended2018 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem.region ==
  field31 .amended2018 `establishSpecialRegion `establishSpecialRegion.region
#guard term31 .enacted1982 `establishSpecialRegion `establishSpecialRegion.specialRegionTerm == some ("特别行政区","1982-12-04")
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry31
  let s ← (db.atEdition (article31.key `establishSpecialRegion) e).toOption
  let root ← (query s `establishSpecialRegion.establishmentFrame).toOption
  let verb := (← (query s `establishSpecialRegion.establish).toOption).cursor
  let frame ← verb.predication.toOption
  let plan ← (root.cursor.predicationAssessment verb).toOption
  let [member] ← frame.targets.toOption | none
  return frame.modality == some .power && plan.inputs == [`establishSpecialRegion.requirement] &&
    member.head.identity == field31 e `establishSpecialRegion `establishSpecialRegion.region &&
    (member.head.categoryKeyFor (← classification31 db e)).toOption == field31 e `establishSpecialRegion `establishSpecialRegion.region &&
    member.nominalAttachments.any (fun c => c.identity == field31 e `establishSpecialRegion `establishSpecialRegion.specialCategory)).getD false

private def id31 (s : String) : ObjectId := ⟨"cn.constitution.art31." ++ s⟩
private def category31 : ObjectId := ⟨"cn.category.administrative-division.special-administrative-region"⟩
private def state31 : ObjectId := ⟨"cn-prc"⟩
private def statuses31 : List FactStatus := [.established,.negated,.undetermined]
#guard field31 .amended2018 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem.legislator == some npcOrgId
#guard specialRegionEstablishment .undetermined == .undetermined
#guard specialRegionEstablishment .negated == .negated
#guard specialRegionSystem npcOrgId .law .established == .established
#guard specialRegionSystem npcOrgId .law .undetermined == .undetermined
#guard specialRegionSystem ⟨"not-npc"⟩ .law .established == .negated
#guard directSubdivision .specialAdministrativeRegion .county .established == .undetermined
private def related31 (sources : List LawSource.SourceText) :=
  (sources.filter (fun s => s.provision.article == .ordinary 31)).map (fun s => (s.provision.registeredKey?,s.quotation))
#guard related31 constitutionalLevelBinding.supporting == related31 [specialRegion.reading.source]
#guard related31 requiredLocalClassBinding.supporting == related31 [specialRegion.reading.source]

-- Test case observations are bound to the actual selected clause/action/category.
-- The common condition compiler, not a new article evaluator, owns scope.
private def establishment31 (e : Edition) (actor category : ObjectId) (ev : ObjectId → FactStatus) : Option FactStatus := do
  let db ← registry31
  let s ← (db.atEdition (article31.key `establishSpecialRegion) e).toOption
  let root ← (query s `establishSpecialRegion.establishmentFrame).toOption
  let verb := (← (query s `establishSpecialRegion.establish).toOption).cursor
  let frame ← verb.predication.toOption
  let [member] ← frame.targets.toOption | none
  let subject ← frame.subject.objectId.toOption
  let system ← classification31 db e
  let target ← (member.head.categoryKeyFor system).toOption
  let (plan,inputs) ← root.conditionInputs.toOption
  let [input] := inputs | none
  let requirement ← input.binding.objectId.toOption
  guard (frame.modality == some .power && input.name == `establishSpecialRegion.requirement)
  let evidence : FactKey Nat := ⟨s.record.site,input.owner.id,0,.state category requirement⟩
  let keys := [(input.name,evidence)]
  guard ((checkLocatedConditionBindings plan inputs [input.owner] keys).isOk)
  let bound ← (bindConditionObservations plan keys).toOption
  return (FactStatus.ofBool (actor == subject && category == target)).and
    (bound.evaluate [(evidence,ev requirement)])
#guard establishment31 .amended2018 state31 category31 (fun key => if key == id31 "necessityToEstablish" then .undetermined else .negated) == some .undetermined
#guard establishment31 .amended2018 state31 ⟨"cn.category.administrative-division.province"⟩ (fun _ => .established) == some .negated
#guard establishment31 .amended2018 ⟨"other"⟩ category31 (fun _ => .established) == some .negated
#guard statuses31.all fun status => establishment31 .amended2018 state31 category31 (fun key => if key == id31 "necessityToEstablish" then status else .undetermined) == some status

private def regime31 (e : Edition) (actor region law : ObjectId) (ev : ObjectId → FactStatus) : Option FactStatus := do
  let db ← registry31
  let s ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) e).toOption
  let root ← (query s `prescribeSpecialRegionSystem).toOption
  let regionField := (← (query s `prescribeSpecialRegionSystem.region).toOption).cursor
  let lawField := (← (query s `prescribeSpecialRegionSystem.law).toOption).cursor
  let legislature := (← (query s `prescribeSpecialRegionSystem.legislator).toOption).cursor
  let (plan,inputs) ← root.conditionInputs.toOption
  let [circumstances,legislator,form] := inputs | none
  guard (legislator.binding.id == legislature.id && form.binding.id == lawField.id &&
    plan.inputs == [`prescribeSpecialRegionSystem.circumstances,`prescribeSpecialRegionSystem.legislator,`prescribeSpecialRegionSystem.law])
  let system ← classification31 db e
  let actualRegion ← (regionField.categoryKeyFor system).toOption
  let actualLaw ← lawField.objectId.toOption
  let actualActor ← legislature.identity.orElse (fun _ => legislature.objectId.toOption)
  let actualCirc ← circumstances.binding.objectId.toOption
  ScopeEvidence.observe plan (FactStatus.ofBool (region == actualRegion))
    [(circumstances.name,ev actualCirc),(legislator.name,.ofBool (actor == actualActor)),
      (form.name,.ofBool (law == actualLaw))]
private def law31 := field31 .amended2018 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem.law
#guard law31.any fun law => regime31 .amended2018 npcOrgId category31 law (fun key => if key == id31 "specificCircumstances" then .established else .negated) == some .established
#guard law31.any fun law => regime31 .amended2018 npcOrgId category31 law (fun key => if key == id31 "necessityToEstablish" then .established else .undetermined) == some .undetermined
#guard law31.any fun law => regime31 .amended2018 npcOrgId ⟨"cn.category.administrative-division.county"⟩ law (fun _ => .established) == some .negated
#guard regime31 .amended2018 npcOrgId category31 ⟨"not-a-law"⟩ (fun _ => .established) == some .negated
#guard law31.any fun law => regime31 .amended2018 CnLaw.Semantics.OrganizationAuthority.stateCouncilOrgId category31 law (fun _ => .established) == some .negated
#guard HistoricalCorpus.supportedEditions.all fun e =>
  (ScopeEvidence.conditions article31 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem e).any fun plan =>
    statuses31.all fun written => let law := fun k => if k == `prescribeSpecialRegionSystem.law then written else .established
      plan.evaluate law == written && statuses31.all fun doneSo => (plan.evaluate law).and doneSo == written.and doneSo
#guard (show Option Bool from do
  let db ← registry31
  let s ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) .amended2018).toOption
  let region := (← (query s `prescribeSpecialRegionSystem.region).toOption).cursor
  let parent ← region.parent?
  let cited ← (parent.resolve `establishSpecialRegion.specialRegionTerm).toOption
  return cited.origin.spelling == "特别行政区" && cited.targetKey == article31.key `establishSpecialRegion).getD false

private def proposedRegion31 : ObjectId := ⟨"case.proposed-region"⟩
private def anotherRegion31 : ObjectId := ⟨"case.other-region"⟩
private def draftRegime31 : ObjectId := ⟨"case.proposed-regime"⟩
private def establishmentOn31Native (actor category proposed : ObjectId)
    (qualify necessary : ObjectId → ObjectId → ObjectId → FactStatus) : Option FactStatus := do
  let db ← registry31
  let s ← (db.atEdition (article31.key `establishSpecialRegion) .amended2018).toOption
  let action := (← (query s `establishSpecialRegion.establish).toOption).cursor
  let p ← action.predication.toOption
  let [target] ← p.targets.toOption | none
  let [qualified] ← target.member.nominalGroupReferenceQualifications.toOption | none
  let head := qualified.head
  let [feature] := qualified.qualifiers.nominal | none
  guard (qualified.qualifiers.relative.isEmpty && feature.referring.isNone)
  guard (feature.governor == head.occurrence && feature.relation == .amod)
  let verb ← action.objectId.toOption
  let prerequisite := establishment31 .amended2018 actor category (necessary proposed verb)
  let system ← classification31 db .amended2018
  let categoryId ← head.identity.categoryKeyFor? system
  let .object featureId := feature.member.identity | none
  return (qualify proposed categoryId featureId).and (← prerequisite)
#guard establishmentOn31Native state31 category31 proposedRegion31
  (fun id category qualifier => if id == proposedRegion31 && category == category31 && qualifier == id31 "specialCharacter" then .established else .negated)
  (fun id _ _ => if id == anotherRegion31 then .established else .undetermined) == some .undetermined
private def proposedLaw31 (scope : ObjectId) : Option FactStatus := do
  let law ← law31
  let particular ← field31 .amended2018 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem.particular
  let feature ← field31 .amended2018 `prescribeSpecialRegionSystem `prescribeSpecialRegionSystem.specialCategory
  let status ← regime31 .amended2018 npcOrgId category31 law (fun condition =>
    .ofBool (scope == proposedRegion31 && condition == id31 "specificCircumstances" && particular == id31 "particularCircumstances"))
  return status.and (FactStatus.ofBool (feature == id31 "specialCharacter"))
#guard proposedLaw31 proposedRegion31 == some .established
#guard proposedLaw31 anotherRegion31 == some .negated

-- Different concrete regions and proposed regimes remain distinct event
-- instances. Applicability does not establish execution or enactment.
structure ProposalCase31 where
  region : ObjectId
  proposal : ObjectId
  category : ObjectId
  authority : Option ObjectId
  form : Option ObjectId
  deriving DecidableEq
private def execution31 (operation : Lean.Name) (wanted supplied : ProposalCase31) (status : FactStatus) : Option FactStatus := do
  let db ← registry31
  let owner := if operation == `establishSpecialRegion.establish then `establishSpecialRegion else `prescribeSpecialRegionSystem
  let s ← (db.atEdition (article31.key owner) .amended2018).toOption
  let op := (← (query s operation).toOption).cursor
  let act ← op.objectId.toOption
  let key := fun (c : ProposalCase31) => (⟨s.record.site,op.id,c,match c.authority with
    | some who => .relation who act c.proposal
    | none => .relation c.proposal act c.region⟩ : FactKey ProposalCase31)
  return (key wanted).read [(key supplied,status)]
private def case31 (region proposal : ObjectId) (actor : Option ObjectId) (law : Option ObjectId) : ProposalCase31 :=
  ⟨region,proposal,category31,actor,law⟩
private def enact31 (region proposal : ObjectId) (status : FactStatus) :=
  execution31 `prescribeSpecialRegionSystem.implementedRegime (case31 region proposal none none)
    (case31 proposedRegion31 draftRegime31 none none) status
#guard statuses31.all fun status => enact31 proposedRegion31 draftRegime31 status == some status && proposedLaw31 proposedRegion31 == some .established
#guard enact31 anotherRegion31 draftRegime31 .established == some .undetermined
#guard enact31 proposedRegion31 ⟨"case.other-regime"⟩ .established == some .undetermined
#guard establishmentOn31Native state31 category31 proposedRegion31 (fun _ _ _ => .established)
  (fun id act need => .ofBool (id == proposedRegion31 && act == id31 "establishRegion" && need == id31 "necessityToEstablish")) == some .established
private def establishmentFact31 (region : ObjectId) (status : FactStatus) :=
  execution31 `establishSpecialRegion.establish (case31 region region (some state31) none)
    (case31 proposedRegion31 proposedRegion31 (some state31) none) status
private def prescriptionFact31 (region : ObjectId) (status : FactStatus) :=
  execution31 `prescribeSpecialRegionSystem.prescribe (case31 region draftRegime31 (some npcOrgId) law31)
    (case31 proposedRegion31 draftRegime31 (some npcOrgId) law31) status
#guard statuses31.all fun status => establishmentFact31 proposedRegion31 status == some status &&
  proposedLaw31 proposedRegion31 == some .established && prescriptionFact31 proposedRegion31 status == some status
#guard establishmentFact31 anotherRegion31 .established == some .undetermined
#guard prescriptionFact31 anotherRegion31 .established == some .undetermined


-- Old #19: the full predication, exact actor and exactly one applicable
-- object qualifier at every edition. Old #36: canonical Article 5 law.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry31
  let s ← (db.atEdition (article31.key `establishSpecialRegion) e).toOption
  let verb := (← (query s `establishSpecialRegion.establish).toOption).cursor
  let p ← verb.predication.toOption
  let [target] ← p.targets.toOption | none
  let [qualified] ← target.member.nominalGroupReferenceQualifications.toOption | none
  let head := qualified.head
  let [feature] := qualified.qualifiers.nominal | none
  guard (qualified.qualifiers.relative.isEmpty && feature.referring.isNone)
  let expected ← (query s `establishSpecialRegion.specialCategory).toOption
  let stateSource ← (db.atEdition (article1.key `stateNature) e).toOption
  let state ← (query stateSource `stateNature.subject).toOption
  let prescribe ← (db.atEdition (article31.key `prescribeSpecialRegionSystem) e).toOption
  let law ← (query prescribe `prescribeSpecialRegionSystem.law).toOption
  let lawSource ← (db.atEdition (article5.key `constitutionalSupremacy) e).toOption
  let canonicalLaw ← (query lawSource `constitutionalSupremacy.nationalLaw).toOption
  return p.predicate.id == verb.id && p.predicate.identity == some (id31 "establishRegion") &&
    p.subject.objectId.toOption == state.cursor.objectId.toOption && p.subject.objectId.toOption == some state31 &&
    p.modality == some .power && head.identity == .category (← classification31 db e) category31 && feature.governor == head.occurrence &&
    feature.relation == .amod && feature.member.occurrence == expected.id && feature.member.identity == .object (id31 "specialCharacter") &&
    law.cursor.objectId.toOption == canonicalLaw.cursor.objectId.toOption).getD false
CNLAW-END-TESTS -/
