import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-!
# 宪法第二章：通信自由和通信秘密

两项权利分别受保护。第二句的「除……外」只排除一般禁止在特定
通信检查上的适用，不自行提供授权或认定行为合法。事由、机关、程序
均须核对同一行为；缺证不当成例外已成立或已被排除。
-/
namespace CnLaw.Semantics.Constitution.CommunicationsProtection
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel


formalized_article article40
  retained_from .enacted1982
  where
  | S protectCommunication source 40 "1"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN condition citizen
          | PROPN "中华人民共和国" .nmod => use_term stateNature.prcTerm as country =>
              { explanation := "限定为中华人民共和国公民。" }
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizen := protectListedOwnership.citizen =>
                  { explanation := "两项通信权利适用的公民主体。" }
        | PART "的" .case, { explanation := "两项权利均归该公民。", value := .term protectCommunication.citizen }
        , { description := "此实际公民归属分别限定两项通信权利。", adjunctDistribution := .distributive }
      | NOUN as rights
        | NOUN export_term communicationFreedomTerm
          | NOUN "通信" .compound =>
              model communication : ObjectId := ⟨"cn.constitution.art40.communication"⟩ =>
                { explanation := "两项权利共同的通信范围；不自行将某种传播方式纳入或排除。" }
          | NOUN "自由" =>
              model freedom : ObjectId := ⟨"cn.constitution.art40.freedom"⟩ =>
                { explanation := "通信自由是一项独立权利，不同于通信秘密。" }
        | CCONJ "和"
        | NOUN .conj export_term communicationSecrecyTerm
          | NOUN "通信" .compound =>
              model secrecyScope := protectCommunication.communication =>
                { explanation := "与通信自由共用通信范围，不把两项权利合并。" }
          | NOUN "秘密" =>
              model secrecy : ObjectId := ⟨"cn.constitution.art40.secrecy"⟩ =>
                { explanation := "通信秘密受保护，不以一并侵犯通信自由为前提。" }
    | VERB
      | AUX "受", { explanation := "保护依据为法律。", value := .term protectCommunication.law }
      | NOUN .adjunction
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as law =>
              { explanation := "保护由法律落实，本句不规定每一种救济。" }
        | PART "的", { explanation := "法律所给的保护。", value := .term protectCommunication.law }
      | VERB "保护" => model rightModality : NKind := .right => { explanation := "确认两项受保护的权利。" }
    | PUNCT "。"

  | S noCommunicationInterference source 40 "1"
    | S .exception as exceptionScope
      | ADP "除",
        { explanation := "引出针对本次通信检查的限定例外。", value := .term noCommunicationInterference.inspection }
      | ADP .adjunction .obl
        | ADP "因", { explanation := "须出于原文列举的需要。" }
        | NOUN .obl
          | NOUN .adjunction
            | NOUN .any as inspectionReasons condition
              | NOUN export_term _root_.CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm
                | NOUN "国家" .nmod =>
                    model securityCountry := stateNature.subject =>
                      { explanation := "国家是安全的归属方，不是检查的实际实施机关。" }
                | NOUN "安全" =>
                    model nationalSecurity : ObjectId := ⟨"cn.constitution.art28.nationalSecurity"⟩ =>
                      { explanation := "1982 年即见于本句；第二十八条到 1999 年才沿用该概念。" }
              | CCONJ "或者", { explanation := "两类需要择一即可；这一选择不免除机关和程序条件。" }
              | VERB .conj
                | VERB "追查" =>
                    model investigation : ObjectId := ⟨"cn.constitution.art40.criminalInvestigation"⟩ =>
                      { explanation := "作为通信检查的调查需要，不等于个案已有有罪判决。" }
                | NOUN "刑事犯罪" .obj =>
                    model criminalMatter : ObjectId := ⟨"cn.constitution.art40.criminalMatter"⟩ =>
                      { explanation := "限定追查属于刑事犯罪事项，不把民事、行政事项直接纳入。" }
            | PART "的", { explanation := "需要统摄两项事由。" }
          | NOUN "需要", { explanation := "要求同一检查有这类实际需要；不是事由字样一出现就成立。" }
      | PUNCT "，"
      | ADP .adjunction .obl
        | ADP "由" => model inspectionActorRole : ArgumentStructure.ThetaRole := .agent => { explanation := "限定检查的实施机关。" }
        | NOUN .obl .any as inspectionActors condition
          | PROPN "公安机关" =>
              model police := arrestProtection.publicSecurityOrganization =>
                { explanation := "复用公安机关类别；个案实施主体须另核。" }
          | CCONJ "或者", { explanation := "同一次检查由公安机关或检察机关实施。" }
          | PROPN "检察机关" .conj =>
              model procuratorate := arrestProtection.procuratorateOrganization =>
                { explanation := "由检察机关实施是另一机关分支，不等于检察机关作过决定即可。" }
      | ADP .adjunction .obl
        | ADP "依照" => model inspectionBasis : NormativeBasis := .sourceRequired => { explanation := "检查须遵循该程序。" }
        | NOUN .obl condition procedure
          | S .adjunction .acl
            | NOUN "法律" .nsubj =>
                use_term constitutionalSupremacy.nationalLawTerm as procedureSource =>
                  { explanation := "程序的依据必须是法律规定。" }
            | VERB "规定" =>
                model prescription : ObjectId := ⟨"cn.constitution.art40.prescription"⟩ =>
                  { explanation := "法律须规定该程序，不由本句拟制一套程序。" }
            | PART "的",
              { explanation := "法律规定的是所遵循的程序。", value := .term noCommunicationInterference.prescription }
          | NOUN "程序" =>
              model procedure : ObjectId := ⟨"cn.constitution.art40.legallyPrescribedProcedure"⟩ =>
                { explanation := "核验本次检查实际遵循的法定程序。" }
      | VERB as inspectionConduct condition inspection
        | ADP .adjunction .obl
          | ADP "对" => model inspectionObjectRole : ArgumentStructure.ThetaRole := .theme => { explanation := "检查对象是通信。" }
          | NOUN "通信" .obl =>
              model inspectedObject := protectCommunication.communication =>
                { explanation := "例外对象只限通信。" }
        | VERB "进行" .aux,
            { explanation := "核实施行检查及其通信对象，而非仅拟议、申请或批准。", value := .term noCommunicationInterference.inspection }
        | VERB "检查" =>
            model inspection : ObjectId := ⟨"cn.constitution.art40.communicationsInspection"⟩ =>
              { explanation := "须为本次通信检查，不能借同一机关的其他检查来排除禁止。" }
      | PART "外",
        { explanation := "至此结束检查例外，不扩及其他行为。", value := .term noCommunicationInterference.inspection }
    | PUNCT "，"
    | NOUN .nsubj
      | DET "任何" .det =>
          model allActors : CnLaw.LegalModel.ScopeQuantifier := .universal =>
            { explanation := "及于两类主体。" }
      | NOUN .any condition
        | NOUN "组织" =>
            model organization : ObjectId := ⟨"cn.constitution.art40.organization"⟩ =>
              { explanation := "一般禁止的主体之一，不以属于实施检查的机关为前提。" }
        | CCONJ "或者"
        | NOUN "个人" .conj =>
            model individual : ObjectId := ⟨"cn.constitution.art40.individual"⟩ =>
              { explanation := "一般禁止同样适用于个人。" }
    | VERB
      | AUX "不得" .aux =>
          model banModality : NKind := .prohibition =>
            { explanation := "排除同一行为适用所列例外后，禁止侵犯任一受保护权利。" }
      | ADP .adjunction .advmod
        | ADP "以", { explanation := "理由不能扩大例外。", value := .term noCommunicationInterference.reasons }
        | NOUN .obl
          | DET "任何" .det =>
              model allReasons : CnLaw.LegalModel.ScopeQuantifier := .universal =>
                { explanation := "不因理由不同而免除禁令。" }
          | NOUN "理由" =>
              model reasons : ObjectId := ⟨"cn.constitution.art40.otherReasons"⟩ =>
                { explanation := "一般理由不能扩大本句列出的例外。" }
      | VERB "侵犯" => model infringement : ObjectId := ⟨"cn.constitution.art40.infringeCommunicationRights"⟩ => { explanation := "侵犯任一项权利即满足本句行为范围。" }
      | NOUN .obj
        | NOUN .adjunction .nmod condition citizen
          | NOUN "公民" =>
              use_term protectListedOwnership.citizenTerm =>
                model citizen := protectListedOwnership.citizen =>
                  { explanation := "确认被侵犯权利所属的公民，不是行为人的身份。" }
          | PART "的" .case, { explanation := "公民是两项权利的享有者。", value := .term noCommunicationInterference.citizen }
          , { description := "同一公民归属分别限定两项通信权利。", adjunctDistribution := .distributive }
        | NOUN .any as rights condition
          | NOUN use_term protectCommunication.communicationFreedomTerm
            | NOUN "通信" .compound =>
                model freedomScope := protectCommunication.communication =>
                  { explanation := "同一通信类型的自由。" }
            | NOUN "自由" => model freedom := protectCommunication.freedom
          | CCONJ "和"
          | NOUN .conj use_term protectCommunication.communicationSecrecyTerm
            | NOUN "通信" .compound =>
                model secrecyScope := protectCommunication.communication =>
                  { explanation := "同一通信类型的秘密。" }
            | NOUN "秘密" => model secrecy := protectCommunication.secrecy
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CommunicationsProtection

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.Tests.Sources.Geometry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«013-PrivateProperty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«028-PublicOrder»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«037-PersonalFreedom»
import CnLaw.Semantics.Constitution.«2-FundamentalRightsAndDuties».«040-CommunicationsProtection»
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations
import CnLawNational.N.Constitution.S001.Part001
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

open CnLaw CnLaw.Objects CnLaw.Organization CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.CommunicationsProtection

/-- The callback-based facts are gathered for one actor, act, communication, and instant. -/
private structure CommunicationCase where
  inScope : FactStatus
  citizen : FactStatus
  actorIs : ObjectId → FactStatus
  infringes : ObjectId → FactStatus
  constitutes : ObjectId → ObjectId → FactStatus
  necessaryFor : ObjectId → Option ObjectId → FactStatus
  byOrgan : ObjectRef → FactStatus
  follows : ObjectId → ObjectId → ObjectId → FactStatus

/-- The queried event and its parties do not vary between applicability and exception. -/
private structure CommunicationKey (Time : Type) where
  instant : Time
  event : ObjectId
  actor : ObjectId
  rightHolder : ObjectId
  communication : ObjectId
  deriving DecidableEq

private def inputs40 := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble,GeneralPrinciple.article1,GeneralPrinciple.article3,RuleOfLaw.article5,PrivateProperty.article13,PublicOrder.article28,PersonalFreedom.article37,article40]
private def id40 (n : String) : ObjectId := ⟨"cn.constitution.art40." ++ n⟩
private def country : ObjectId := ⟨"cn-prc"⟩
private def citizen : ObjectId := ⟨"cn.constitution.citizen"⟩
private def law : ObjectId := ⟨"cn.legal.nationalLaw"⟩
private def nationalSecurity : ObjectId := ⟨"cn.constitution.art28.nationalSecurity"⟩
private def communication := id40 "communication"
private def freedom := id40 "freedom"
private def secrecy := id40 "secrecy"
private def organization := id40 "organization"
private def individual := id40 "individual"
private def investigation := id40 "criminalInvestigation"
private def criminalMatter := id40 "criminalMatter"
private def prescription := id40 "prescription"
private def procedure := id40 "legallyPrescribedProcedure"
private def inspection := id40 "communicationsInspection"
private def inspectedObject := communication
private def reasons := id40 "otherReasons"
private def publicSecurityClass40 : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨CnLaw.Semantics.OrganizationAuthority.publicSecurityType.key⟩
private def peopleProcuratorateClass40 : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨CnLaw.Semantics.OrganizationAuthority.peopleProcuratorateType.key⟩
private def sentences := (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs40 article40).getD []
private def national := CnLawNational.N.Constitution.S001.i_94.rules

#guard sentences.length == 12
#guard (sentences.map (·.source.provision.edition)).eraseDups.length == 6
private def independentWritten : List String :=
  national.map fun entry =>
    if entry.kind == .prohibition then "除" ++ String.intercalate "，" entry.exc ++ "外，" ++ entry.quote
    else entry.quote
#guard (sentences.map (·.source.quotation)).eraseDups == independentWritten
#guard independentWritten.all (fun text =>
  (sentences.filter (·.source.quotation == text)).length == 6)
private def rights40 (isProtected : Bool) (epoch : Edition) : Option (List (ObjectId × ObjectId)) := do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let owner := if isProtected then `protectCommunication else `noCommunicationInterference
  let s ← (db.atEdition (article40.key owner) epoch).toOption
  let field := if isProtected then `protectCommunication.rights else `noCommunicationInterference.rights
  let h ← (query s field).toOption
  let members ← h.cursor.nominalSelections.toOption
  members.mapM fun m => do
    let [modifier] := m.dependents | none
    guard (modifier.node.row.grammar.dependency == some .compound)
    return (← modifier.objectId.toOption,← m.head.objectId.toOption)
#guard HistoricalCorpus.supportedEditions.all fun e => rights40 true e == rights40 false e && rights40 true e == some [(communication,freedom),(communication,secrecy)]
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let a ← (db.atEdition (article40.key `protectCommunication) .enacted1982).toOption
  let b ← (db.atEdition (article40.key `noCommunicationInterference) .enacted1982).toOption
  let right ← (query a `protectCommunication.rightModality).toOption
  let ban ← (query b `noCommunicationInterference.banModality).toOption
  return national.map (·.kind) == [← right.cursor.modality,← ban.cursor.modality]).getD false
private def protectedAt (instant : Nat) (holder right : ObjectId) (scope : FactStatus)
    (classify : Nat → ObjectId → ObjectId → ObjectId → FactStatus) : FactStatus := (show Option FactStatus from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `protectCommunication) .enacted1982).toOption
  let h ← (query s `protectCommunication.rightModality).toOption
  let frame ← h.cursor.predicateContentFor none |>.toOption
  let source ← (query s `protectCommunication.law).toOption
  guard (source.cursor.objectId.toOption == some law)
  let subject ← frame.subject
  let groups ← subject.nominalGroupQualifications.toOption
  let [(_,edges)] := groups.filter (fun row => row.1.identity == right) | return .negated
  let [person] := edges.filter (fun q => q.member.identity == citizen) | none
  let [nation] := edges.filter (fun q => q.member.identity == country && q.governor == person.member.occurrence) | none
  guard (frame.modal.any (·.modality == some .right))
  return scope.and (classify instant holder nation.member.identity person.member.identity)).getD .undetermined
#guard [freedom,secrecy].all fun right => protectedAt 1 ⟨"holder"⟩ right .established (fun _ _ _ kind => .ofBool (kind == citizen)) == .established
private def termUseRights40 : Bool := (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) .enacted1982).toOption
  let h ← (query s `noCommunicationInterference.rights).toOption
  let g ← h.cursor.projectedGroup
  let rows ← g.members.mapM fun c => do
    let [ref] := c.node.row.grammar.references.filterMap (fun link => match link with | .exported n => some n | _ => none) | none
    let origin ← (c.resolve ref).toOption
    guard (origin.targetKey == article40.key `protectCommunication && c.node.row.exports.isEmpty)
    return origin.origin.spelling
  return rows == ["通信自由","通信秘密"]).getD false
#guard termUseRights40
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let first ← (db.atEdition (article40.key `protectCommunication) e).toOption
  let second ← (db.atEdition (article40.key `noCommunicationInterference) e).toOption
  let countryNode ← (query first `protectCommunication.country).toOption
  let securityCountry ← (query second `noCommunicationInterference.securityCountry).toOption
  let security ← (query second `noCommunicationInterference.nationalSecurity).toOption
  let procedureSource ← (query second `noCommunicationInterference.procedureSource).toOption
  let canonical ← (db.atEdition (RuleOfLaw.article5.key `constitutionalSupremacy) e).toOption
  let nationalLaw ← (query canonical `constitutionalSupremacy.nationalLaw).toOption
  let citation ← (procedureSource.cursor.resolve `constitutionalSupremacy.nationalLawTerm).toOption
  return countryNode.cursor.objectId.toOption == some country &&
    securityCountry.cursor.objectId.toOption == countryNode.cursor.objectId.toOption &&
    security.cursor.objectId.toOption == some nationalSecurity &&
    procedureSource.cursor.objectId.toOption == nationalLaw.cursor.objectId.toOption &&
    nationalLaw.cursor.objectId.toOption == some law &&
    citation.targetKey == RuleOfLaw.article5.key `constitutionalSupremacy &&
    citation.target.record.site == canonical.record.site).getD false
-- An explicit finite lexical relative and a subordinate sentence can bind
-- the same expressed legal subject. Neither a changed source tree nor a
-- wrong-role law occurrence can certify the original legal prescription.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) e).toOption
  let source ← (query s `noCommunicationInterference.procedureSource).toOption
  let prescribing ← (query s `noCommunicationInterference.prescription).toOption
  let clause ← source.cursor.parent?
  guard (clause.node.row.grammar.category == .S && clause.node.row.grammar.dependency == some .acl &&
    clause.node.row.grammar.adjunction)
  let [p] ← clause.relativePredications.toOption | none
  guard (p.predicate.id == prescribing.id && p.subject.any (fun a => a.id == source.id && a.objectId.toOption == some law) &&
    p.object.isNone && p.modifiers.isEmpty && p.obliques.isEmpty)
  for wrongRole in [false,true] do
    let changed := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == clause.id then {row with grammar.category := .lex .VERB}
      else if wrongRole && i == source.id then {row with grammar.dependency := some .obj}
      else row
    let tree ← certify changed
    guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site changed)
    let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == article40.key `noCommunicationInterference && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record id epoch
    let modified : Registry Edition := {db with record := override}
    let selected ← (modified.atEdition (article40.key `noCommunicationInterference) e).toOption
    let relative ← Cursor.at? selected clause.id
    let [actual] ← relative.relativePredications.toOption | none
    guard (actual.predicate.id == prescribing.id && actual.modifiers.isEmpty && actual.obliques.isEmpty)
    let operation ← (query selected `noCommunicationInterference.inspection).toOption
    let conduct ← (operation.cursor.predicateContentFor none).toOption
    let procedureNode ← (query selected `noCommunicationInterference.procedure).toOption
    let basis ← conduct.obliques.find? (fun scope => scope.node.start ≤ procedureNode.id && procedureNode.id ≤ scope.id)
    if wrongRole then
      guard (actual.subject.isNone && actual.object.any (fun a => a.id == source.id && a.objectId.toOption == some law))
      guard ((conduct.procedureDemand basis ()).toOption.isNone)
    else
      guard (actual.subject.any (fun a => a.id == source.id && a.objectId.toOption == some law) && actual.object.isNone)
      let demand ← (conduct.procedureDemand basis ()).toOption
      let .procedureCompliance evidence := demand.role | none
      guard (evidence.procedure.occurrence == procedureNode.id &&
        evidence.prescription.subject.any (fun a => a.occurrence == source.id && a.identity == law) &&
        evidence.prescription.predicate.identity == some prescription)
  return true).getD false

private structure CommunicationDemands40 where
  scope : ConditionScope FactStatus
  keys : List (Lean.Name × FactKey (CommunicationKey Nat))
private def demands40 (k : CommunicationKey Nat) : Option CommunicationDemands40 := do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) .amended2018).toOption
  let root ← (query s `noCommunicationInterference).toOption
  let (scope,inputs) ← root.conditionScopeInputs.toOption
  let operation ← (query s `noCommunicationInterference.inspection).toOption
  let conduct ← operation.cursor.predicateContentFor none |>.toOption
  let target ← conduct.object
  let targetOccurrence ← target.objectOccurrence.toOption
  let op ← operation.cursor.predicateOccurrence.toOption
  guard (op.identity == some inspection && targetOccurrence.identity == communication && conduct.subject.isNone)
  let reasons ← (query s `noCommunicationInterference.inspectionReasons).toOption
  let parts ← reasons.cursor.children
  guard (reasons.node.row.group == some .any &&
    conduct.obliques.any (fun phrase => phrase.node.start ≤ reasons.id && reasons.id ≤ phrase.id))
  let bindings ← inputs.mapM fun input => do
    let name := input.name
    let c := input.binding
    let site := s.record.site
    let fact ← if name == `noCommunicationInterference.nationalSecurity then do
      -- The condition owner is the selected lexical endpoint; qualification
      -- belongs to its actual same-branch nominal projection, not its leaf.
      let branch ← c.parent?
      guard (input.owner.id == c.id && parts.any (·.id == branch.id) &&
        branch.node.row.grammar.category == .lex .NOUN)
      let (obj,q) ← branch.qualifiedConditionObject.toOption
      guard (obj.occurrence == c.id && obj.identity == nationalSecurity && q.any (fun edge => edge.governor == obj.occurrence && edge.member.identity == country))
      some (⟨site,input.owner.id,k,.qualifiedCondition k.actor op obj q⟩ : FactKey (CommunicationKey Nat))
    else if name == `noCommunicationInterference.investigation then do
      let branch ← c.parent?
      guard (input.owner.id == c.id && parts.any (·.id == branch.id) &&
        branch.node.row.grammar.category == .lex .VERB &&
        branch.node.row.grammar.dependency == some .conj)
      let lexical ← branch.head
      let targetNode ← branch.role .obj
      let obj ← (query s `noCommunicationInterference.criminalMatter).toOption
      let action ← c.predicateOccurrence.toOption
      guard (lexical.id == c.id && targetNode.id == obj.id &&
        action.identity == some investigation)
      let (target,qualifications) ← targetNode.qualifiedConditionObject.toOption
      guard (target.occurrence == obj.id && target.identity == criminalMatter && qualifications.isEmpty)
      some ⟨site,input.owner.id,k,.qualifiedCondition k.actor action target []⟩
    else if [ `noCommunicationInterference.police, `noCommunicationInterference.procuratorate].contains name then do
      let actor ← c.objectReference.toOption
      some ⟨site,input.owner.id,k,.performance k.actor inspection actor⟩
    else if name == `noCommunicationInterference.procedure then do
      let some basis := conduct.obliques.find? (fun scope => scope.node.start ≤ input.owner.id && input.owner.id ≤ scope.id) | none
      let key ← (conduct.procedureDemand basis k).toOption
      let .procedureCompliance evidence := key.role | none
      guard (evidence.procedure.occurrence == c.id && evidence.prescription.subject.any (·.identity == law) &&
        evidence.prescription.predicate.identity == some prescription && evidence.procedure.identity == procedure)
      some key
    else if name == `noCommunicationInterference.inspection then
      some ⟨site,input.owner.id,k,.predicateObservation ⟨none,op,targetOccurrence,[],none⟩⟩
    else if name == `noCommunicationInterference.citizen then do
      let actualCitizen ← c.objectId.toOption
      guard (actualCitizen == citizen)
      some ⟨site,input.owner.id,k,.membership k.rightHolder country actualCitizen⟩
    else if [ `noCommunicationInterference.organization, `noCommunicationInterference.individual].contains name then do
      let category ← c.objectOccurrence.toOption
      some ⟨site,input.owner.id,k,.qualifiedMembership k.actor category []⟩
    else if [ `noCommunicationInterference.freedom, `noCommunicationInterference.secrecy].contains name then do
      let right ← c.objectId.toOption
      some ⟨site,input.owner.id,k,.interference k.event k.rightHolder right (some k.communication)⟩
    else none
    return (name,fact)
  guard (scope.activeStatusPlan.inputs == bindings.map Prod.fst && scope.premise.inputs.length == 5 && scope.exceptionPlan.any (·.inputs.length == 6))
  return ⟨scope,bindings⟩
private def citizenClass40 := citizen
private def CommunicationCase.observe (f : CommunicationCase) (key : FactKey (CommunicationKey Nat)) : FactStatus :=
  match key.role with
  | .membership person nation kind => if person == key.instanceId.rightHolder && nation == country && kind == citizenClass40 then f.citizen else .undetermined
  | .qualifiedMembership _ category _ => f.actorIs category.identity
  | .interference _ _ right _ => f.infringes right
  | .qualifiedCondition _ predicate target _ =>
    if target.identity == nationalSecurity then f.necessaryFor target.identity none
    else (predicate.identity.map (fun action => f.necessaryFor action (some target.identity))).getD .undetermined
  | .performance _ _ actor => f.byOrgan actor
  | .predicateObservation frame => (frame.predicate.identity.map (fun action => f.constitutes action frame.target.identity)).getD .undetermined
  | .procedureCompliance actual => match actual.prescription.subject, actual.prescription.predicate.identity with
    | some source,some action => f.follows source.identity action actual.procedure.identity
    | _,_ => .undetermined
  | _ => .undetermined
private def key : CommunicationKey Nat := ⟨1,⟨"event"⟩,⟨"actor"⟩,⟨"holder"⟩,⟨"message"⟩⟩
private def CommunicationDemands40.evaluate (d : CommunicationDemands40) (force : FactStatus)
    (facts : Observations (CommunicationKey Nat)) : FactStatus × FactStatus × FactStatus :=
  let read := fun name => ((d.keys.lookup name).map (·.read facts)).getD .undetermined
  let applies := force.and (d.scope.premise.evaluate read)
  let blocked := (d.scope.exceptionPlan.map (fun plan => plan.evaluate read)).getD .undetermined
  (applies,blocked,applies.and blocked.not)
private def assessment40 (f : CommunicationCase) : FactStatus × FactStatus × FactStatus :=
  (demands40 key).map (fun d => d.evaluate f.inScope (d.keys.map fun (_,k) => (k,f.observe k))) |>.getD (.undetermined,.undetermined,.undetermined)
private def active40 (f : CommunicationCase) := (assessment40 f).2.2
private def blocked40 (f : CommunicationCase) := (assessment40 f).2.1

private def base : CommunicationCase :=
  { inScope := .established
    citizen := .established
    actorIs := fun k => if k == (individual) then .established else .negated
    infringes := fun k => if k == (secrecy) then .established else .negated
    constitutes := fun act object =>
      if act == (inspection) &&
        object == (inspectedObject) then .established else .negated
    necessaryFor := fun ground detail =>
      if ground == (nationalSecurity) && detail.isNone
      then .established else .negated
    byOrgan := fun kind => if kind == (publicSecurityClass40) then .established else .negated
    follows := fun source rule process =>
      if source == law && rule == prescription && process == procedure then .established else .negated }

#guard base.follows law prescription procedure == .established &&
  base.follows ⟨"wrong.law"⟩ prescription procedure == .negated &&
  base.follows law ⟨"wrong.prescription"⟩ procedure == .negated &&
  base.follows law prescription ⟨"wrong.procedure"⟩ == .negated
#guard blocked40 base == .established
#guard active40 base == .negated
#guard blocked40 {base with
  necessaryFor := fun ground detail =>
    if ground == (investigation) &&
      detail == some (criminalMatter) then .established else .negated
  byOrgan := fun kind => if kind == (peopleProcuratorateClass40) then .established else .negated
  } == .established
#guard active40 {base with follows := fun _ _ _ => .undetermined} == .undetermined
#guard active40 {base with byOrgan := fun _ => .undetermined} == .undetermined
#guard active40 {base with necessaryFor := fun _ _ => .undetermined} == .undetermined
#guard active40 {base with constitutes := fun _ _ => .undetermined} == .undetermined
#guard active40 {base with follows := fun _ _ _ => .negated} == .established
#guard active40 {base with byOrgan := fun _ => .negated} == .established
#guard active40 {base with necessaryFor := fun _ _ => .negated} == .established
#guard active40 {base with constitutes := fun _ _ => .negated} == .established
#guard active40 {base with citizen := .undetermined, follows := fun _ _ _ => .negated} == .undetermined
#guard active40 {base with
  infringes := fun k => if k == (freedom) then .established else .negated
  follows := fun _ _ _ => .negated } == .established
#guard active40 {base with
  infringes := fun _ => .negated
  follows := fun _ _ _ => .negated } == .negated

private def query40 (k : CommunicationKey Nat) : FactStatus := (show Option FactStatus from do
  let d ← demands40 k
  let recorded ← demands40 key
  return (d.evaluate .established (recorded.keys.map fun (_,fact) => (fact,base.observe fact))).2.2).getD .undetermined
#guard query40 key == .negated
#guard query40 { key with event := ⟨"another-action"⟩ } == .undetermined
#guard query40 { key with actor := ⟨"another-actor"⟩ } == .undetermined
#guard query40 { key with rightHolder := ⟨"another-holder"⟩ } == .undetermined
#guard query40 { key with communication := ⟨"another-message"⟩ } == .undetermined
#guard query40 { key with instant := 2 } == .undetermined
#print axioms CommunicationDemands40.evaluate

#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) .enacted1982).toOption
  let term ← (s.term `CnLaw.Semantics.Constitution.PublicOrder.maintainPublicOrder.nationalSecurityTerm).toOption
  return term.spelling == "国家安全" && s.record.site.identity == article40.key `noCommunicationInterference && s.record.site.source.provision.edition == "1982-12-04").getD false

#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs40 article40 (fun site index =>
  if site.source.quotation.startsWith "除" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    geo.positions.any fun exception =>
      (geo.text exception).startsWith "除因" &&
      (geo.text exception).endsWith "进行检查外" &&
      geo.positions.any (fun main =>
        (geo.text main).startsWith "不得以任何理由" && main.parent == exception.parent)
  else true)).isSome

open CnLaw.Semantics.Constitution
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs40 article40 (fun site index =>
  (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.childSpellings index).any fun groups =>
    let same := sentences.filter (·.source.provision.edition == site.source.provision.edition)
    site.source.provision.paragraph == "1" && same.map (·.source.quotation) == independentWritten &&
      groups.contains ["通信自由", "和", "通信秘密"] &&
      (if site.source.quotation.startsWith "除" then
        groups.contains ["国家安全或者追查刑事犯罪的", "需要"] &&
        groups.contains ["国家安全", "或者", "追查刑事犯罪"] &&
        groups.contains ["追查", "刑事犯罪"] && groups.contains ["公安机关", "或者", "检察机关"] &&
        groups.contains ["依照", "法律规定的程序"] && groups.contains ["法律规定的", "程序"] && groups.contains ["对通信", "进行", "检查"] &&
        groups.contains ["任何", "组织或者个人"] && groups.contains ["以", "任何理由"] &&
        groups.contains ["公民的", "通信自由和通信秘密"]
      else groups.contains ["中华人民共和国公民的", "通信自由和通信秘密"] &&
        groups.contains ["受", "法律的", "保护"])
)).isSome

private def states40 : List FactStatus := [.established, .negated, .undetermined]
#guard (demands40 key).any fun d => (d.keys.filterMap (fun (_,k) => match k.role with | .performance _ _ ref => some ref | _ => none)) == [publicSecurityClass40,peopleProcuratorateClass40]
#guard (demands40 key).any fun d => (d.keys.filterMap (fun (_,k) => match k.role with | .qualifiedMembership _ category _ => some category.identity | _ => none)) == [organization,individual]
#guard (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) .enacted1982).toOption
  let a ← (query s `noCommunicationInterference.allActors).toOption
  let b ← (query s `noCommunicationInterference.allReasons).toOption
  return a.cursor.binding.bind (·.meaning) == some (.quantifier .universal) && b.cursor.binding.bind (·.meaning) == some (.quantifier .universal)).getD false

-- 机关身份、程序和检查事实各自独立。单有事由不能排除一般禁止。
#guard (demands40 key).any fun prepared => states40.all fun security => states40.all fun criminal =>
  states40.all fun policeStatus => states40.all fun procuratorStatus =>
  states40.all fun inspected => states40.all fun lawfulProcedure =>
    let f := { base with
      necessaryFor := fun ground detail =>
        if ground == nationalSecurity && detail.isNone then security
        else if ground == investigation && detail == some criminalMatter then criminal else .undetermined
      byOrgan := fun kind =>
        if kind == publicSecurityClass40 then policeStatus
        else if kind == peopleProcuratorateClass40 then procuratorStatus
        else .undetermined
      constitutes := fun act obj =>
        if act == inspection && obj == (communication) then inspected else .undetermined
      follows := fun source rule process =>
        if source == law && rule == prescription && process == procedure then lawfulProcedure
        else .undetermined }
    let exception := ((security.or criminal).and (policeStatus.or procuratorStatus)).and
      (lawfulProcedure.and inspected)
    let result := prepared.evaluate f.inScope (prepared.keys.map fun (_,fact) => (fact,f.observe fact))
    result == (.established,exception,exception.not)

#guard (demands40 key).any fun prepared => states40.all fun scope => states40.all fun holder =>
  states40.all fun org => states40.all fun person =>
  states40.all fun free => states40.all fun secret =>
    let f := { base with
               inScope := scope, citizen := holder
               actorIs := fun kind => if kind == organization then org else if kind == individual then person else .undetermined
               infringes := fun target => if target == freedom then free else if target == secrecy then secret else .undetermined
               constitutes := fun _ _ => .negated }
    let result := prepared.evaluate f.inScope (prepared.keys.map fun (_,fact) => (fact,f.observe fact))
    result.2.2 == (scope.and holder).and ((org.or person).and (free.or secret))

private def classify40 (day : Nat) (who : ObjectId) (state : ObjectId) (kind : ObjectId) : FactStatus :=
  if day == key.instant && who == key.rightHolder && state == (country) &&
      kind == (citizen) then .established else .undetermined
#guard [freedom, secrecy].all fun right =>
  protectedAt 1 key.rightHolder right .established classify40 == .established &&
  protectedAt 1 key.actor right .established classify40 == .undetermined
#guard protectedAt 1 key.rightHolder inspection .established classify40 == .negated

private def observed40 (k : CommunicationKey Nat) (act : FactStatus) := (show Option FactStatus from do
  let d ← demands40 k
  let recorded ← demands40 key
  let f := {base with constitutes := fun action obj => if action == inspection && obj == inspectedObject then act else .undetermined}
  return (d.evaluate .established (recorded.keys.map fun (_,fact) => (fact,f.observe fact))).2.2).getD .undetermined
#guard states40.all fun act => observed40 key act == act.not &&
  observed40 {key with communication := key.event} act == .undetermined
#guard states40.all fun status =>
  let f := {base with necessaryFor := (fun ground detail =>
    if ground == investigation && detail == some reasons then .established else status)}
  blocked40 f == status

-- 同文改挂也须被识别，事由、机关和程序直接限定检查例外。
#guard (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites inputs40 article40 (fun site index =>
  if site.source.quotation.startsWith "除" then (CnLaw.Semantics.Constitution.Tests.Sources.Geometry.ofIndex index).any fun geo =>
    index.nodes.toList.any fun node =>
      (node.children.mapM fun id => do
        let p ← geo.positions[id]?
        return geo.text p) == some
          ["除","因国家安全或者追查刑事犯罪的需要","，","由公安机关或者检察机关",
            "依照法律规定的程序","对通信进行检查","外"] &&
      ((node.children.filter (fun id =>
        (index.nodes[id]?).any (fun child =>
          child.row.grammar.adjunction && !child.children.isEmpty))).mapM fun id => do
            let p ← geo.positions[id]?
            return geo.text p) == some
          ["因国家安全或者追查刑事犯罪的需要","由公安机关或者检察机关","依照法律规定的程序"]
  else true)).isSome
-- Infringing a protected right and lawful inspection are not the same act.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← (HistoricalCorpus.registryFor inputs40).toOption
  let s ← (db.atEdition (article40.key `noCommunicationInterference) e).toOption
  let a ← (query s `noCommunicationInterference.infringement).toOption
  let frame ← (a.cursor.predicateContentFor none).toOption
  return a.cursor.actionIdentity.toOption == some ⟨"cn.constitution.art40.infringeCommunicationRights"⟩ &&
    a.cursor.actionIdentity.toOption != some inspection &&
    frame.predicate.id == a.id && frame.modal.any (·.modality == some .prohibition)).getD false
CNLAW-END-TESTS -/
