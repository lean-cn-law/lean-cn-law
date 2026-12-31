import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.CriminalCaseCoordination
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article140
  retained_from .enacted1982
  source 135 retained_from .enacted1982 through .amended2004
  source 140 retained_from .amended2018
  where
  | S criminalCoordination source "1"
    | NOUN .nsubj as actors
      | NOUN "人民法院" => use_term courtNature.courtTerm as court
      | PUNCT "、"
      | NOUN "人民检察院" .conj => use_term procuratorateNature.procuratorateTerm as procuratorate
      | CCONJ "和"
      | NOUN "公安机关" .conj => model police : ObjectRef := (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.public_security_organ"⟩)
    | VERB
      | VERB .adjunction .advcl condition handle
        , { adjunctDistribution := .distributive }
        | VERB "办理" => model handle : ObjectId := ⟨"cn.action.handle"⟩
        | NOUN .obj
          | ADJ "刑事" .amod => model criminal : ObjectId := ⟨"cn.category.criminal"⟩
          | NOUN "案件" => model caseKind : ObjectId := ⟨"cn.category.criminalCase"⟩
      | PUNCT "，"
      | VERB as duties
        | AUX "应当" .aux => model duty : NKind := .duty
        | VERB
          | VERB "分工" .advmod => model divide : ObjectId := ⟨"cn.action.divideResponsibility"⟩
          | VERB "负责" => model responsibility : ObjectId := ⟨"cn.action.beResponsible"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "互相" .advmod => model mutualCooperate : RelationClaims.Direction := .mutual
          | VERB "配合" => model cooperate : ObjectId := ⟨"cn.action.cooperate"⟩
        | PUNCT "，"
        | VERB .conj
          | ADV "互相" .advmod => model mutualConstrain := criminalCoordination.mutualCooperate
          | VERB "制约" => model constrain : ObjectId := ⟨"cn.action.constrain"⟩
      | PUNCT "，"
      | S .advcl
        | ADP "以" => model purposeLink : Clause.Linking := .purpose
        | VERB
          | VERB "保证" => model guarantee : ObjectId := ⟨"cn.action.guarantee"⟩
          | S .xcomp
            | ADJ "准确" .advmod => model accurate : ObjectId := ⟨"cn.qualifier.accurate"⟩
            | ADJ "有效" .advmod => model effective : ObjectId := ⟨"cn.qualifier.effective"⟩
            | PART "地" .case
            | VERB "执行" => model execute : ObjectId := ⟨"cn.action.execute"⟩
            | NOUN "法律" .obj => use_term constitutionalSupremacy.nationalLawTerm as statute
      , { description := "办理刑事案件是共同适用场景；分工负责与相互配合、制约不同，不将自己与自己认作相互关系。末分句为目的，不是已经达到的事实。" }
    | PUNCT "。"

end CnLaw.Semantics.Constitution.CriminalCaseCoordination

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«128-CourtNature»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«134-ProcuratorateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«003-StateOrganization»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«140-CriminalCaseCoordination»

namespace CheckArticle140
open CnLaw CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.GeneralPrinciple CriminalCaseCoordination
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

private def sourceChecks : Bool := Id.run do
  let some rows := checkedSites [article140] article140 | return false
  return rows.length == 6 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all (fun row => row.source.provision.article == .ordinary
      (if row.source.provision.edition == "2018-03-11" then 140 else 135))

#guard sourceChecks

private def actualBindings : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,RuleOfLaw.article5,CourtNature.article128,
    ProcuratorateNature.article134,article140]).toOption
  for e in supportedEditions do
    let s0 ← (db.atEdition (article140.key `criminalCoordination) e).toOption
    let h0 ← (query s0 `criminalCoordination.cooperate).toOption
    let marker ← (query s0 `criminalCoordination.purposeLink).toOption
    let link ← marker.cursor.clauseLinkSource.toOption
    let branch ← marker.cursor.parent?
    let duties ← (query s0 `criminalCoordination.duties).toOption
    let [purpose] := link.right | none
    guard (link.marker.id == marker.id && marker.cursor.spelling == "以" &&
      link.linking == .purpose && purpose.id == branch.id &&
      link.left.map Cursor.id == [duties.id] &&
      branch.node.row.grammar.dependency == some .advcl && marker.cursor.modality.isNone)
    let execution ← (query s0 `criminalCoordination.execute).toOption
    let owner ← execution.cursor.parent?
    let [accurate,effective,suffix,head,_] ← owner.children | none
    guard (head.id == execution.id && accurate.spelling == "准确" && effective.spelling == "有效" &&
      [accurate,effective].all (fun c => c.node.row.grammar.dependency == some .advmod) &&
      suffix.spelling == "地" && suffix.node.row.grammar.dependency == some .case)
    guard (h0.cursor.identity == some ⟨"cn.action.cooperate"⟩)
    guard ((query s0 `criminalCoordination.notDeclared).toOption.isNone)
    let s1 ← (db.atEdition (article140.key `criminalCoordination) e).toOption
    let h1 ← (query s1 `criminalCoordination.constrain).toOption
    guard (h1.cursor.identity == some ⟨"cn.action.constrain"⟩)
    guard ((query s1 `criminalCoordination.notDeclared).toOption.isNone)
    let s2 ← (db.atEdition (article140.key `criminalCoordination) e).toOption
    let h2 ← (query s2 `criminalCoordination.police).toOption
    let binding2 ← h2.cursor.binding
    guard (binding2.referent == some (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.public_security_organ"⟩))
    guard ((query s2 `criminalCoordination.notDeclared).toOption.isNone)
  return true

#guard actualBindings == some true
-- Same three actual source participants, separate directed performance.
-- The condition is the actual case scope; classification facts are test
-- witnesses, never proof that a particular real institution was involved.
private def reciprocalControls : Option Bool := do
  let db ← (CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.registryFor [article1,article2,article3,RuleOfLaw.article5,
    CourtNature.article128,ProcuratorateNature.article134,article140]).toOption
  let s ← (db.atEdition (article140.key `criminalCoordination) .amended2018).toOption
  let earlier ← (db.atEdition (article140.key `criminalCoordination) .enacted1982).toOption
  let root ← (query s `criminalCoordination).toOption
  let cooperate ← (query s `criminalCoordination.cooperate).toOption
  let constrain ← (query s `criminalCoordination.constrain).toOption
  let divide ← (query s `criminalCoordination.responsibility).toOption
  let c ← cooperate.cursor.reciprocalDuty.toOption
  let r ← constrain.cursor.reciprocalDuty.toOption
  guard (c.pairs.length == 6 && r.pairs == c.pairs && divide.cursor.reciprocalDuty.toOption.isNone)
  let day : Nat := 20201201
  let event : DatedOccurrenceKey Nat := ⟨⟨"fixture.case"⟩,day⟩
  let actor : ObjectId := ⟨"fixture.court"⟩
  let partner : ObjectId := ⟨"fixture.procuratorate"⟩
  let system : ObjectId := ⟨"cn.classification.state-organ"⟩
  let court : ObjectId := ⟨"prc.people_court"⟩
  let procuratorate : ObjectId := ⟨"prc.people_procuratorate"⟩
  let request : ReciprocalCase := ⟨actor,partner,.category system court,.category system procuratorate⟩
  let keys ← (c.performanceDemands event request).toOption
  let otherAction ← (r.performanceDemands event request).toOption
  let scope ← (c.conditionDemands root event actor).toOption
  let [(_,scopeKey)] := scope.demands | none
  let .qualifiedCondition actualActor handling actualCase qualifiers := scopeKey.role | none
  guard (actualActor == actor && handling.identity == some ⟨"cn.action.handle"⟩ &&
    actualCase.identity == ⟨"cn.category.criminalCase"⟩ &&
    qualifiers.any (fun q => q.member.identity == ⟨"cn.category.criminal"⟩) &&
    keys.forward != keys.reverse && keys.forward != otherAction.forward)
  let reading : CnLaw.LegalModel.ConceptReading := {
    source := s.record.site.source
    methods := [.literal]
    conclusion := "synthetic classification witness"
    scopeNote := "test only" }
  let live := fun who => CnLaw.Objects.RelationClaims.existenceRecord ⟨"fixture.life"⟩ who
    ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let member := fun sys who kind => CnLaw.Objects.RelationClaims.classificationRecord
    ⟨"fixture.membership"⟩ sys who kind ⟨fun (_ : Nat) => true⟩ (.recorded reading.source) true
  let data : CnLaw.Syntax.RelationClaims.EvidenceAt Nat :=
    ⟨day,[⟨CnLaw.Objects.RelationClaims.classificationKey,[reading],[]⟩],
      [live actor,live partner,member system actor court,member system partner procuratorate],fun _ _ => true⟩
  let facts := scope.demands.map fun (_,key) => (key,FactStatus.established)
  let check := fun rows => (c.assess root event request articlePreparedWindows data (facts ++ rows)).toOption.map (·.fulfillment)
  guard (check [(keys.forward,.established),(keys.reverse,.established)] == some .established &&
    check [(keys.forward,.established)] == some .undetermined &&
    check [(keys.reverse,.established)] == some .undetermined &&
    check [(keys.forward,.negated)] == some .negated &&
    check [(keys.forward,.established),(keys.reverse,.negated)] == some .negated &&
    check [(keys.forward,.established),({keys.reverse with instanceId := {event with instant := day+1}},.established)] == some .undetermined &&
    check [(keys.forward,.established),({keys.reverse with instanceId := {event with event := ⟨"fixture.otherCase"⟩}},.established)] == some .undetermined &&
    check [(keys.forward,.established),(otherAction.reverse,.established)] == some .undetermined &&
    check [(keys.forward,.established),({keys.reverse with site := earlier.record.site},.established)] == some .undetermined &&
    check [(keys.forward,.established),({keys.reverse with role := .relation partner ⟨"cn.action.cooperate"⟩ ⟨"fixture.otherActor"⟩},.established)] == some .undetermined &&
    check [(keys.forward,.established),(keys.forward,.negated),(keys.reverse,.established)] == some .undetermined)
  guard ((c.performanceDemands event {request with partner := actor}).toOption.isNone &&
    (c.performanceDemands event {request with partnerClass := .category ⟨"other.system"⟩ procuratorate}).toOption.isNone)
  let noScope ← (c.assess root event request articlePreparedWindows data [(keys.forward,.established),(keys.reverse,.established)]).toOption
  guard (noScope.applicability == .undetermined && noScope.fulfillment == .undetermined)
  let wrongScope ← (c.assess root event request articlePreparedWindows data
    [({scopeKey with role := .qualifiedCondition partner handling actualCase qualifiers},.established),
     (keys.forward,.established),(keys.reverse,.established)]).toOption
  guard (wrongScope.applicability == .undetermined && wrongScope.fulfillment == .undetermined)
  let staleRoot ← (query earlier `criminalCoordination).toOption
  let stalePredicate ← (query earlier `criminalCoordination.cooperate).toOption
  let staleDuty ← stalePredicate.cursor.reciprocalDuty.toOption
  guard ((staleDuty.assess staleRoot event request articlePreparedWindows data []).toOption.isNone &&
    (c.assess root event request articlePreparedWindows {data with instant := day+1} []).toOption.isNone)
  return true

#guard reciprocalControls == some true
end CheckArticle140
CNLAW-END-TESTS -/
