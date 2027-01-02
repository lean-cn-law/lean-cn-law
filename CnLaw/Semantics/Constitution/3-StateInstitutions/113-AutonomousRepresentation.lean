import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.StateInstitution
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article113
  retained_from .enacted1982
  source 113
  where
  | S representation source "1"
    | ADP .adjunction .obl
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "自治区" => use_term divisionOutline.autonomousRegionTerm as regionKind
          | PUNCT "、"
          | NOUN "自治州" .conj => use_term divisionOutline.autonomousPrefectureTerm as prefectureKind
          | PUNCT "、"
          | NOUN "自治县" .conj => use_term divisionOutline.autonomousCountyTerm as countyKind
          | PART "的" .case
        | NOUN "人民代表大会" => use_term powerOrgans.localCongressTerm as congress
      | ADP "中"
    | PUNCT "，"
    | ADP .adjunction .advmod
      | ADP "除"
      | NOUN .obj
        | NOUN .adjunction .nmod
          | S .adjunction .acl
            | VERB "实行" => model regionalImplement := regionalAutonomy.implement
            | NOUN "区域自治" .obj => model regionalSystem := regionalAutonomy.autonomy
            | PART "的" .mark
          | NOUN "民族" => use_term ethnicEquality.communityTerm as autonomousEthnicCommunity
          | PART "的" .case
          , { syntaxRef := some `autonomousCommunity }
        | NOUN "代表" => use_term localElection.localDeputyTerm as autonomousDeputy
      | ADP "外"
      , { description := "除……外……也增加其他民族代表保障，不排除实行区域自治民族的代表。" }
    | PUNCT "，"
    | NOUN .nsubj
      | DET "其他" .det => model complement : ReferentConstraint := (.complementFromSource `autonomousCommunity)
      | S .adjunction .acl
        | VERB "居住" => model reside : ObjectId := ⟨"cn.action.reside"⟩
        | ADP .adjunction .obl
          | ADP "在"
          | NOUN "本行政区域" .obl => model localResidenceScope : ObjectId := ⟨"cn.scope.ownAdministrativeArea"⟩
          | ADP "内" .case
        | PART "的"
      | NOUN "民族" => use_term ethnicEquality.communityTerm as otherEthnic
    | VERB
      | ADV "也" .advmod => model additiveFocus : LexicalModifier := .additiveFocus
      | AUX "应当" .aux => model dutyKind : NKind := .duty
      | VERB "有" => model representation : ObjectId := ⟨"cn.constitution.art113.representation"⟩ => { explanation := "其他民族同有适当代表名额。" }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | ADJ "适当" .amod => model appropriate : CnLaw.Quantitative.QuantityCriterion := (.qualitative .count ⟨"本区域其他民族代表名额","依据具体民族人口和适用法核实"⟩)
          | NOUN "名额" => model deputyQuota : ObjectId := ⟨"cn.election.deputyQuota"⟩
          | PART "的"
        | NOUN "代表" => use_term localElection.localDeputyTerm as otherDeputy
    | PUNCT "。"
  | S standingRepresentation source "2"
    | ADP .adjunction .obl
      | NOUN .obl
        | NOUN .adjunction .nmod
          | NOUN "自治区" => use_term divisionOutline.autonomousRegionTerm as regionKind
          | PUNCT "、"
          | NOUN "自治州" .conj => use_term divisionOutline.autonomousPrefectureTerm as prefectureKind
          | PUNCT "、"
          | NOUN "自治县" .conj => use_term divisionOutline.autonomousCountyTerm as countyKind
          | PART "的"
        | NOUN "人民代表大会常务委员会" => use_term localStanding.localCommitteeTerm as committee
      | ADP "中"
    | VERB
      | AUX "应当" => model dutyKind : NKind := .duty
      | VERB "有" => model officeHolderExists : ScopeQuantifier := .existential
      | S .ccomp
        | NOUN .nsubj
          | NOUN .adjunction .nmod
            | S .adjunction .acl
              | VERB "实行" => model regionalImplement := regionalAutonomy.implement
              | NOUN "区域自治" .obj => model regionalSystem := regionalAutonomy.autonomy
              | PART "的" .mark
            | NOUN "民族" => use_term ethnicEquality.communityTerm as autonomousEthnicCommunity
            | PART "的" .case
          | NOUN "公民" => use_term protectListedOwnership.citizenTerm as citizen
        | VERB "担任" => model hold : ObjectId := ⟨"cn.constitution.art113.holdOffice"⟩ => { explanation := "实际担任须核实。" }
        | NOUN .obj .any
          | NOUN "主任" => model director : ObjectId := ⟨"cn.constitution.art113.director"⟩
          | CCONJ "或者"
          | NOUN "副主任" .conj => model deputy : ObjectId := ⟨"cn.constitution.art113.deputy"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.StateInstitution

/- CNLAW-EMBEDDED-TESTS
-- @audit-tag autonomous-local-article-sources
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«113-AutonomousRepresentation»
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
open CnLaw CnLaw.Syntax.Static CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.StateInstitution
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
#guard (checkedSites [article113] article113).any fun rows => rows.length == 12 &&
  (rows.map (·.source.provision.edition)).eraseDups.length == 6
private def sourceFocus113 (e : Edition) : Option Bool := do
  let db ← (registryFor [article113]).toOption
  let selected ← (db.atEdition (article113.key `representation) e).toOption
  let expected ← (query selected `representation.additiveFocus).toOption
  let act ← (query selected `representation.representation).toOption
  let host ← expected.cursor.parent?
  let frame ← (act.cursor.predicateContentFor none).toOption
  let [marker] ← frame.lexicalModifiers.toOption | none
  guard (marker.marker.id == expected.id && marker.host.id == host.id &&
    marker.meaning == .lexicalModifier .additiveFocus && expected.cursor.spelling == "也" &&
    expected.cursor.modality.isNone && expected.cursor.objectReference.toOption.isNone)
  let root ← host.parent?
  let [location] := frame.obliques | none
  let (locative,_) ← location.adposition .obl
  let [addition] := (root.children.getD []).filter (fun c =>
    c.node.row.grammar.adjunction && c.node.row.grammar.dependency == some .advmod) | none
  let [opening,body,closing] ← addition.children | none
  guard (locative.spelling == "中" && location.id != addition.id &&
    opening.spelling == "除" && closing.spelling == "外" &&
    body.node.row.grammar.dependency == some .obj &&
    addition.node.row.use == .premise &&
    frame.roleNodes.any (·.id == addition.id) &&
    !(frame.obliques.any (·.id == addition.id)))
  return true
#guard supportedEditions.all fun e => sourceFocus113 e == some true
private def officeExistence113 (e : Edition) : Option Bool := do
  let db ← (registryFor [article113]).toOption
  let selected ← (db.atEdition (article113.key `standingRepresentation) e).toOption
  let marker ← (query selected `standingRepresentation.officeHolderExists).toOption
  let hold ← (query selected `standingRepresentation.hold).toOption
  let citizen ← (query selected `standingRepresentation.citizen).toOption
  let duty ← (query selected `standingRepresentation.dutyKind).toOption
  let existence ← marker.cursor.existentialComplement.toOption
  let [content] := existence.content | none
  let subject ← content.subject
  let object ← content.object
  let [director,deputy] ← object.nominalSelections.toOption | none
  guard (existence.marker.id == marker.id && marker.cursor.spelling == "有" &&
    marker.cursor.modality.isNone && content.predicate.id == hold.id &&
    subject.node.start ≤ citizen.id && citizen.id ≤ subject.id &&
    subject.id != existence.scope.id &&
    existence.modality.map Cursor.id == some duty.id && duty.cursor.modality == some .duty &&
    director.head.spelling == "主任" && deputy.head.spelling == "副主任" &&
    object.node.row.group == some .any && hold.cursor.existentialComplement.toOption.isNone)
  let other ← (db.atEdition (article113.key `representation) e).toOption
  let possess ← (query other `representation.representation).toOption
  return possess.cursor.existentialComplement.toOption.isNone
#guard supportedEditions.all fun e => officeExistence113 e == some true
-- Residence is a local qualifier of the community, not a verified
-- holder/representative or an independent legal entitlement.
private def residenceSource113 (e : Edition) : Option Bool := do
  let db ← (registryFor [article113]).toOption
  let s ← (db.atEdition (article113.key `representation) e).toOption
  let residence ← (query s `representation.reside).toOption
  let community ← (query s `representation.otherEthnic).toOption
  let area ← (query s `representation.localResidenceScope).toOption
  let scope ← residence.cursor.parent?
  let noun ← scope.parent?
  let oblique ← area.cursor.parent?
  let (opening,body) ← oblique.adposition .obl
  let some [first,member,closing] := oblique.children | none
  return scope.node.row.grammar.dependency == some .acl &&
    (noun.children.getD []).any (·.id == community.id) &&
    (scope.children.getD []).any (fun c => c.id == oblique.id &&
      c.spelling == "在本行政区域内" && c.node.row.grammar.dependency == some .obl) &&
    opening.id == first.id && body.id == member.id && body.id == area.id &&
    opening.spelling == "在" && body.spelling == "本行政区域" &&
    body.node.row.grammar.dependency == some .obl && closing.spelling == "内" &&
    closing.node.row.grammar.dependency == some .case &&
    area.cursor.objectId.toOption == some ⟨"cn.scope.ownAdministrativeArea"⟩ &&
    area.cursor.modality.isNone && area.id != community.id &&
    residence.cursor.actionIdentity.toOption == some ⟨"cn.action.reside"⟩ &&
    residence.cursor.modality.isNone && residence.id != community.id
#guard supportedEditions.all fun e => residenceSource113 e == some true
-- The actual representative quota and its qualitative criterion
-- are separate from any concrete number or membership finding.
private def quotaSource113 (e : Edition) : Option Bool := do
  let db ← (registryFor [article113]).toOption
  let s ← (db.atEdition (article113.key `representation) e).toOption
  let quota ← (query s `representation.deputyQuota).toOption
  let standard ← (query s `representation.appropriate).toOption
  let deputy ← (query s `representation.otherDeputy).toOption
  let action ← (query s `representation.representation).toOption
  let qualifier ← quota.cursor.parent?
  let frame ← (action.cursor.predicateContentFor none).toOption
  let obj ← frame.object
  let some (.quantity (.qualitative .count _)) := standard.cursor.binding.bind (·.meaning) | none
  return quota.cursor.objectId.toOption == some ⟨"cn.election.deputyQuota"⟩ &&
    standard.cursor.objectId.toOption.isNone && quota.id != deputy.id &&
    qualifier.node.row.grammar.dependency == some .nmod &&
    (qualifier.children.getD []).any (fun c => c.id == standard.id && c.node.row.grammar.dependency == some .amod) &&
    obj.node.start ≤ quota.id && quota.id ≤ obj.id &&
    quota.cursor.modality.isNone && standard.cursor.modality.isNone
#guard supportedEditions.all fun e => quotaSource113 e == some true
-- A source-authentic base class, residence and autonomy are independent
-- observed premises. A qualified source's complement is not distinct identity.
private def complementSource113 (e : Edition) : Option Bool := do
  let db ← (registryFor [article113,EthnicRelations.article4]).toOption
  let key := article113.key `representation
  let s ← (db.atEdition key e).toOption
  let action ← (query s `representation.representation).toOption
  let marker ← (query s `representation.complement).toOption
  let included ← (query s `representation.otherEthnic).toOption
  let excluded ← (query s `representation.autonomousEthnicCommunity).toOption
  let residence ← (query s `representation.reside).toOption
  let autonomy ← (query s `representation.regionalImplement).toOption
  let area ← (query s `representation.localResidenceScope).toOption
  let oblique ← area.cursor.parent?
  let (opening,body) ← oblique.adposition .obl
  let frame ← (action.cursor.predicateContentFor none).toOption
  let person : CnLaw.Objects.ObjectId := ⟨"fixture.community"⟩
  let d ← (frame.qualifiedClassComplement (1 : Nat) person).toOption
  let [localKey] := d.included | none
  let [excludedKey] := d.excluded | none
  let .qualifiedMembership actual base [] := d.base.role | none
  let .nominalPredicateCondition p localOwner .acl localClause _ := localKey.role | none
  let .nominalPredicateCondition q excludedOwner .acl excludedClause _ := excludedKey.role | none
  let [localOblique] := localClause.obliques | none
  let [localArea] := localOblique.members | none
  guard (localOblique.occurrence == oblique.id && localOblique.adposition == some opening.id &&
    localArea.occurrence == area.id && body.id == area.id &&
    localArea.identity == .object ⟨"cn.scope.ownAdministrativeArea"⟩ && excludedClause.obliques.isEmpty)
  guard (marker.cursor.spelling == "其他" && marker.cursor.objectReference.toOption.isNone &&
    base.occurrence == included.id && localOwner.occurrence == included.id &&
    excludedOwner.occurrence == excluded.id && .object base.identity == excludedOwner.identity &&
    localClause.predicate.occurrence == residence.id &&
    excludedClause.predicate.occurrence == autonomy.id &&
    actual == person && p == person && q == person)
  let statuses : List CnLaw.Organization.FactStatus := [.established,.negated,.undetermined]
  for b in statuses do
    for r in statuses do
      for a in statuses do
        let facts := [(d.base,b),(localKey,r),(excludedKey,a)]
        guard (d.evaluate facts == b.and (r.and (b.and a).not))
  guard (d.evaluate [(d.base,.established),(localKey,.established)] == .undetermined &&
    d.evaluate [(d.base,.established),(localKey,.established),
      ({excludedKey with instanceId := 2},.negated)] == .undetermined &&
    d.evaluate [(d.base,.established),(localKey,.established),
      (excludedKey,.established),(excludedKey,.negated)] == .undetermined)
  let endpoint ← (s.syntaxEndpoint `autonomousCommunity).toOption
  -- Even identical source text is insufficient when the anchor is moved
  -- from the actual qualified nominal to a different source node.
  for wrong in [residence.id, included.id] do
    let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
      if i == endpoint.id then {row with grammar.details.syntaxRefs := []}
      else if i == wrong then {row with grammar.details.syntaxRefs := [`autonomousCommunity]}
      else row
    let tree ← certify rows
    guard (tree.index.text == s.record.tree.index.text)
    let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
      if id == key && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record id epoch
    let changed : Registry Edition := {db with record := override}
    let bad ← (changed.atEdition key e).toOption
    let badAction ← (query bad `representation.representation).toOption
    let badFrame ← (badAction.cursor.predicateContentFor none).toOption
    guard (badFrame.qualifiedClassComplement (1 : Nat) person).toOption.isNone
  -- A same-text role mutation cannot turn the area's nominal oblique
  -- into an object of residence or provide alternative scope evidence.
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == area.id then {row with grammar.dependency := some .obj} else row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let override (id : ProvisionId) (epoch : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && epoch == e then .ok ⟨s.record.site,tree⟩ else db.record id epoch
  let changed : Registry Edition := {db with record := override}
  let bad ← (changed.atEdition key e).toOption
  let badAction ← (query bad `representation.representation).toOption
  let badFrame ← (badAction.cursor.predicateContentFor none).toOption
  guard (badFrame.qualifiedClassComplement (1 : Nat) person).toOption.isNone
  let missing ← (registryFor [article113]).toOption
  let without ← (missing.atEdition key e).toOption
  let missingAction ← (query without `representation.representation).toOption
  let missingFrame ← (missingAction.cursor.predicateContentFor none).toOption
  return (missingFrame.qualifiedClassComplement (1 : Nat) person).toOption.isNone
#guard supportedEditions.all fun e => complementSource113 e == some true
CNLAW-END-TESTS -/
