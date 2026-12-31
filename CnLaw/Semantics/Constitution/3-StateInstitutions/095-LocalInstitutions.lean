import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions
/-! # 地方机关的设立与法律保留 -/
namespace CnLaw.Semantics.Constitution.LocalInstitutions
open CnLaw CnLaw.Syntax CnLaw.Organization CnLaw.Objects CnLaw.LegalModel

formalized_article article95
  retained_from .enacted1982
  source 95
  where
  | S ordinaryLocal source "1"
    | NOUN .nsubj
      | NOUN "省" => model province := divisionOutline.kindProvince
      | PUNCT "、"
      | NOUN "直辖市" .conj =>
          use_term divisionOutline.municipalityTerm as municipality
      | PUNCT "、"
      | NOUN "县" .conj => model county := divisionOutline.kindCounty
      | PUNCT "、"
      | NOUN "市" .conj =>
          model city := divisionOutline.kindCity =>
            { explanation := "仅指本处未加限定的市，不推定设区情况或行政级别。" }
      | PUNCT "、"
      | NOUN "市辖区" .conj =>
          model district := cityDivision.district =>
            { explanation := "市辖的区，承接第三十条市分为区的区类。" }
      | PUNCT "、"
      | NOUN "乡" .conj => model township := divisionOutline.kindTownship
      | PUNCT "、"
      | NOUN "民族乡" .conj =>
          use_term divisionOutline.ethnicTownshipTerm as ethnicTownship =>
            { explanation := "列在本组，不作为自治县。" }
      | PUNCT "、"
      | NOUN "镇" .conj => model town := divisionOutline.kindTown
    | VERB as establishment
      | VERB "设立" export_term establishLocalTerm =>
          model establish : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩ =>
            { explanation := "规定当地设立机关，不证明某地已经完成设立。" }
      | NOUN .obj
        | NOUN "人民代表大会" =>
            model congress := powerOrgans.localCongress =>
              { explanation := "本地的人大，不指全国人大。" }
        | CCONJ "和"
        | NOUN "人民政府" .conj export_term governmentTerm =>
            model government := autonomousComposition.government =>
              { explanation := "与人大并列的政府类别，不把自治地方的限定移入。" }
    | PUNCT "。"

  | S localOrganization source "2"
    | NOUN .nsubj
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN "地方各级人民代表大会" =>
              use_term powerOrgans.localCongressTerm as congress =>
                { explanation := "地方各级的人大，取机关类别核对组织规定。" }
          | CCONJ "和"
          | NOUN "地方各级人民政府" .conj export_term localGovernmentTerm =>
              model government := ordinaryLocal.government =>
                { explanation := "地方各级政府，与前项共同受组织规则约束。" }
        | PART "的" .case, { explanation := "组织同时归属于两类机关。" }
      | NOUN "组织" =>
          model structureOf := reservation.organization =>
            { explanation := "机关的组织事项，不是某一组织实体，也未写工作程序。" }
    | VERB as reservationFrame
      | ADP .adjunction .obl
        | ADP "由", { explanation := "限定规范形式。", value := .term localOrganization.statute }
        | NOUN "法律" .obl =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "第五条所指法律。" }
      | VERB "规定" =>
          model prescribe := CnLaw.Semantics.Constitution.CongressLegislativeReservation.reservation.prescribe =>
            { explanation := "复用第七十八条的规定行为，不带入全国人大的组织范围。" }
    | PUNCT "。"

  | S autonomousLocal source "3"
    | NOUN .nsubj
      | NOUN "自治区" =>
          use_term divisionOutline.autonomousRegionTerm as autonomousRegion
      | PUNCT "、"
      | NOUN "自治州" .conj =>
          use_term divisionOutline.autonomousPrefectureTerm as autonomousPrefecture
      | PUNCT "、"
      | NOUN "自治县" .conj =>
          use_term divisionOutline.autonomousCountyTerm as autonomousCounty
    | VERB as establishment
      | VERB "设立" =>
          use_term ordinaryLocal.establishLocalTerm as establish =>
            { explanation := "自治机关的设立，与一般地方机关的设立分开核对。" }
      | NOUN "自治机关" .obj =>
          use_term regionalAutonomy.autonomousOrganTerm as organ =>
              { explanation := "自治机关的具体组成另见第一百一十二条。" }
    | PUNCT "。"

  | S autonomyReservation source "3"
    | NOUN
      | NOUN .adjunction
        | NOUN "自治机关" =>
            use_term regionalAutonomy.autonomousOrganTerm as organ =>
                { explanation := "承接本款前句的自治机关。" }
        | PART "的", { explanation := "同时限定组织与工作。", value := .term autonomyReservation.organ }
      | NOUN as subjects
        | NOUN "组织" => model structureOf := localOrganization.structureOf => { explanation := "机关组织。" }
        | CCONJ "和"
        | NOUN "工作" .conj =>
            model work : ObjectId := ⟨"cn.subject.autonomousOrgan.work"⟩ =>
              { explanation := "本款还包括工作，不限于工作程序。" }
    | VERB
      | ADP .adjunction
        | ADP "根据", { explanation := "制定法律所依的基本原则。", value := .term autonomyReservation.principles }
        | NOUN
          | VERB .adjunction
            | NOUN
              | NOUN "宪法" =>
                  use_term constitutionalSupremacy.constitutionTerm as constitution =>
                    { explanation := "宪法中的两节，不是其他法律的同号章节。" }
              | NUM "第三章" =>
                  model chapter : Nat := 3 => { explanation := "两节共属第三章。" }
              | NOUN as sections
                | NOUN "第五节" =>
                    model localSection : Nat := 5 => { explanation := "地方人大和政府。" }
                | PUNCT "、"
                | NOUN "第六节" .conj =>
                    model autonomySection : Nat := 6 => { explanation := "民族自治地方的自治机关。" }
            | VERB "规定" =>
                model specify := localOrganization.prescribe =>
                  { explanation := "本处是两节规定原则，主句是法律规定组织与工作。" }
            | PART "的", { explanation := "把原则限定于上述两节。", value := .term autonomyReservation.sections }
          | ADJ "基本" .amod =>
              model basic : ObjectId := ⟨"property.basic"⟩ => { explanation := "限定所据的原则。" }
          | NOUN "原则" =>
              model principles : ObjectId := ⟨"cn.subject.constitutionalPrinciples"⟩ =>
                { explanation := "指两节规定的基本原则，不能把每一规定都视为基本原则。" }
      | ADP .adjunction
        | ADP "由", { explanation := "法律是作出规定的规范形式。", value := .term autonomyReservation.statute }
        | NOUN "法律" =>
            use_term constitutionalSupremacy.nationalLawTerm as statute =>
              { explanation := "组织和工作都由法律规定。" }
      | VERB "规定" => model prescribe := localOrganization.prescribe
    | PUNCT "。"

end CnLaw.Semantics.Constitution.LocalInstitutions

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«078-CongressLegislativeReservation»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«095-LocalInstitutions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«112-AutonomousOrganComposition»
import CnLaw.Semantics.Constitution.Tests.Semantics.InstitutionEvidence
import CnLawNational.N.Constitution.S001.Part002
import CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus

open CnLaw.Semantics.Constitution.Tests.Sources

namespace VerifiedScope95
open CnLaw CnLaw.Organization CnLaw.Objects CnLaw.Syntax CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution CnLaw.Semantics.Constitution.Tests
open InstitutionEvidence LocalInstitutions
private def inputs := [
  Preamble.Paragraph13.preamble,
  GeneralPrinciple.article1,
  GeneralPrinciple.article2,
  EthnicRelations.article4,
  RuleOfLaw.article5,
  GeneralPrinciple.article30,
  CongressLegislativeReservation.article78,
  LocalInstitutions.article95,
  StateInstitution.article112]
private def registry := (HistoricalCorpus.registryFor inputs).toOption
open CnLawNational.N.Constitution.S001

-- Article 95 cites Article 5, which in turn cites the first constitutional
-- identity declaration in the Preamble. The intermediate export is not a
-- substitute for its missing defining source.
#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let selected ← (db.atEdition (article95.key `autonomyReservation) e).toOption
  let cited ← loc selected `autonomyReservation.constitution
  let [.exported written] := cited.node.row.grammar.references | none
  let intermediate ← (cited.resolve written).toOption
  guard (intermediate.targetKey == RuleOfLaw.article5.key `constitutionalSupremacy)
  let [.exported original] := intermediate.origin.node.row.grammar.references | none
  let first ← (intermediate.origin.resolve original).toOption
  guard (first.targetKey == Preamble.Paragraph13.preamble.key `constitutionStatus &&
    first.target.edition == e && intermediate.target.edition == e &&
    idAt cited == some ⟨"cn.constitution.art5.constitution"⟩)
  let absent ← (HistoricalCorpus.registryFor inputs.tail).toOption
  let source ← (absent.atEdition (article95.key `autonomyReservation) e).toOption
  let missing ← loc source `autonomyReservation.constitution
  return idAt missing == none).getD false
#guard Id.run do
  let some rows := CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus.checkedSites [article95] article95 | return false
  let quotes := (i_205.rules ++ i_206.rules ++ i_207.rules).map (·.quote)
  return rows.length == 24 && (rows.map (·.source.provision.edition)).eraseDups.length == 6 &&
    rows.all fun r =>
      let same := rows.filter fun x => x.source.provision.edition == r.source.provision.edition
      ["1", "2", "3"].map (fun p => String.join ((same.filter
        fun x => x.source.provision.paragraph == p).map fun x => x.source.quotation)) == quotes


private def congress : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_congress"⟩
private def government : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩
private def autonomous : ObjectRef := .category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩

private def establishmentAt (e : Edition) (key : Lean.Name) := do
  let db ← registry
  let s ← (db.atEdition (article95.key key) e).toOption
  let root ← loc s key
  let action ← loc s (key ++ `establish)
  let vp ← loc s (key ++ `establishment)
  guard ((← action.parent?).id == vp.id && (← vp.parent?).id == root.id && (vp.role .nsubj).isNone)
  let subject ← root.role .nsubj
  let object ← vp.role .obj
  let bodies ← (pieces object).mapM refAt
  let division ← (db.atEdition (GeneralPrinciple.article30.key `divisionOutline) e).toOption
  let system ← idAt (← loc division `divisionOutline.system)
  let areas ← (pieces subject).mapM (categoryAt system)
  return (system,areas,bodies,← idAt action,s.record.site.source)

private def requiredAt (e : Edition) (key : Lean.Name) (system area : ObjectId) (body : ObjectRef) :=
  (establishmentAt e key).any fun (sys,areas,bodies,_,_) =>
    sys == system && areas.contains area && bodies.contains body

private def ordinaryAreas := ((establishmentAt .amended2018 `ordinaryLocal).map (·.2.1)).getD []
private def autonomousAreas95 := ((establishmentAt .amended2018 `autonomousLocal).map (·.2.1)).getD []
private def ordinaryBodies := ((establishmentAt .amended2018 `ordinaryLocal).map (·.2.2.1)).getD []
private def ordinaryRequired := requiredAt .amended2018 `ordinaryLocal
private def autonomousRequired := requiredAt .amended2018 `autonomousLocal

private def establishedAt (facts : RelationClaims.EvidenceAt CnLaw.TemporalValidity.Day)
    (system area : ObjectId) (body : ObjectRef) (place : ObjectId) : Option Bool := do
  guard (ordinaryRequired system area body)

  let (_,_,_,action,source) ← establishmentAt .amended2018 `ordinaryLocal
  guard ((← facts.reading? action).source == source)
  let .category scheme kind := body | none
  let roles : List (ObjectId × ObjectId) := [(⟨"role.place"⟩,place),(⟨"role.areaKind"⟩,area),
    (⟨"role.organSystem"⟩,scheme),(⟨"role.organKind"⟩,kind)]
  TemporalObjectRelation.uniqueAttributeAtFor facts.records roles facts.readingApplies action facts.instant

private def reserved (body : ObjectRef) (matter form : ObjectId) : Bool := (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article95.key `localOrganization) .amended2018).toOption
  let subject ← (← loc s `localOrganization).role .nsubj
  let owners ← (← subject.role .nmod).projectedGroup
  let frame ← loc s `localOrganization.reservationFrame
  let (_,law) ← (← frame.role .obl).adposition .obl
  guard ((← (← loc s `localOrganization.prescribe).parent?).id == frame.id)
  return idAt subject == some matter && owners.members.any (fun m => refAt m == some body) &&
    idAt law == some form).getD false

private def bases (e : Edition) (body : ObjectRef) (form : ObjectId) :
    Option (List ObjectId × List (ObjectId × Nat × Nat × ObjectId × ObjectId × ObjectId) × ObjectId) := do
  let db ← registry
  let s ← (db.atEdition (article95.key `autonomyReservation) e).toOption
  let action ← loc s `autonomyReservation.prescribe
  let vp ← action.parent?
  let [basis,formPhrase,_] ← vp.children | none
  let [_,formNoun] ← formPhrase.children | none
  let principle ← loc s `autonomyReservation.principles
  let basic ← loc s `autonomyReservation.basic
  guard (formNoun.id == (← loc s `autonomyReservation.statute).id &&
    (← basic.parent?).id == (← principle.parent?).id &&
    basis.node.start ≤ principle.id && principle.id < basis.id)
  guard (refAt (← loc s `autonomyReservation.organ) == some body &&
    idAt (← loc s `autonomyReservation.statute) == some form &&
    idAt (← loc s `autonomyReservation.constitution) == some ⟨"cn.constitution.art5.constitution"⟩)
  let matters ← (pieces (← loc s `autonomyReservation.subjects)).mapM idAt
  let chapter ← loc s `autonomyReservation.chapter
  let some (.quantityMagnitude number) := (← chapter.binding).meaning | none
  let parts ← loc s `autonomyReservation.sections
  guard ((← parts.parent?).id == (← chapter.parent?).id)
  let pairs ← (pieces parts).mapM fun (part : Cursor s) => do
    let some (.quantityMagnitude n) := (← part.binding).meaning | none
    let constitution ← idAt (← loc s `autonomyReservation.constitution)
    let specify ← idAt (← loc s `autonomyReservation.specify)
    return (constitution,number,n,specify,← idAt basic,← idAt principle)
  return (matters,pairs,← idAt action)

#guard [CnLaw.Semantics.Constitution.Edition.enacted1982,.amended1988,.amended1993,
  .amended1999,.amended2004,.amended2018].all fun edition =>
    ordinaryAreas.all (fun area =>
      [congress,government].all (fun body =>
        requiredAt edition `ordinaryLocal (⟨"cn.classification.administrative-division"⟩ : ObjectId) area body)) &&
    autonomousAreas95.all (fun area =>
      requiredAt edition `autonomousLocal (⟨"cn.classification.administrative-division"⟩ : ObjectId) area autonomous &&
      !requiredAt edition `ordinaryLocal (⟨"cn.classification.administrative-division"⟩ : ObjectId) area congress)

#guard ordinaryAreas == [(⟨"cn.category.administrative-division.province"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId),
  (⟨"cn.category.administrative-division.county"⟩ : ObjectId), (⟨"cn.category.administrative-division.city"⟩ : ObjectId), (⟨"cn.category.administrative-division.municipal-district"⟩ : ObjectId),
  (⟨"cn.category.administrative-division.township"⟩ : ObjectId), (⟨"cn.category.administrative-division.ethnic-township"⟩ : ObjectId), (⟨"cn.category.administrative-division.town"⟩ : ObjectId)]
#guard
  let system := (⟨"cn.classification.administrative-division"⟩ : ObjectId)
  let other := autonomousRequired system
  ordinaryAreas.all (fun area =>
    ordinaryRequired system area congress &&
    ordinaryRequired system area (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.local_people_government"⟩) &&
    !other area autonomous) &&
  !ordinaryRequired system (⟨"cn.category.administrative-division.city"⟩ : ObjectId) (.category system ⟨"prc.local_people_congress"⟩) &&
  !ordinaryRequired ⟨"other.system"⟩ (⟨"cn.category.administrative-division.city"⟩ : ObjectId) congress &&
  autonomousAreas95 == [(⟨"cn.category.administrative-division.autonomous-region"⟩ : ObjectId),
    (⟨"cn.category.administrative-division.autonomous-prefecture"⟩ : ObjectId), (⟨"cn.category.administrative-division.autonomous-county"⟩ : ObjectId)] &&
  autonomousAreas95.all (fun area => other area (.category ⟨"cn.classification.state-organ"⟩ ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    !other area (.category system ⟨"prc.ethnic_autonomous_area.autonomy_organ"⟩) &&
    !other area congress) && ((establishmentAt .amended2018 `autonomousLocal).map (·.2.2.2.1)) == some ⟨"cn.action.establishLocalOrgan"⟩

#guard Id.run do
  let some (_,_,_,_,source) := establishmentAt .amended2018 `ordinaryLocal | return false
  let place : ObjectId := ⟨"fixture.locality"⟩
  let roles : List (ObjectId × ObjectId) := [(⟨"role.place"⟩, place),
    (⟨"role.areaKind"⟩, (⟨"cn.category.administrative-division.city"⟩ : ObjectId)), (⟨"role.organSystem"⟩, ⟨"cn.classification.state-organ"⟩), (⟨"role.organKind"⟩, ⟨"prc.local_people_congress"⟩)]
  let reading : LegalModel.ConceptReading := { source, methods := [.literal], conclusion := "设立", scopeNote := "限该地区类别" }
  let act : ObjectId := ⟨"cn.action.establishLocalOrgan"⟩
  let row : CnLaw.Objects.RelationClaims.DatedClaim Nat CnLaw.LawSource.SourceText :=
    ⟨fun role => roles.lookup role,
      ⟨place, [], [⟨place, act, true, ⟨fun d => d == 20201201⟩, .recorded reading.source⟩]⟩⟩
  let query := fun day => establishedAt
    ⟨day, [⟨act, [reading], []⟩], [row], fun _ _ => true⟩ (⟨"cn.classification.administrative-division"⟩ : ObjectId)
  return query 20201201 (⟨"cn.category.administrative-division.city"⟩ : ObjectId) congress place == some true &&
    query 20201202 (⟨"cn.category.administrative-division.city"⟩ : ObjectId) congress place == none &&
    query 20201201 (⟨"cn.category.administrative-division.municipality"⟩ : ObjectId) congress place == none &&
    query 20201201 (⟨"cn.category.administrative-division.city"⟩ : ObjectId) government place == none &&
    query 20201201 (⟨"cn.category.administrative-division.city"⟩ : ObjectId) congress ⟨"fixture.other"⟩ == none

#guard HistoricalCorpus.supportedEditions.all fun e =>
  let form := (⟨"cn.constitution.art5.nationalLaw"⟩ : ObjectId)
  let query := reserved
  let org := (⟨"cn.constitution.art78.organization"⟩ : ObjectId)
  let body := autonomous
  let work := (⟨"cn.subject.autonomousOrgan.work"⟩ : ObjectId)

  (bases e body form).any fun (subjects,sections,prescribe) =>
    let check := fun subject (evidence : ObjectId → ObjectId → ObjectRef → ObjectId →
        ObjectId × Nat × Nat × ObjectId × ObjectId × ObjectId → FactStatus) =>
      if !subjects.contains subject then FactStatus.undetermined else
        FactStatus.all (sections.map (evidence ⟨"fixture.provision"⟩ prescribe body subject))
    ordinaryBodies.all (fun b => query b org form && !query b work form) &&
      !query congress org (⟨"cn.constitution.art5.constitution"⟩ : ObjectId) && sections.map (fun x => (x.2.1,x.2.2.1)) == [(3,5),(3,6)] &&
      subjects == [org,work] && [org,work].all fun subject =>
        check subject (fun _ _ _ _ _ => .established) == .established &&
        check subject (fun _ _ _ _ b => if b.2.2.1 == 5 then .established else .undetermined) == .undetermined &&
        check subject (fun _ _ _ _ b => if b.2.2.1 == 6 then .established else .negated) == .negated

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let a ← (db.atEdition (article95.key `autonomyReservation) e).toOption
  let b ← (db.atEdition (article95.key `localOrganization) e).toOption
  let cited ← loc a `autonomyReservation.prescribe
  let origin ← loc b `localOrganization.prescribe
  let [.alias localName name .unchanged] := cited.node.row.grammar.references | none
  guard (localName == `autonomyReservation.prescribe && name == `localOrganization.prescribe && a.record.site.source.provision.paragraph == "3" &&
    b.record.site.source.provision.paragraph == "2" && a.ref == b.ref &&
    (select db (article95.key `localOrganization) (.unique e { a.ref with key := "missing" })).toOption.isNone)
  return cited.node.children.isEmpty && origin.node.children.isEmpty && idAt cited == idAt origin &&
    idAt origin == some ⟨"cn.constitution.art78.prescribe"⟩) == some true

#guard HistoricalCorpus.supportedEditions.all fun e => (show Option Bool from do
  let db ← registry
  let s ← (db.atEdition (article95.key `autonomousLocal) e).toOption
  let v ← loc s `autonomousLocal.establish
  let vp ← loc s `autonomousLocal.establishment
  let [.exported n] := v.node.row.grammar.references | none
  let link ← (v.resolve n).toOption
  let p ← v.predication.toOption
  let division ← (db.atEdition (GeneralPrinciple.article30.key `divisionOutline) e).toOption
  let system ← idAt (← loc division `divisionOutline.system)
  let areas ← (pieces p.subject).mapM (categoryAt system)
  return p.predicate.id == v.id && (← v.parent?).id == vp.id && p.object.id == (← vp.role .obj).id &&
    (vp.role .nsubj).isNone && areas == autonomousAreas95 && (pieces p.subject).all (fun member => (idAt member).isNone) &&
    link.target.record.site.source.provision.paragraph == "1" && link.target.edition == e &&
    idAt link.origin == some ⟨"cn.action.establishLocalOrgan"⟩ && refAt p.object == some autonomous) == some true

end VerifiedScope95
CNLAW-END-TESTS -/
