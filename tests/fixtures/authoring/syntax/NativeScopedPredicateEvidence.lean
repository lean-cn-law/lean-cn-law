import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification

/-! A common source fixture for scoped predicate alternatives and nested nominal qualification evidence. -/

namespace NestedNominalEvidence
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "nested-nominal-evidence" titled "Nested nominal evidence" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S repeated source 1 "1"
    | NOUN "Agency" .nsubj => model actor : ObjectId := ⟨"fixture.nested.agency"⟩ => { explanation := "Synthetic source fixture." }
    | VERB model duty : NKind := .duty
      | VERB
        | VERB " grants " => model firstVerb : ObjectId := ⟨"fixture.nested.grant"⟩ => { explanation := "Synthetic source fixture." }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN
              | ADJ "regional " .amod => model region : ObjectId := ⟨"fixture.nested.region"⟩ => { explanation := "Synthetic source fixture." }
              | NOUN "owners" => model owners : ObjectId := ⟨"fixture.nested.owner"⟩ => { explanation := "Synthetic source fixture." }
            | PART "' " .case, { explanation := "Actual marked separator in the fixture." }
            , { description := "Fixture sharing boundary.", adjunctDistribution := .distributive }
          | NOUN "licenses" => model first : ObjectId := ⟨"fixture.nested.license"⟩ => { explanation := "Synthetic source fixture." }
          | CCONJ " or ", { explanation := "Actual marked separator in the fixture." }
          | NOUN "permits" .conj => model second : ObjectId := repeated.first => { explanation := "Synthetic source fixture." }
      | PUNCT ";"
      | VERB .conj
        | VERB " grants " => model secondVerb : ObjectId := repeated.firstVerb => { explanation := "Synthetic source fixture." }
        | NOUN .obj
          | NOUN .adjunction .nmod
            | NOUN
              | ADJ "regional " .amod => model secondRegion : ObjectId := repeated.region => { explanation := "Synthetic source fixture." }
              | NOUN "owners" => model secondOwners : ObjectId := repeated.owners => { explanation := "Synthetic source fixture." }
            | PART "' " .case, { explanation := "Actual marked separator in the fixture." }
          | NOUN "licenses" => model third : ObjectId := repeated.first => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S collective source 1 "2"
    | NOUN "Agency" .nsubj => model actor : ObjectId := repeated.actor => { explanation := "Synthetic source fixture." }
    | VERB model duty : NKind := .duty
      | VERB " grants " => model grant : ObjectId := repeated.firstVerb => { explanation := "Synthetic source fixture." }
      | NOUN .obj
        | NOUN .adjunction .nmod
          | NOUN "owners" => model owners : ObjectId := repeated.owners => { explanation := "Synthetic source fixture." }
          | PART "' " .case, { explanation := "Actual marked separator in the fixture." }
          , { description := "Fixture sharing boundary.", adjunctDistribution := .collective }
        | NOUN "licenses" => model first : ObjectId := repeated.first => { explanation := "Synthetic source fixture." }
        | CCONJ " or ", { explanation := "Actual marked separator in the fixture." }
        | NOUN "permits" .conj => model second : ObjectId := repeated.first => { explanation := "Synthetic source fixture." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `repeated then some ("1","Agency grants regional owners' licenses or permits; grants regional owners' licenses.")
    else if id == fixture.key `collective then some ("2","Agency grants owners' licenses or permits.") else none
  return ⟨id,⟨"fixture","nested-nominal-digest",1,[← p.toNat?]⟩,.paragraph p,LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption
private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `repeated) e).toOption
  let get := fun name => (query s name).toOption.map Hit.cursor
  let v1 ← get `repeated.firstVerb
  let v2 ← get `repeated.secondVerb
  let a ← get `repeated.first
  let b ← get `repeated.second
  let c ← get `repeated.third
  let owner ← get `repeated.owners
  let region ← get `repeated.region
  let owner2 ← get `repeated.secondOwners
  let region2 ← get `repeated.secondRegion
  let [k1,k2] ← ((← v1.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let [k3] ← ((← v2.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let .participation p1 := k1.role | none
  let .participation p2 := k2.role | none
  let .participation p3 := k3.role | none
  let [x1,y1] := p1.nominalQualifications | none
  let [x2,y2] := p2.nominalQualifications | none
  let [x3,y3] := p3.nominalQualifications | none
  guard (p1.target.identity == p2.target.identity && p2.target.identity == p3.target.identity &&
    p1.predicate.identity == p3.predicate.identity && p1.predicate.occurrence != p3.predicate.occurrence &&
    p1.target.occurrence == a.id && p2.target.occurrence == b.id && p3.target.occurrence == c.id &&
    x1.governor == a.id && x2.governor == b.id && x3.governor == c.id &&
    x1.member.occurrence == owner.id && x2.member.occurrence == owner.id && x3.member.occurrence == owner2.id &&
    x1.attachment == x2.attachment && x1.attachment != x3.attachment &&
    y1.governor == owner.id && y2.governor == owner.id && y3.governor == owner2.id &&
    y1.member.occurrence == region.id && y2.member.occurrence == region.id && y3.member.occurrence == region2.id &&
    y1.relation == .amod && x1.relation == .nmod)
  let [q1,r1] ← k1.participationQualificationDemands | none
  let [q2,r2] ← k2.participationQualificationDemands | none
  let [q3,r3] ← k3.participationQualificationDemands | none
  guard ([q1,r1,q2,r2,q3,r3].eraseDups.length == 6 &&
    q1.read [(q2,.established),(q3,.established)] == .undetermined &&
    r1.read [(r2,.established),(r3,.established)] == .undetermined)
  for status in [FactStatus.established,.undetermined,.negated] do
    let obs := [(k1,.established),(k2,.established),(k3,.established),(q1,.established),(r1,status),
      (q2,.established),(r2,.established),(q3,.established),(r3,.established)]
    let actor1 ← p1.subject.objectOnly
    let a ← k1.qualifiedParticipationReport .established actor1.identity obs
    let actor2 ← p2.subject.objectOnly
    let b ← k2.qualifiedParticipationReport .established actor2.identity obs
    let actor3 ← p3.subject.objectOnly
    let c ← k3.qualifiedParticipationReport .established actor3.identity obs
    guard (a.observed == status && b.observed == .established && c.observed == .established)
  let wrong := {k1 with role := .participation {p1 with nominalQualifications := [x1,{y1 with governor := a.id}]}}
  guard (k1.read [(wrong,.established)] == .undetermined)
  let changed := s.record.tree.rows.mapIdx fun i row =>
    if i == region.id then {row with grammar := {row.grammar with dependency := some .obj}} else row
  guard (!validate s s.record.site changed)
  let .participationQualification q := r1.role | none
  let wrongRelation := {r1 with role := .participationQualification {q with edge := {q.edge with relation := .compound}}}
  let wrongPredicate := {r1 with role := .participationQualification {q with predicate := p3.predicate}}
  let wrongMember := {r1 with role := .participationQualification {q with target := p2.target}}
  guard (r1.read [(wrongRelation,.established),(wrongPredicate,.established),(wrongMember,.established)] == .undetermined)
  let collective ← (db.atEdition (fixture.key `collective) e).toOption
  let v ← (query collective `collective.grant).toOption
  return ((← v.cursor.predication.toOption).participationDemands (0 : Nat)).toOption.isNone).getD false
#guard articleOrdinals.editions.all checks
end NestedNominalEvidence
