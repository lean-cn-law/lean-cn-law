import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.PurposeObservation

namespace NativePurposeEvidence
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-purpose-evidence" titled "Native purpose evidence" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S alternatives source 1 "1"
    | NOUN "Agency" .nsubj => model issuer : ObjectId := ⟨"fixture.purpose.issuer"⟩ => { explanation := "Synthetic source fixture." }
    | VERB
      | VERB "supports " => model action : ObjectId := ⟨"fixture.purpose.support"⟩ => { explanation := "Synthetic source fixture." }
      | S .ccomp model effect : NKind := .purpose
        | NOUN .nsubj .any
          | NOUN condition first
            | NOUN "A" => model first : ObjectId := ⟨"fixture.purpose.A"⟩ => { explanation := "Synthetic source fixture." }
          | CCONJ " or "
          | NOUN .conj condition second
            | NOUN "B" => model second : ObjectId := ⟨"fixture.purpose.B"⟩ => { explanation := "Synthetic source fixture." }
        | VERB condition operate
          | VERB " operating " => model operate : ObjectId := ⟨"fixture.purpose.operate"⟩ => { explanation := "Synthetic source fixture." }
          | NOUN "facilities" .obj => model facility : ObjectId := ⟨"fixture.purpose.facility"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S cumulative source 1 "2"
    | NOUN "Agency" .nsubj => model issuer := alternatives.issuer => { explanation := "Synthetic source fixture." }
    | VERB
      | VERB "supports " => model action := alternatives.action => { explanation := "Synthetic source fixture." }
      | S .ccomp model effect : NKind := .purpose
        | NOUN .nsubj .all
          | NOUN condition first
            | NOUN "A" => model first := alternatives.first => { explanation := "Synthetic source fixture." }
          | CCONJ " and "
          | NOUN .conj condition second
            | NOUN "B" => model second := alternatives.second => { explanation := "Synthetic source fixture." }
        | VERB condition operate
          | VERB " operating " => model operate := alternatives.operate => { explanation := "Synthetic source fixture." }
          | NOUN "facilities" .obj => model facility := alternatives.facility => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S conflicting source 1 "3"
    | NOUN "Agency" .nsubj => model issuer := alternatives.issuer => { explanation := "Synthetic source fixture." }
    | VERB model modality : NKind := .permission
      | VERB "supports " => model action := alternatives.action => { explanation := "Synthetic source fixture." }
      | S .ccomp model effect : NKind := .purpose
        | NOUN "A" .nsubj => model provider := alternatives.first => { explanation := "Synthetic source fixture." }
        | VERB
          | VERB " operating " => model operate := alternatives.operate => { explanation := "Synthetic source fixture." }
          | NOUN "facilities" .obj => model facility := alternatives.facility => { explanation := "Synthetic source fixture." }
    | PUNCT "."
private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (para,words) ← if id == fixture.key `alternatives then some ("1","Agencysupports A or B operating facilities.")
    else if id == fixture.key `cumulative then some ("2","Agencysupports A and B operating facilities.")
    else if id == fixture.key `conflicting then some ("3","Agencysupports A operating facilities.") else none
  return ⟨id,⟨"fixture","purpose-digest",1,[← para.toNat?]⟩,.paragraph para,LawSource.SourceText.inEdition ref 1 para words⟩
private def registryFixture : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref); pin id e) pin [fixture]).toOption
private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← registryFixture
  for (name,field,anyGroup) in [(`alternatives,`alternatives.effect,true),(`cumulative,`cumulative.effect,false)] do
    let s ← (db.atEdition (fixture.key name) e).toOption
    let root ← (query s field).toOption
    let p ← root.cursor.purposeFrame.toOption
    let d ← (p.demands (0 : Nat) ⟨"case.provider"⟩ ⟨"case.facility"⟩).toOption
    let [a,b,work] := d.premises | none
    let [(act,k)] := d.measures | none
    guard (p.governingModality.isNone && d.issuer == ⟨"fixture.purpose.issuer"⟩ && act == ⟨"fixture.purpose.support"⟩)
    for x in [FactStatus.established,.negated,.undetermined] do
      for y in [FactStatus.established,.negated,.undetermined] do
        for z in [FactStatus.established,.negated,.undetermined] do
          let facts := [(a.direct,x),(b.direct,y),(work.direct,z),(k,.established)]
          let expected := (if anyGroup then x.or y else x.and y).and z
          guard ((d.assessment .established facts).status == expected &&
            d.applicability d.issuer .established facts == [(.purpose,act,expected)] &&
            d.performance d.issuer .established facts == [(.purpose,act,expected)] &&
            d.performance ⟨"wrong.issuer"⟩ .established facts == [])
    let wrong := {work.direct with occurrence := a.direct.occurrence}
    guard (work.direct.read [(wrong,.established)] == .undetermined)
  let bad ← (db.atEdition (fixture.key `conflicting) e).toOption
  let h ← (query bad `conflicting.effect).toOption
  return h.cursor.purposeFrame.toOption.isNone).getD false
#guard articleOrdinals.editions.all checks
end NativePurposeEvidence

namespace NativePurposeObservationScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-purpose-observation-scope" titled "Purpose observation scope" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S good source 1 "1"
    | NOUN .nsubj
      | ADJ "National " .amod => model jurisdiction : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
      | NOUN "Agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Synthetic source fixture." }
    | ADP .adjunction .obl
      | ADP " through " => model viaA : ArgumentStructure.ThetaRole := .instrument => { explanation := "Synthetic source fixture." }
      | NOUN .obl
        | NOUN "planning" => model planningA : ObjectId := ⟨"fixture.planning"⟩ => { explanation := "Synthetic source fixture." }
        | CCONJ " and "
        | NOUN "market" .conj => model marketA : ObjectId := ⟨"fixture.market"⟩ => { explanation := "Synthetic source fixture." }
    | VERB model modalityA : NKind := .purpose
      | VERB " ensures " => model ensuresA : ObjectId := ⟨"fixture.ensures"⟩ => { explanation := "Synthetic source fixture." }
      | S .ccomp as goalA
        | NOUN .nsubj
          | ADJ "national " .amod => model nationalA : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
          | NOUN "economy" => model economyA : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Synthetic source fixture." }
        | VERB
          | VERB " develops" => model developsA : ObjectId := ⟨"fixture.develops"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S sibling source 1 "2"
    | NOUN .nsubj
      | ADJ "National " .amod => model jurisdiction : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
      | NOUN "Agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Synthetic source fixture." }
    | ADP .adjunction .obl
      | ADP " through " => model viaA : ArgumentStructure.ThetaRole := .instrument => { explanation := "Synthetic source fixture." }
      | NOUN .obl
        | NOUN "planning" => model planningA : ObjectId := ⟨"fixture.planning"⟩ => { explanation := "Synthetic source fixture." }
        | CCONJ " and "
        | NOUN "market" .conj => model marketA : ObjectId := ⟨"fixture.market"⟩ => { explanation := "Synthetic source fixture." }
    | VERB model modalityA : NKind := .purpose
      | VERB " ensures " => model ensuresA : ObjectId := ⟨"fixture.ensures"⟩ => { explanation := "Synthetic source fixture." }
      | S .ccomp as goalA
        | NOUN .nsubj
          | ADJ "national " .amod => model nationalA : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
          | NOUN "economy" => model economyA : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Synthetic source fixture." }
        | VERB
          | VERB " develops" => model developsA : ObjectId := ⟨"fixture.develops"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT ","
    | VERB .conj model modalityB : NKind := .purpose
      | VERB " ensures " => model ensuresB : ObjectId := ⟨"fixture.ensures"⟩ => { explanation := "Synthetic source fixture." }
      | S .ccomp as goalB
        | NOUN .nsubj
          | ADJ "national " .amod => model nationalB : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
          | NOUN "economy" => model economyB : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Synthetic source fixture." }
        | VERB
          | VERB " develops" => model developsB : ObjectId := ⟨"fixture.develops"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S repeated source 1 "3"
    | NOUN .nsubj
      | ADJ "National " .amod => model jurisdiction : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
      | NOUN "Agency" => model agency : ObjectId := ⟨"fixture.agency"⟩ => { explanation := "Synthetic source fixture." }
    | ADP .adjunction .obl
      | ADP " through " => model viaA : ArgumentStructure.ThetaRole := .instrument => { explanation := "Synthetic source fixture." }
      | NOUN .obl
        | NOUN "planning" => model planningA : ObjectId := ⟨"fixture.planning"⟩ => { explanation := "Synthetic source fixture." }
        | CCONJ " and "
        | NOUN "market" .conj => model marketA : ObjectId := ⟨"fixture.market"⟩ => { explanation := "Synthetic source fixture." }
    | ADP .adjunction .obl
      | ADP " through " => model viaB : ArgumentStructure.ThetaRole := .instrument => { explanation := "Synthetic source fixture." }
      | NOUN .obl
        | NOUN "planning" => model planningB : ObjectId := ⟨"fixture.planning"⟩ => { explanation := "Synthetic source fixture." }
        | CCONJ " and "
        | NOUN "market" .conj => model marketB : ObjectId := ⟨"fixture.market"⟩ => { explanation := "Synthetic source fixture." }
    | VERB model modalityA : NKind := .purpose
      | VERB " ensures " => model ensuresA : ObjectId := ⟨"fixture.ensures"⟩ => { explanation := "Synthetic source fixture." }
      | S .ccomp as goalA
        | NOUN .nsubj
          | ADJ "national " .amod => model nationalA : ObjectId := ⟨"fixture.national"⟩ => { explanation := "Synthetic source fixture." }
          | NOUN "economy" => model economyA : ObjectId := ⟨"fixture.economy"⟩ => { explanation := "Synthetic source fixture." }
        | VERB
          | VERB " develops" => model developsA : ObjectId := ⟨"fixture.develops"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (para,words) ← if id == fixture.key `good then
      some ("1","National Agency through planning and market ensures national economy develops.")
    else if id == fixture.key `sibling then
      some ("2","National Agency through planning and market ensures national economy develops, ensures national economy develops.")
    else if id == fixture.key `repeated then
      some ("3","National Agency through planning and market through planning and market ensures national economy develops.")
    else none
  return ⟨id,⟨"fixture","purpose-observation-digest",1,[← para.toNat?]⟩,.paragraph para,
    LawSource.SourceText.inEdition ref 1 para words⟩

private def registryFixture : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks : Bool := (show Option Bool from do
  let db ← registryFixture
  let s ← (db.atEdition (fixture.key `good) .enactedinitial).toOption
  let root ← (query s `good.goalA).toOption
  let p ← root.cursor.purposeFrame.toOption
  let demand ← (p.observationDemands (0 : Nat)).toOption
  let elsewhere ← (p.observationDemands (1 : Nat)).toOption
  let [(a,first),(b,second)] := demand.instruments | none
  let .purposeInstrument instrument := first.role | none
  let .purposeGoal achieved := demand.goal.role | none
  let national ← (query s `good.nationalA).toOption
  let jurisdiction ← (query s `good.jurisdiction).toOption
  let agency ← (query s `good.agency).toOption
  let economy ← (query s `good.economyA).toOption
  guard (a == ⟨"fixture.planning"⟩ && b == ⟨"fixture.market"⟩ &&
    instrument.issuer.occurrence == agency.id && instrument.issuerQualifications.map (·.member.occurrence) == [jurisdiction.id] &&
    achieved.goal.subject.any (·.occurrence == economy.id) &&
    achieved.subjectQualifications.map (·.member.occurrence) == [national.id] &&
    achieved.objectQualifications.isEmpty &&
    achieved.issuerQualifications == instrument.issuerQualifications)
  let statuses : List FactStatus := [.established,.negated,.undetermined]
  guard (statuses.all (fun force => statuses.all fun x => statuses.all fun y => statuses.all fun z =>
    let facts := [(first,x),(second,y),(demand.goal,z)]
    let (members,goal) := demand.report demand.issuer force facts
    let (foreign,foreignGoal) := demand.report ⟨"other"⟩ force facts
    let (different,differentGoal) := elsewhere.report elsewhere.issuer force facts
    members == [(a,⟨force,x⟩),(b,⟨force,y⟩)] && goal == ⟨force,z⟩ &&
      foreign == [(a,⟨.negated,x⟩),(b,⟨.negated,y⟩)] && foreignGoal == ⟨.negated,z⟩ &&
      different == [(a,⟨force,.undetermined⟩),(b,⟨force,.undetermined⟩)] &&
      differentGoal == ⟨force,.undetermined⟩ &&
      demand.evaluate demand.issuer force facts == ([(a,force.and x),(b,force.and y)],force.and z)))
  guard (first.read [(demand.goal,.established)] == .undetermined &&
    demand.goal.read [(first,.established),(second,.established)] == .undetermined &&
    first.read [(first,.established),(first,.established)] == .undetermined)
  let bad ← (db.atEdition (fixture.key `sibling) .enactedinitial).toOption
  let repeated ← (db.atEdition (fixture.key `repeated) .enactedinitial).toOption
  let left ← (query bad `sibling.goalA).toOption
  let right ← (query bad `sibling.goalB).toOption
  let sameScope ← (query repeated `repeated.goalA).toOption
  -- Both matrix clauses really are purpose frames. Scope resolution must
  -- reject their common unqualified instrument, not merely an invalid tree.
  let lp ← left.cursor.purposeFrame.toOption
  let rp ← right.cursor.purposeFrame.toOption
  let sp ← sameScope.cursor.purposeFrame.toOption
  return left.id != right.id && left.cursor.spelling == right.cursor.spelling &&
    (lp.observationDemands (0 : Nat)).toOption.isNone &&
    (rp.observationDemands (0 : Nat)).toOption.isNone &&
    (sp.observationDemands (0 : Nat)).toOption.isNone
  ).getD false
#guard checks
end NativePurposeObservationScope

namespace NativeLocalCaseLink
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-local-case-link" titled "Native local case link" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S good source 1 "1"
    | NOUN "Agency " .nsubj => model issuer : ObjectId := ⟨"fixture.caseLink.issuer"⟩ => { explanation := "Synthetic source fixture." }
    | VERB model duty : NKind := .duty
      | VERB "supports " => model support : ObjectId := ⟨"fixture.caseLink.support"⟩ => { explanation := "Synthetic source fixture." }
      | NOUN .obj
        | NOUN .adjunction .nmod as owner
          | NOUN as members
            | NOUN "A" => model first : ObjectId := ⟨"fixture.caseLink.A"⟩ => { explanation := "Synthetic source fixture." }
            | CCONJ " and "
            | NOUN "B" .conj => model second : ObjectId := ⟨"fixture.caseLink.B"⟩ => { explanation := "Synthetic source fixture." }
          | PART "'s " .case, { explanation := "Case marker refers to its own head group.", value := .term good.members }
        | NOUN "schools" => model target : ObjectId := ⟨"fixture.caseLink.schools"⟩ => { explanation := "Synthetic source fixture." }
    | PUNCT "."
  | S wrong source 1 "2"
    | NOUN "Agency " .nsubj => model issuer := good.issuer => { explanation := "Synthetic source fixture." }
    | VERB model duty : NKind := .duty
      | VERB "supports " => model support := good.support => { explanation := "Synthetic source fixture." }
      | NOUN .obj
        | NOUN .adjunction .nmod as owner
          | NOUN as members
            | NOUN "A" => model first := good.first => { explanation := "Synthetic source fixture." }
            | CCONJ " and "
            | NOUN "B" .conj => model second := good.second => { explanation := "Synthetic source fixture." }
          | PART "'s " .case, { explanation := "Wrong test link refers to the separate issuer.", value := .term wrong.issuer }
        | NOUN "schools" => model target := good.target => { explanation := "Synthetic source fixture." }
    | PUNCT "."
private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let para ← if id == fixture.key `good then some "1" else if id == fixture.key `wrong then some "2" else none
  return ⟨id,⟨"fixture","case-link-digest",1,[← para.toNat?]⟩,.paragraph para,LawSource.SourceText.inEdition ref 1 para "Agency supports A and B's schools."⟩
private def registryFixture : Option (Registry Edition) := (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption
private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← registryFixture
  let good ← (db.atEdition (fixture.key `good) e).toOption
  let wrong ← (db.atEdition (fixture.key `wrong) e).toOption
  let a ← (query good `good.owner).toOption
  let b ← (query wrong `wrong.owner).toOption
  let g ← a.cursor.projectedGroup
  guard (g.members.map Cursor.spelling == ["A","B"] && b.cursor.projectedGroup.isNone)
  let va ← (query good `good.support).toOption
  let vb ← (query wrong `wrong.support).toOption
  let [event] ← ((← va.cursor.predication.toOption).participationDemands (0 : Nat)).toOption | none
  let .participation p := event.role | none
  return p.qualifiers.length == 2 && ((← vb.cursor.predication.toOption).participationDemands (0 : Nat)).toOption.isNone).getD false
#guard articleOrdinals.editions.all checks
end NativeLocalCaseLink
