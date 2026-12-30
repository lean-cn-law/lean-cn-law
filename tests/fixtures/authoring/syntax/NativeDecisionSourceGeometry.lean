import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Tree.Decision
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace DecisionSourceGeometryFixture
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.EffectVerification

edition_family for registered "native-decision-source" titled "Decision based exercise" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S primary source 1 "1"
    | NOUN "executor" .nsubj => model holder : ObjectId := ⟨"fixture.executor"⟩ => { explanation := "Identified office." }
    | VERB model modality : NKind := .power
      | ADP .adjunction .advmod
        , { description := "The two actions share their actual decision grounds.", adjunctDistribution := .distributive }
        | ADP "under"
        | NOUN .obl
          | NOUN
            | NOUN "assembly" .nmod => model assembly : ObjectId := ⟨"fixture.assembly"⟩ => { explanation := "First decision maker." }
            | NOUN "decision" => model basis : ObjectId := ⟨"fixture.decision"⟩ => { explanation := "Actual decision." }
          | CCONJ "or"
          | NOUN .conj
            | NOUN "board" .nmod => model board : ObjectId := ⟨"fixture.board"⟩ => { explanation := "Second decision maker." }
            | NOUN "decision" => model secondBasis : ObjectId := ⟨"fixture.decision"⟩ => { explanation := "Same kind of decision, distinct source occurrence." }
      | PUNCT ","
      | VERB as acts
        | VERB
          | VERB "publish" => model publish : ObjectId := ⟨"fixture.publish"⟩ => { explanation := "Actual act." }
          | NOUN "instrument" .obj => model instrument : ObjectId := ⟨"fixture.instrument"⟩ => { explanation := "Actual target." }
        | CCONJ "and"
        | VERB .conj
          | VERB "announce" => model announce : ObjectId := ⟨"fixture.announce"⟩ => { explanation := "Actual act distinct from its content." }
          | S .ccomp
            | VERB "enter" => model enter : ObjectId := ⟨"fixture.enter"⟩ => { explanation := "Actual content action." }
            | NOUN "status" .obj through .enactedinitial => model status : ObjectId := ⟨"fixture.status"⟩ => { explanation := "Prior target." }
            | NOUN "emergency" .obj retained_from .amendedlater => model emergency : ObjectId := ⟨"fixture.emergency"⟩ => { explanation := "Revised target." }
    | PUNCT "."
  | S grant source 1 "2"
    | NOUN "assembly" .nsubj => model authority : ObjectId := ⟨"fixture.assembly"⟩ => { explanation := "Actual granting organ." }
    | VERB model force : NKind := .power
      | VERB "authorize" => model authorization : ObjectId := ⟨"fixture.authorize"⟩ => { explanation := "Actual authority." }
      | NOUN "instrument" .obj => model target : ObjectId := ⟨"fixture.instrument"⟩ => { explanation := "Actual target." }
    | PUNCT "."

private def primaryKey := fixture.key `primary
private def grantKey := fixture.key `grant
private def pin (key : ProvisionId) (edition : Edition) : Option Site := do
  let ref ← editionFamily.reference? edition
  let paragraph : Nat ← if key == primaryKey then some 1 else if key == grantKey then some 2 else none
  let quotation := if paragraph == 2 then "assemblyauthorizeinstrument."
    else "executorunderassemblydecisionorboarddecision,publishinstrumentandannounceenter" ++
      (if edition == .enactedinitial then "status." else "emergency.")
  return ⟨key,⟨"fixture","fixture-digest",1,[paragraph]⟩,.paragraph (toString paragraph),
    LawSource.SourceText.inEdition ref 1 (toString paragraph) quotation⟩

private def registry? : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun key r =>
    if editionFamily.reference? .enactedinitial == some r then pin key .enactedinitial
    else if editionFamily.reference? .amendedlater == some r then pin key .amendedlater
    else none) pin [fixture]).toOption

private def id (name : String) : ObjectId := ⟨"fixture." ++ name⟩

private def check (edition : Edition) : Option Bool := do
  let db ← registry?
  let source ← (db.atEdition primaryKey edition).toOption
  let grant ← (db.atEdition grantKey edition).toOption
  let publish ← (query source `primary.publish).toOption
  let announcement ← (query source `primary.announce).toOption
  let enter ← (query source `primary.enter).toOption
  let targetName := if edition == .enactedinitial then `primary.status else `primary.emergency
  let target ← (query source targetName).toOption
  let actualTarget := id (if edition == .enactedinitial then "status" else "emergency")
  let authorize ← (query grant `grant.authorization).toOption
  let publishFrame ← publish.cursor.predication.toOption
  let announceFrame ← (announcement.cursor.predicateContentFor none).toOption
  let grantFrame ← authorize.cursor.predication.toOption
  let [instrument] ← publishFrame.targets.toOption | none
  let [authorizedTarget] ← grantFrame.targets.toOption | none
  let [route] ← grantFrame.decisionGrants.toOption | none
  let a ← publishFrame.decisionBasis.toOption
  let b ← announceFrame.decisionBasis.toOption
  let [content] ← (announcement.cursor.embeddedComplement .ccomp).toOption | none
  let contentTarget ← content.object
  let firstBasis ← (query source `primary.basis).toOption
  let secondBasis ← (query source `primary.secondBasis).toOption
  guard (route.issuer == id "assembly" && route.grant.id == authorize.id &&
    authorizedTarget.member.objectId.toOption == some (id "instrument"))
  guard (a.predicate.id == publish.id && b.predicate.id == announcement.id &&
    content.predicate.id == enter.id && contentTarget.id == target.id &&
    contentTarget.objectId.toOption == some actualTarget && announceFrame.object.isNone)
  guard (a.governing.id == b.governing.id && firstBasis.id != secondBasis.id &&
    [firstBasis.id,secondBasis.id].all (fun i => a.governing.node.start ≤ i && i < a.governing.id) &&
    firstBasis.cursor.objectId.toOption == some (id "decision") &&
    secondBasis.cursor.objectId.toOption == some (id "decision"))
  guard ([a,b].all fun row => row.holder == id "executor" && row.basis == id "decision" &&
    row.issuers == [id "assembly",id "board"])
  guard (instrument.member.objectId.toOption == some (id "instrument"))
  let first ← (a.bindTarget instrument false [route]).toOption
  let second ← (b.bindClausalTarget enter.cursor target.cursor []).toOption
  guard ((a.bindClausalTarget enter.cursor target.cursor []).toOption.isNone &&
    (b.bindClausalTarget enter.cursor instrument.member []).toOption.isNone &&
    (b.bindClausalTarget announcement.cursor target.cursor []).toOption.isNone)
  let query := fun (branch : DecisionBranch source) issuer holder act object status =>
    branch.assess holder issuer act object none (0 : Nat) 1 true
      (fun req => if req.authority.grant.id == authorize.id &&
        req.authority.source.record.site == grant.record.site then status else .undetermined)
      (fun _ => .established)
  let wrongRecord := fun (key : ProvisionId) (e : Edition) =>
    (db.record key e).map fun row =>
      if key == primaryKey then
        let badText := {row.site.source with quotation := "wrong source"}
        let badSite := {row.site with source := badText}
        {row with site := badSite}
      else row
  let wrong : Registry Edition := {db with record := wrongRecord}
  return [FactStatus.established,.negated,.undetermined].all (fun status =>
    query first (id "assembly") (id "executor") (id "publish") (id "instrument") status == status) &&
    query first (id "board") (id "executor") (id "publish") (id "instrument") .established == .negated &&
    query first (id "assembly") (id "board") (id "publish") (id "instrument") .established == .negated &&
    query first (id "assembly") (id "executor") (id "publish") (id "board") .established == .negated &&
    query second (id "assembly") (id "executor") (id "announce") actualTarget .established == .negated &&
    (wrong.atEdition primaryKey edition).toOption.isNone

#guard [Edition.enactedinitial,.amendedlater].all fun e => (check e).getD false
#print axioms CnLaw.Syntax.Static.DecisionBranch.established_iff

end DecisionSourceGeometryFixture
