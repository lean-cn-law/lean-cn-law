import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace DecisionSourceGeometryFixture
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.Organization CnLaw.EffectVerification

edition_family for registered "native-decision-source" titled "Decision based exercise" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial source 1 where
  | S primary source "1" ({ conclusion := "Exercise pursuant to a decision.", scopeNote := "Each target retains its actual authority source.", value := some acts })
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
            | NOUN "decision" => model secondBasis := primary.basis => { explanation := "Same kind of decision, distinct source occurrence." }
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
  | S grant source "2"
    | NOUN "assembly" .nsubj => model authority := primary.assembly => { explanation := "Actual granting organ." }
    | VERB model force : NKind := .power
      | VERB "authorize" => model authorization : ObjectId := ⟨"fixture.authorize"⟩ => { explanation := "Actual authority." }
      | NOUN "instrument" .obj => model target := primary.instrument => { explanation := "Actual target." }
    | PUNCT "."

private def selected? (edition : Edition) (paragraph : String) : Option NativeSentenceSource := do
  let [s] := (fixture.nativeSourcesAt edition).filter (·.reading.source.provision.paragraph == paragraph) | none
  return s

private def policy? (edition : Edition) : Option DecisionSourcePolicy := do
  let some source := selected? edition "2" | none
  let [frame] ← source.predicateFrames? | none
  let [actor] ← frame.memberBindingsAt? .nsubj | none
  let issuer ← actor.reference?
  guard (frame.predicate == some grant.authorization && frame.membersAt? .obj == some [grant.target])
  let mode : SourceDecisionBranch → DecisionTargetMode := fun _ => .direct
  let authorized : SourceDecisionBranch → SourceNominalMember → Option (List SourceDecisionAuthority) :=
    fun branch member =>
      if branch.frame.predicate == some primary.publish && member.headBinding.any (·.value == some grant.target)
      then some [⟨issuer, source.reading.source,frame,[],[]⟩]
      else some []
  return ⟨mode, authorized⟩

#guard [Edition.enactedinitial,.amendedlater].all fun edition =>
  (selected? edition "1").any fun source => (source.decisionBranches?).any fun rows =>
    rows.length == 2 && rows.all (fun row =>
      row.holder.value == some primary.holder &&
      row.basis? == some primary.basis &&
      row.issuers? [.nmod] == some [.object primary.assembly,.object primary.board] &&
      (row.grounds.map (·.headSource)).eraseDups.length == 2) &&
    (rows.flatMap (·.targets)).filterMap (fun member => member.headBinding.bind (·.value)) ==
      [primary.instrument,if edition == .enactedinitial then primary.status else primary.emergency]
#guard [Edition.enactedinitial,.amendedlater].all fun edition => Id.run do
  let some source := selected? edition "1" | return false
  let some policy := policy? edition | return false
  let some reading := source.prepareDecisionReading? policy | return false
  let actual := fun _ _ _ _ _ _ _ _ => FactStatus.established
  let query := fun issuer holder action target competence =>
    reading.assess holder action none target (0 : Nat) 1 true issuer
      (fun route _ _ _ _ _ _ _ _ =>
        if route.grant.predicate == some grant.authorization then competence else .undetermined) actual
  let wrongReading := { source.reading with source := { source.reading.source with quotation := "wrong source" } }
  let wrong : NativeSentenceSource := { source with originCertificate := none, reading := wrongReading }
  return [FactStatus.established,.negated,.undetermined].all (fun s =>
    query (.object primary.assembly) primary.holder primary.publish primary.instrument s == s) &&
    query (.object primary.board) primary.holder primary.publish primary.instrument .established == .negated &&
    query (.object primary.assembly) primary.board primary.publish primary.instrument .established == .negated &&
    query (.object primary.assembly) primary.holder primary.publish primary.board .established == .negated &&
    query (.object primary.assembly) primary.holder primary.announce
      (if edition == .enactedinitial then primary.status else primary.emergency) .established == .negated &&
    (wrong.prepareDecisionReading? policy).isNone

end DecisionSourceGeometryFixture
