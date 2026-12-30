import CnLaw.Kernel.Syntax.Query.SourceQueries.PredicateCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry

namespace NativeMixedPredicateScope
open CnLaw CnLaw.Syntax.Static CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
edition_family for registered "mixed-predicate-scope" titled "Actual shared objects and local modality" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S mixed source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Actual shared subject." }
    | VERB as bothActions
      | VERB as bothOwningPhrase
        | VERB "inspect" => model first : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual verb without this modal." }
        | CCONJ "and"
        | VERB .conj as secondAction
          | AUX "may" .aux => model modal : NKind := .power => { explanation := "Applies only to second actual occurrence." }
          | VERB "inspect" => model second := mixed.first => { explanation := "Same action identity, independent source occurrence." }
      | NOUN "document" .obj => model document : ObjectId := ⟨"fixture.document"⟩ => { explanation := "Actual shared object." }
    | PUNCT "."
  | S outside source 1 "2"
    | NOUN "other" => model externalObject : ObjectId := ⟨"fixture.other"⟩ => { explanation := "Different actual source." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `mixed then some ("1","authorityinspectandmayinspectdocument.")
    else if id == fixture.key `outside then some ("2","other.") else none
  return ⟨id,⟨"fixture","mixed-predicate-scope-digest",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checked (edition : Edition) : Bool := (show Option Bool from do
  let registry ← db
  let s ← (registry.atEdition (fixture.key `mixed) edition).toOption
  let other ← (registry.atEdition (fixture.key `outside) edition).toOption
  let get := fun name => (query s name).toOption.map Hit.cursor
  let first ← get `mixed.first
  let second ← get `mixed.second
  let authority ← get `mixed.authority
  let document ← get `mixed.document
  let localOwner ← get `mixed.secondAction
  let both ← get `mixed.bothActions
  let inner ← get `mixed.bothOwningPhrase
  let a ← (first.predicateContentFor none).toOption
  let b ← (second.predicateContentFor none).toOption
  let c ← localOwner.owningPredicateContent.toOption
  guard (first.identity == some ⟨"fixture.inspect"⟩ && second.identity == first.identity &&
    first.id != second.id && a.predicate.id == first.id && b.predicate.id == second.id &&
    [a,b].all (fun frame => frame.subject.map (·.id) == some authority.id &&
      frame.object.map (·.id) == some document.id) &&
    a.modal.isNone && b.modal.bind Cursor.modality == some .power &&
    c.predicate.id == b.predicate.id && c.subject.map (·.id) == b.subject.map (·.id) &&
    c.object.map (·.id) == b.object.map (·.id) && c.modal.map (·.id) == b.modal.map (·.id) &&
    both.owningPredicateContent.toOption.isNone && inner.owningPredicateContent.toOption.isNone &&
    document.owningPredicateContent.toOption.isNone && authority.owningPredicateContent.toOption.isNone &&
    (query s `outside.externalObject).toOption.isNone &&
    (query other `mixed.secondAction).toOption.isNone &&
    !validate s other.record.site s.record.tree.rows)
  let modal ← get `mixed.modal
  for occurrence in [document.id,modal.id] do
    let changed := s.record.tree.rows.mapIdx fun i row =>
      if i == occurrence then {row with grammar := {row.grammar with dependency := some .advmod}} else row
    guard (!validate s s.record.site changed)
  -- A forged name on the same source must not become an accepted alternate
  -- reviewer object. The authentic named owner above still resolves.
  let forged := s.record.tree.rows.mapIdx fun i row =>
    if i == localOwner.id then {row with names := row.names ++ [`localOwningPhrase]} else row
  guard (!validate s s.record.site forged)
  return true).getD false
#guard articleOrdinals.editions.all checked

end NativeMixedPredicateScope

-- Independent actual author-level positive: ordinary named owning phrase
-- resolves the full sentence with its external subject and local object.
namespace NativeNamedOwningScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
edition_family for registered "named-owning-predicate-scope" titled "Named actual predicate phrase" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S simple source 1 "1"
    | NOUN "authority" .nsubj =>
        model actor : ObjectId := ⟨"fixture.owning.authority"⟩ => { explanation := "Actual external subject." }
    | VERB as owning
      | VERB "inspect" =>
          model act : ObjectId := ⟨"fixture.owning.inspect"⟩ => { explanation := "Actual lexical head." }
      | NOUN "document" .obj =>
          model matter : ObjectId := ⟨"fixture.owning.document"⟩ => { explanation := "Actual local object." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `simple then some ("1","authorityinspectdocument.") else none
  return ⟨id,⟨"fixture","named-owning",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `simple) e).toOption
  let get := fun n => (query s n).toOption.map Hit.cursor
  let owner ← get `simple.owning
  let action ← get `simple.act
  let actor ← get `simple.actor
  let matter ← get `simple.matter
  let frame ← owner.owningPredicateContent.toOption
  let direct ← (action.predicateContentFor none).toOption
  return frame.predicate.id == direct.predicate.id && frame.predicate.id == action.id &&
    frame.subject.map (·.id) == some actor.id && direct.subject.map (·.id) == some actor.id &&
    frame.object.map (·.id) == some matter.id && direct.object.map (·.id) == some matter.id &&
    action.identity == some ⟨"fixture.owning.inspect"⟩ &&
    matter.owningPredicateContent.toOption.isNone).getD false
#guard articleOrdinals.editions.all checks

end NativeNamedOwningScope

namespace NativeIntransitivePredicateScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
edition_family for registered "intransitive-predicate-scope" titled "Native intransitive and nested predicate scopes" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S alone source 1 "1"
    | NOUN "person" .nsubj => model actor : ObjectId := ⟨"fixture.intrans.actor"⟩ => { explanation := "Actual participant." }
    | VERB as owning
      | VERB "wait" => model wait : ObjectId := ⟨"fixture.intrans.wait"⟩ => { explanation := "Single intransitive action." }
    | PUNCT "."
  | S nested source 1 "2"
    | NOUN "person" .nsubj => model actor := alone.actor => { explanation := "Common subject." }
    | VERB as actions
      | VERB as firstScope
        | VERB "wait" => model first := alone.wait => { explanation := "First intransitive head." }
      | CCONJ "and"
      | VERB .conj as laterScopes
        | VERB as secondScope
          | AUX "may" .aux => model permission : NKind := .power => { explanation := "Second action only." }
          | VERB "rest" => model second : ObjectId := ⟨"fixture.intrans.rest"⟩ => { explanation := "Second head." }
        | CCONJ "or"
        | VERB .conj as thirdScope
          | VERB "leave" => model third : ObjectId := ⟨"fixture.intrans.leave"⟩ => { explanation := "Third head without borrowed modality." }
    | PUNCT "."
  | S words source 1 "3"
    | VERB as lexicalWords
      | VERB "wait" => model word1 := alone.wait => { explanation := "Lexical list item, not a clause." }
      | CCONJ "or"
      | VERB "rest" .conj => model word2 := nested.second => { explanation := "Lexical list item." }
  | S nouns source 1 "4"
    | NOUN as ordinaryWords
      | NOUN "paper" => model paper : ObjectId := ⟨"fixture.intrans.paper"⟩ => { explanation := "Ordinary nominal list." }
      | CCONJ "and"
      | NOUN "ink" .conj => model ink : ObjectId := ⟨"fixture.intrans.ink"⟩ => { explanation := "Ordinary nominal list." }

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `alone then some ("1","personwait.")
    else if id == fixture.key `nested then some ("2","personwaitandmayrestorleave.")
    else if id == fixture.key `words then some ("3","waitorrest")
    else if id == fixture.key `nouns then some ("4","paperandink") else none
  return ⟨id,⟨"fixture","intransitive",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let single ← (db.atEdition (fixture.key `alone) e).toOption
  let group ← (db.atEdition (fixture.key `nested) e).toOption
  let words ← (db.atEdition (fixture.key `words) e).toOption
  let nouns ← (db.atEdition (fixture.key `nouns) e).toOption
  let owner ← (query single `alone.owning).toOption.map Hit.cursor
  let wait ← (query single `alone.wait).toOption.map Hit.cursor
  let actor ← (query single `alone.actor).toOption.map Hit.cursor
  let one ← owner.owningPredicateContent.toOption
  let direct ← (wait.predicateContentFor none).toOption
  guard (one.predicate.id == wait.id && direct.predicate.id == wait.id &&
    one.subject.map (·.id) == some actor.id && direct.subject.map (·.id) == some actor.id &&
    one.object.isNone && direct.object.isNone)
  let get := fun n => (query group n).toOption.map Hit.cursor
  let person ← get `nested.actor
  let [a,b,c] ← [`nested.first,`nested.second,`nested.third].mapM get | none
  let owners ← [`nested.firstScope,`nested.secondScope,`nested.thirdScope].mapM get
  let frames ← owners.mapM (fun x => x.owningPredicateContent.toOption)
  let both ← get `nested.actions
  let later ← get `nested.laterScopes
  guard (frames.map (·.predicate.id) == [a.id,b.id,c.id] &&
    [a.id,b.id,c.id].eraseDups.length == 3 &&
    [a.identity,b.identity,c.identity] ==
      [some ⟨"fixture.intrans.wait"⟩,some ⟨"fixture.intrans.rest"⟩,some ⟨"fixture.intrans.leave"⟩] &&
    frames.all (fun frame => frame.subject.map (·.id) == some person.id && frame.object.isNone) &&
    frames.map (fun frame => frame.modal.bind Cursor.modality) == [none,some .power,none] &&
    both.owningPredicateContent.toOption.isNone && later.owningPredicateContent.toOption.isNone)
  let verbs ← (query words `words.lexicalWords).toOption.map Hit.cursor
  let nominal ← (query nouns `nouns.ordinaryWords).toOption.map Hit.cursor
  let vg ← verbs.projectedGroup
  let ng ← nominal.projectedGroup
  return vg.members.map Cursor.identity == [some ⟨"fixture.intrans.wait"⟩,some ⟨"fixture.intrans.rest"⟩] &&
    ng.members.map Cursor.identity == [some ⟨"fixture.intrans.paper"⟩,some ⟨"fixture.intrans.ink"⟩]).getD false
#guard articleOrdinals.editions.all checks

end NativeIntransitivePredicateScope



namespace NativeTransparentPredicateScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "transparent-predicate-scope" titled "Shared modal scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S common source 1 "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.trans.authority"⟩ => { explanation := "Overt common subject." }
    | VERB as frames
      | AUX "must" .aux => model modality : NKind := .duty => { explanation := "One actual auxiliary governs both actions." }
      | VERB
        | VERB
          | VERB "inspect" => model inspect : ObjectId := ⟨"fixture.trans.inspect"⟩ => { explanation := "First action." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.trans.records"⟩ => { explanation := "First local object." }
        | CCONJ "and"
        | VERB .conj
          | VERB "publish" => model publish : ObjectId := ⟨"fixture.trans.publish"⟩ => { explanation := "Second action." }
          | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.trans.notices"⟩ => { explanation := "Second local object." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `common then some ("1","authoritymustinspectrecordsandpublishnotices.") else none
  return ⟨id,⟨"fixture","transparent-pred",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `common) e).toOption
  let get := fun n => (query s n).toOption.map Hit.cursor
  let a ← get `common.inspect
  let b ← get `common.publish
  let owner ← get `common.frames
  let actor ← get `common.authority
  let records ← get `common.records
  let notices ← get `common.notices
  let modal ← get `common.modality
  let first ← a.predication.toOption
  let second ← b.predication.toOption
  guard (first.predicate.id != second.predicate.id && first.object.id != second.object.id &&
    first.predicate.identity == some ⟨"fixture.trans.inspect"⟩ &&
    second.predicate.identity == some ⟨"fixture.trans.publish"⟩ &&
    first.object.id == records.id && second.object.id == notices.id &&
    [first,second].all (fun p => p.subject.id == actor.id && p.modality == some .duty &&
      p.modal.map (·.id) == some modal.id) &&
    owner.owningPredicateContent.toOption.isNone)
  let [k1] ← (first.participationDemands (0 : Nat)).toOption | none
  let [k2] ← (second.participationDemands (0 : Nat)).toOption | none
  let actorId ← actor.identity
  for x in [FactStatus.established,.negated,.undetermined] do
    for y in [FactStatus.established,.negated,.undetermined] do
      let observations := [(k1,x),(k2,y)]
      let r1 ← k1.qualifiedParticipationReport .established actorId observations
      let r2 ← k2.qualifiedParticipationReport .established actorId observations
      guard (r1.observed == x && r2.observed == y)
  for key in [k1,k2] do
    let wrong ← key.qualifiedParticipationReport .established ⟨"fixture.trans.wrong"⟩ [(key,.established)]
    guard (wrong.applicability.and wrong.observed == .negated)
  let group ← a.parent?
  let parent ← group.parent?
  for (id,role) in [(modal.id,UD.DepRel.advmod),(parent.id,.xcomp)] do
    let changed := s.record.tree.rows.mapIdx fun i row =>
      if i == id then {row with grammar := {row.grammar with dependency := some role}} else row
    guard (!validate s s.record.site changed)
  return true).getD false
#guard articleOrdinals.editions.all checks

end NativeTransparentPredicateScope


namespace RetainedTypedRuleEffectScope
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "retained-typed-rule-effect-scope" titled "Retained typed rule scope" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial where
  | S closed source 1 "1"
    | NOUN .nsubj condition actor
      | NOUN "officers" => model actor : ObjectId := ⟨"fixture.effect.officers"⟩ => { explanation := "Actual condition holder." }
    | VERB
      | VERB as actions model governance := NKind.duty
        | VERB
          | VERB "review" => model review : ObjectId := ⟨"fixture.effect.review"⟩ => { explanation := "First duty." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.effect.records"⟩ => { explanation := "First target." }
        | PUNCT ","
        | VERB .conj
          | VERB "publish" => model publish : ObjectId := ⟨"fixture.effect.publish"⟩ => { explanation := "Second duty." }
          | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.effect.notices"⟩ => { explanation := "Second target." }
      | PUNCT ","
      | VERB .conj
        | VERB "avoid" => model purpose : NKind := .purpose => { explanation := "Local purpose, not an inferred duty." }
        | NOUN "delay" .obj => model delay : ObjectId := ⟨"fixture.effect.delay"⟩ => { explanation := "Purpose target." }

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `closed then some ("1","officersreviewrecords,publishnotices,avoiddelay")
    else none
  return ⟨id,⟨"fixture","typed-scope",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let closed ← (db.atEdition (fixture.key `closed) e).toOption
  let get := fun n => (query closed n).toOption.map Hit.cursor
  let a ← get `closed.review
  let b ← get `closed.publish
  let c ← get `closed.purpose
  let governing ← get `closed.governance
  let fa ← (a.predicateContentFor none).toOption
  let fb ← (b.predicateContentFor none).toOption
  let fc ← (c.predicateContentFor none).toOption
  guard (fa.modal.bind Cursor.modality == some .duty &&
    fb.modal.bind Cursor.modality == some .duty &&
    fa.modal.map (·.id) == some governing.id && fb.modal.map (·.id) == some governing.id &&
    fc.modal.bind Cursor.modality == some .purpose && fc.modal.map (·.id) == some c.id)
  let changed := closed.record.tree.rows.mapIdx fun i row =>
    if i == governing.id then {row with grammar := {row.grammar with dependency := some .advmod}} else row
  return !validate closed closed.record.site changed).getD false
#guard articleOrdinals.editions.all checks

-- A target-dependent function is not static author data. The closed rules above
-- must still elaborate and resolve in every edition; this otherwise valid
-- dependent source must be rejected specifically for its non-encodable model.
/--
error: failed to synthesize instance of type class
  Encode (ObjectId → NKind)

Hint: Type class instance resolution failures can be inspected with the `set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs in
formalized_article rejectedDependent retained_from .enactedinitial where
  | S dependent source 1 "2"
    | NOUN .nsubj condition actor
      | NOUN "officers" => model actor : ObjectId := ⟨"fixture.effect.officers"⟩ => { explanation := "Same condition holder." }
    | VERB as actions model governance : (ObjectId → NKind) := (fun choice => if choice == ⟨"fixture.effect.records"⟩ then .duty else .right)
      | VERB
        | VERB "review" => model review : ObjectId := ⟨"fixture.effect.review"⟩ => { explanation := "Actual action." }
        | NOUN "records" .obj => model choice : ObjectId := ⟨"fixture.effect.records"⟩ => { explanation := "Actual local dependent value." }
      | PUNCT ","
      | VERB .conj
        | VERB "publish" => model publish : ObjectId := ⟨"fixture.effect.publish"⟩ => { explanation := "Other actual action." }
        | NOUN "notices" .obj => model notices : ObjectId := ⟨"fixture.effect.notices"⟩ => { explanation := "Other target." }

end RetainedTypedRuleEffectScope

namespace NativeMixedStructuralRules
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel

edition_family for registered "native-mixed-structural-rules" titled "Mixed structural and conditional predicates" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S policy source 1 "1"
    | NOUN .nsubj condition actor
      | NOUN "authority" => model actor : ObjectId := ⟨"fixture.authority"⟩ => { explanation := "Shared observed subject." }
    | VERB
      | VERB as proposal
        | VERB "encourages" => model encourage : NKind := .other => { explanation := "Non-mandatory recommendation." }
        | NOUN "competition" .obj => model competition : ObjectId := ⟨"fixture.competition"⟩ => { explanation := "First target." }
      | CCONJ "and"
      | VERB .conj as awards
        | VERB "rewards" => model reward : NKind := .other => { explanation := "Independent reward." }
        | NOUN .obj .any as recipients condition
          | NOUN "workers" => model workers : ObjectId := ⟨"fixture.workers"⟩ => { explanation := "First eligible target." }
          | CCONJ "or"
          | NOUN "volunteers" .conj => model volunteers : ObjectId := ⟨"fixture.volunteers"⟩ => { explanation := "Second eligible target." }

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `policy then some ("1","authorityencouragescompetitionandrewardsworkersorvolunteers") else none
  return ⟨id,⟨"fixture","mixed-structural",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `policy) e).toOption
  let get := fun n => (query s n).toOption.map Hit.cursor
  let proposal ← get `policy.proposal
  let actor ← get `policy.actor
  let competition ← get `policy.competition
  let action ← get `policy.encourage
  let f ← proposal.owningPredicateContent.toOption
  let subject ← f.subject
  let subjectHead ← subject.nominalHead.toOption
  let subjectOwner ← actor.parent?
  guard (f.predicate.id == action.id && subjectHead.id == actor.id &&
    subject.id == subjectOwner.id && subject.node.row.grammar.dependency == some .nsubj &&
    subjectHead.identity == actor.identity &&
    f.object.map (·.id) == some competition.id && f.modal.bind Cursor.modality == some .other)
  let awards ← (query s `policy.awards).toOption
  let a ← get `policy.reward
  let awardFrame ← a.predication.toOption
  guard (awardFrame.modal.map (·.id) == some a.id &&
    awardFrame.modality == some .other && awardFrame.subject.id == subject.id)
  let targets ← awardFrame.targets.toOption
  let awardPlan ← (awards.cursor.predicationAssessment a).toOption
  guard (targets.map (·.head.identity) == [some ⟨"fixture.workers"⟩,some ⟨"fixture.volunteers"⟩])
  for sub in [FactStatus.established,.negated,.undetermined] do
    for target in [FactStatus.established,.negated,.undetermined] do
      let facts := fun name => if name == `policy.actor then sub
        else if name == `policy.workers then target else .negated
      guard ((awardPlan.evaluate facts).status == sub.and target)
  let plan ← (proposal.predicationAssessment action).toOption
  for status in [FactStatus.established,.negated,.undetermined] do
    let obs := plan.evaluate (fun name => if name == `policy.actor then status else .established)
    guard (obs.status == status && f.object.map (·.id) == some competition.id)
  let changed := s.record.tree.rows.mapIdx fun i row =>
    if i == proposal.id then {row with grammar := {row.grammar with dependency := some .obj}} else row
  return !validate s s.record.site changed).getD false
#guard articleOrdinals.editions.all checks

end NativeMixedStructuralRules

namespace NativeRetainedUnnumberedPredicate
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.LegalModel
edition_family for registered "native-retained-unnumbered-predicate" titled "One version-selected predicate source" where
  enacted ("initial",20260101)
  amended ("later",20270101)
formalized_article fixture retained_from .enactedinitial source 1 where
  | S variant source "1"
    | NOUN "authority" .nsubj => model authority : ObjectId := ⟨"fixture.retained.actor"⟩ => { explanation := "Actual authority." }
    | VERB as frame
      | AUX "must" .aux => model norm : NKind := .duty => { explanation := "Actual effect." }
      | VERB "assess" => model assess : ObjectId := ⟨"fixture.retained.assess"⟩ => { explanation := "Actual head." }
      | NOUN .obj
        | NOUN "records" => model records : ObjectId := ⟨"fixture.retained.records"⟩ => { explanation := "Both editions." }
        | CCONJ "and" retained_from .amendedlater
        | NOUN "notices" .conj retained_from .amendedlater =>
            model notices : ObjectId := ⟨"fixture.retained.notices"⟩ => { explanation := "Actual amendment." }
    | PUNCT "."

private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let (p,quote) ← if id == fixture.key `variant then some ("1",if e == .amendedlater then "authoritymustassessrecordsandnotices." else "authoritymustassessrecords.") else none
  return ⟨id,⟨"fixture","retained-predicate",1,[← p.toNat?]⟩,.paragraph p,
    LawSource.SourceText.inEdition ref 1 p quote⟩
private def db : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← articleOrdinals.editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture]).toOption

private def checks (e : Edition) : Bool := (show Option Bool from do
  let db ← db
  let s ← (db.atEdition (fixture.key `variant) e).toOption
  let get := fun n => (query s n).toOption.map Hit.cursor
  let owner ← get `variant.frame
  let action ← get `variant.assess
  let actor ← get `variant.authority
  let frame ← owner.owningPredicateContent.toOption
  let direct ← action.predication.toOption
  let tr ← frame.transitive.toOption
  let actual ← tr.targets.toOption
  let lexical ← direct.targets.toOption
  let expected := if e == .amendedlater then
    [some ⟨"fixture.retained.records"⟩,some ⟨"fixture.retained.notices"⟩]
    else [some ⟨"fixture.retained.records"⟩]
  return (frame.predicate.identity == some ⟨"fixture.retained.assess"⟩ &&
    frame.modal.bind Cursor.modality == some .duty &&
    frame.subject.map (·.id) == some actor.id && direct.predicate.id == frame.predicate.id &&
    actual.map (·.head.identity) == expected && lexical.map (·.head.identity) == expected)).getD false
#guard articleOrdinals.editions.all checks
#guard (show Option Bool from do
  let db ← db
  let a ← (db.atEdition (fixture.key `variant) .enactedinitial).toOption
  let b ← (db.atEdition (fixture.key `variant) .amendedlater).toOption
  return a.record.tree.index.text != b.record.tree.index.text &&
    validate a a.record.site a.record.tree.rows && validate b b.record.site b.record.tree.rows &&
    !validate a a.record.site b.record.tree.rows && !validate b b.record.site a.record.tree.rows).getD false

end NativeRetainedUnnumberedPredicate

namespace NativeRetainedNormativeAlternatives
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.Objects CnLaw.Organization CnLaw.LegalModel
edition_family for registered "native-retained-normative-alternatives" titled "Native retained normative alternatives" where
  enacted ("initial",20260101)
  amended ("later",20270101)

formalized_article fixture retained_from .enactedinitial where
  | S selected source 1 "1"
    | NOUN .nsubj through .enactedinitial condition applicants
      | NOUN "Applicants " => model applicants : ObjectId := ⟨"fixture.applicants"⟩ => { explanation := "Initial actual subject." }
    | NOUN .nsubj retained_from .amendedlater condition members
      | NOUN "Members " => model members : ObjectId := ⟨"fixture.members"⟩ => { explanation := "Later actual subject." }
    | VERB through .enactedinitial
      | VERB "have " => model ascription : NormativeAscription := .ascribes => { explanation := "The initial right is nominally ascribed." }
      | NOUN .obj
        | NOUN "a right " => model nominalRight : NKind := .right => { explanation := "Actual right." }
        | VERB .adjunction .acl
          | PART "to " .mark
          | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.inspect"⟩ => { explanation := "Actual content." }
          | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.records"⟩ => { explanation := "Actual target." }
    | VERB retained_from .amendedlater
      | AUX "may " .aux => model directRight : NKind := .right => { explanation := "Later right expressed by an auxiliary." }
      | VERB "inspect " => model action := selected.inspect => { explanation := "Same content in a different actual occurrence." }
      | NOUN "records" .obj => model target := selected.records => { explanation := "Same target." }
    | PUNCT "."

-- At one actual nominal source, a named legal position can carry both its
-- independent stable identity and its normative modality. The generated
-- normative projection retains the identity, not an extra authored model.
formalized_article namedPositions retained_from .enactedinitial where
  | S positions source 4 "1"
    | NOUN "Holder " .nsubj => model holder : ObjectId := ⟨"fixture.position.holder"⟩ => { explanation := "Actual holder." }
    | VERB as governingFrame
      | VERB "has " => model ascription : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | NOUN
          | NOUN "right " => model right : NamedNormativePosition :=
              { identity := ⟨"fixture.position.right"⟩, kind := .right } => { explanation := "A named right." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "inspect " => model inspect : ObjectId := ⟨"fixture.position.inspect"⟩ => { explanation := "Actual right content." }
            | NOUN "records" .obj => model records : ObjectId := ⟨"fixture.position.records"⟩ => { explanation := "Actual object." }
        | PUNCT ", "
        | NOUN .conj
          | NOUN "duty " => model duty : NamedNormativePosition :=
              { identity := ⟨"fixture.position.duty"⟩, kind := .duty } => { explanation := "An independent named duty." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "preserve " => model preserve : ObjectId := ⟨"fixture.position.preserve"⟩ => { explanation := "Actual duty content." }
            | NOUN "records" .obj => model preserved := positions.records => { explanation := "Actual object." }
        | CCONJ " and "
        | NOUN .conj
          | NOUN "power " => model authority : NamedNormativePosition :=
              { identity := ⟨"fixture.position.power"⟩, kind := .power } => { explanation := "An independent named power." }
          | VERB .adjunction .acl
            | PART "to " .mark
            | VERB "decide " => model decide : ObjectId := ⟨"fixture.position.decide"⟩ => { explanation := "Actual power content." }
            | NOUN "matters" .obj => model matters : ObjectId := ⟨"fixture.position.matters"⟩ => { explanation := "Actual object." }

-- A direct auxiliary and nominal ascription competing in the same
-- selected edition are not two mutually exclusive historical readings.
formalized_article conflict retained_from .enactedinitial where
  | S conflicting source 1 "2"
    | NOUN .nsubj condition holder
      | NOUN "Applicants " => model holder := selected.applicants => { explanation := "Actual subject." }
    | VERB
      | AUX "may " .aux through .enactedinitial => model modality : NKind := .right => { explanation := "Conflicting direct effect." }
      | VERB "have " => model ascription : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
      | NOUN .obj
        | NOUN "a right " => model nominalRight : NKind := .right => { explanation := "Ascribed right." }
        | VERB .adjunction .acl
          | PART "to " .mark
          | VERB "inspect " => model inspect := selected.inspect => { explanation := "Actual content." }
          | NOUN "records" .obj => model records := selected.records => { explanation := "Actual target." }
    | PUNCT "."

-- A prohibition of coercion must not be transformed into a prohibition
-- of the complementary subject's choice. The same grammar also supports
-- a true modal head (no independent event), whose complement is its scope.
formalized_article complementBoundary retained_from .enactedinitial where
  | S independentEvent source 3 "1"
    | NOUN "Authority " .nsubj => model authority : ObjectId := ⟨"fixture.scope.authority"⟩ => { explanation := "Governing participant." }
    | VERB as governingFrame
      | AUX "must not " .aux => model ban : NKind := .prohibition => { explanation := "Prohibition of the governing act." }
      | VERB "force " => model force : ObjectId := ⟨"fixture.scope.force"⟩ => { explanation := "Independent governing action." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen : ObjectId := ⟨"fixture.scope.citizen"⟩ => { explanation := "Independent complementary participant." }
        | VERB
          | VERB "choose " => model choose : ObjectId := ⟨"fixture.scope.choose"⟩ => { explanation := "Subordinate choice, not the governing prohibition." }
          | NOUN "belief" .obj => model belief : ObjectId := ⟨"fixture.scope.belief"⟩ => { explanation := "Choice object." }
  | S operatorHead source 3 "2"
    | NOUN "Authority " .nsubj => model authority := independentEvent.authority => { explanation := "Governing participant." }
    | VERB as governingFrame
      | VERB "permits " => model permit : NKind := .permission => { explanation := "Here the actual lexical head denotes the permission, not an independent event." }
      | S .ccomp
        | NOUN "citizen " .nsubj => model citizen := independentEvent.citizen => { explanation := "Holder of the permitted conduct." }
        | VERB
          | VERB "choose " => model choose := independentEvent.choose => { explanation := "Actual permitted content." }
          | NOUN "belief" .obj => model belief := independentEvent.belief => { explanation := "Actual choice object." }


private def editions : List Edition := [.enactedinitial,.amendedlater]

-- Independently supplied, fixed printed sources. Each selected edition
-- must match its complete text and program, not just a text digest.
private def pin (id : ProvisionId) (e : Edition) : Option Site := do
  let ref ← editionFamily.reference? e
  let initial := e == .enactedinitial
  let (article,para,text) ←
    if id == fixture.key `selected then
      some (1,"1",if initial then "Applicants have a right to inspect records." else "Members may inspect records.")
    else if id == conflict.key `conflicting then
      some (1,"2",if initial then "Applicants may have a right to inspect records." else "Applicants have a right to inspect records.")
    else if id == namedPositions.key `positions then
      some (4,"1","Holder has right to inspect records, duty to preserve records and power to decide matters")
    else if id == complementBoundary.key `independentEvent then
      some (3,"1","Authority must not force citizen choose belief")
    else if id == complementBoundary.key `operatorHead then
      some (3,"2","Authority permits citizen choose belief")
    else none
  return ⟨id,⟨"fixture","normative-alternatives-digest",article,[← para.toNat?]⟩,.paragraph para,
    LawSource.SourceText.inEdition ref article para text⟩

private def archive : Option (Registry Edition) :=
  (registry editionFamily.reference? (fun id ref => do
    let e ← editions.find? (fun e => editionFamily.reference? e == some ref)
    pin id e) pin [fixture,namedPositions,conflict,complementBoundary]).toOption

private def loc {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

-- Mutating an actual source row never authorizes the altered source.
-- Also independently rerun the same structural reader over the re-certified
-- counterfeit rows, so failure is not merely a missing certificate.
private def altered {db : Registry Edition} {key : ProvisionId} (s : Selected db key)
    (rows : CnLaw.Syntax.Static.Program Label Bindings)
    (check : {db' : Registry Edition} → Selected db' key → Option Bool) : Option Bool := do
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text && !validate s s.record.site rows)
  let alternate (id : ProvisionId) (e : Edition) : Except Failure (CnLaw.Syntax.Static.Record Label Bindings) :=
    if id == key && e == s.edition then .ok ⟨s.record.site,tree⟩ else db.record id e
  let edited : Registry Edition := {db with record := alternate}
  let selected ← (edited.atEdition key s.edition).toOption
  return check selected != some true

private def holderId (e : Edition) : ObjectId :=
  if e == .enactedinitial then ⟨"fixture.applicants"⟩ else ⟨"fixture.members"⟩

-- Both legal ways of expressing a right use their actual lexical
-- occurrence and the same shared source condition interpreter.
private def selectedCheck {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Option Bool := do
  let root ← (query s `selected).toOption
  let initial := s.edition == .enactedinitial
  let holder := holderId s.edition
  let verb ← loc s (if initial then `selected.inspect else `selected.action)
  let holderCursor ← if initial then do
      let a ← (root.cursor.ascribedAction verb).toOption
      guard (a.position.kind == .right && a.subject.isNone && a.predicate.id == verb.id)
      let obj ← a.object
      guard ((← obj.nominalHead.toOption).identity == some ⟨"fixture.records"⟩)
      pure a.position.holder
    else do
      let p ← verb.predication.toOption
      guard (p.modality == some .right && p.predicate.id == verb.id &&
        (← p.object.nominalHead.toOption).identity == some ⟨"fixture.records"⟩ &&
        root.cursor.ascriptions.isNone)
      pure p.subject
  let h ← holderCursor.nominalHead.toOption
  guard (h.identity == some holder && holderCursor.node.row.grammar.dependency == some .nsubj &&
    verb.identity == some ⟨"fixture.inspect"⟩)
  let person : ObjectId := ⟨"fixture.case.holder"⟩
  let d ← (root.locatedConditionDemands (0 : Nat) person).toOption
  let [(name,k)] := d.demands | none
  guard (name == (if initial then `selected.applicants else `selected.members) &&
    k.occurrence == holderCursor.id && k.role == .qualifiedMembership person ⟨h.id,holder⟩ [])
  return [FactStatus.established,.negated,.undetermined].all fun status =>
    d.evaluate .established [(k,status)] == status

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (fixture.key `selected) e).toOption
  selectedCheck s).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (fixture.key `selected) e).toOption
  let rows := s.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .nsubj then
      {row with grammar := {row.grammar with dependency := some .obj}} else row
  altered s rows selectedCheck).getD false

private def namedCheck {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Option Bool := do
  let root ← loc s `positions
  let actual ← root.ascriptions
  let activities ← actual.mapM fun p => do
    let [acl] ← (p.nominal.nominalDependents (· == .acl)).toOption | none
    let [content] ← acl.relativePredications.toOption | none
    guard content.subject.isNone
    return content.predicate.identity
  return actual.map (·.kind) == [.right,.duty,.power] &&
    actual.map (·.nominal.identity) ==
      [some ⟨"fixture.position.right"⟩,some ⟨"fixture.position.duty"⟩,some ⟨"fixture.position.power"⟩] &&
    actual.map (fun p => p.nominal.binding.bind (·.referent)) ==
      [some (.object ⟨"fixture.position.right"⟩),some (.object ⟨"fixture.position.duty"⟩),
       some (.object ⟨"fixture.position.power"⟩)] &&
    activities == [some ⟨"fixture.position.inspect"⟩,some ⟨"fixture.position.preserve"⟩,some ⟨"fixture.position.decide"⟩]

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (namedPositions.key `positions) e).toOption
  namedCheck s).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (namedPositions.key `positions) e).toOption
  let right ← loc s `positions.right
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) =>
    if i == right.id then {row with value := row.value.map (List.map fun payload =>
      if payload.declaration == some `positions.right then {payload with meaning := none} else payload)}
    else row
  altered s rows (fun edited => do
    let some actual := loc edited `positions.right | return true
    let some root := loc edited `positions | return true
    return actual.identity != some ⟨"fixture.position.right"⟩ ||
      root.ascriptions.isSome)).getD false

private def conflictCheck (e : Edition) : Option Bool := do
  let db ← archive
  let s ← (db.atEdition (conflict.key `conflicting) e).toOption
  let root ← loc s `conflicting
  let verb ← loc s `conflicting.inspect
  let nominal := root.ascriptions.isSome
  let action := (root.ascribedAction verb).toOption.isSome
  guard (nominal == action)
  return nominal

#guard conflictCheck .enactedinitial == some false
#guard conflictCheck .amendedlater == some true

private def independentCheck {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) : Option Bool := do
  let force ← loc s `independentEvent.force
  let host ← (force.predicateContentFor none).toOption
  let subject ← host.subject
  let [choice] ← force.clausalComplement.toOption | none
  let citizen ← choice.subject
  return host.modal.bind Cursor.modality == some .prohibition &&
    host.predicate.identity == some ⟨"fixture.scope.force"⟩ &&
    subject.identity == some ⟨"fixture.scope.authority"⟩ &&
    choice.predicate.identity == some ⟨"fixture.scope.choose"⟩ &&
    citizen.identity == some ⟨"fixture.scope.citizen"⟩

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (complementBoundary.key `independentEvent) e).toOption
  independentCheck s).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (complementBoundary.key `operatorHead) e).toOption
  let verb ← loc s `operatorHead.choose
  let content ← verb.predication.toOption
  let governor ← content.governor
  let permit ← loc s `operatorHead.permit
  return content.modality == some .permission && governor.operator.id == permit.id &&
    content.predicate.identity == some ⟨"fixture.scope.choose"⟩ &&
    content.subject.identity == some ⟨"fixture.scope.citizen"⟩ &&
    governor.principal.bind Cursor.identity == some ⟨"fixture.scope.authority"⟩).getD false

#guard editions.all fun e => (show Option Bool from do
  let db ← archive
  let s ← (db.atEdition (complementBoundary.key `independentEvent) e).toOption
  let rows := s.record.tree.rows.map fun row =>
    if row.grammar.dependency == some .ccomp then
      {row with grammar := {row.grammar with dependency := some .obj}} else row
  altered s rows independentCheck).getD false

end NativeRetainedNormativeAlternatives
