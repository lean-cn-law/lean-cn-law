import CnLaw.Kernel.Syntax.Query.SourceQueries.QualifiedCases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
namespace TemporalNominalReference
open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel CnLaw.Organization
edition_family for registered "temporal-nominal-reference" titled "Actual temporal event and distinct referent" where
  enacted ("initial",20260101)
formalized_article fixture retained_from .enactedinitial where
  | S conduct source 1 "1" model restraint
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model operator : ObjectId := ⟨"fixture.operator"⟩ => { explanation := "Actual holder category." }
    | ADP .adjunction .obl
      | ADP "during", { explanation := "Actual temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model timing : PredicativeNominalContent := .duringEvent => { explanation := "Actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model useAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Actual temporal action." }
          | NOUN .obj
            | NOUN "permit" => model permit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "First type." }
            | CCONJ "or"
            | NOUN "license" .conj => model license : ObjectId := ⟨"fixture.license"⟩ => { explanation := "Second type." }
    | VERB
      | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Actual prohibition." }
      | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Actual harm." }
      | NOUN .obj
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "First owner." }
            | CCONJ "and"
            | NOUN "community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second owner." }
          | NOUN "interests" => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "One target with two owner occurrences." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN .adjunction .nmod
            | NOUN
              | DET "other" .det => model distinct : ReferentConstraint := (.distinctFromDependency .nsubj) => { explanation := "Different from this actual grammatical subject." }
              | NOUN "operators" => model otherOperator := conduct.operator => { explanation := "Same category, independently selected referent." }
            , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
          | NOUN
            | ADJ .adjunction .amod
              | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Separate qualifier." }
              , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
            | NOUN
              | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First private target." }
              | CCONJ "and"
              | NOUN "freedoms" .conj => model freedoms : ObjectId := ⟨"fixture.freedoms"⟩ => { explanation := "Second private target." }

#guard conduct.restraint.predicate == some conduct.harm && conduct.restraint.modality? == some .prohibition
#guard (conduct.syntax.normativeFrameFor? ``conduct.restraint).any (fun n =>
  n.positions.map (·.modality.value) == [.prohibition] &&
  n.temporalPremises.length == 1 && n.temporalPremises.all (fun p =>
    p.source.declaration == ``conduct.timing && p.contents.map (·.predicate) == [some conduct.useAction] &&
    p.contents.all (fun f => f.membersAt? .obj == some [conduct.permit,conduct.license])))
#guard (conduct.restraint.argumentAt? .obj).any (fun a =>
  a.nominalFrames.map (·.head) == [conduct.interests,conduct.rights,conduct.freedoms] &&
  a.nominalFrames.all (fun f =>
    if f.head == conduct.interests then
      f.qualifications.map (·.modifier.value) == [conduct.state,conduct.community] && f.meanings.isEmpty
    else f.qualifications.map (fun q => (q.role,q.modifier.value)) == [(.amod,conduct.lawful),(.nmod,conduct.otherOperator)] &&
      f.meanings.any (fun m => m.role == .det && m.governed.value == conduct.otherOperator &&
        m.modifier.meaning == some (.referentConstraint (.distinctFromDependency .nsubj)))))
-- Old unconditioned contract must not bypass the actual event premise.
#guard
  let facts : NormativeMemberCase QualifiedNominalEvidence :=
    ⟨.established, ⟨⟨"fixture.person"⟩,fun _ _ => .established,fun _ _ _ => .established⟩,
      .dependency .obj,fun _ _ _ => .established⟩
  (conduct.restraint.query.evaluate facts).toOption.isNone

private def agent : ObjectId := ⟨"fixture.agent"⟩
private def victim : ObjectId := ⟨"fixture.victim"⟩
private def other : ObjectId := ⟨"fixture.other"⟩
private def caseFacts (kind target owner person : ObjectId) (scope event identity lawful injury : FactStatus)
    (inSameEvent : Bool := true) : ScopedQualifiedMemberCase where
  scope := scope
  holder := ⟨agent, fun _ _ => .undetermined, fun p a q =>
    if p == agent && a == conduct.operator && q == conduct.licensed then identity else .undetermined⟩
  temporal := some fun _ => some ⟨.dependency .obj,kind,fun p f m =>
    if inSameEvent && p.source.declaration == ``conduct.timing && f.predicate == some conduct.useAction &&
      m.value == some kind then event else .undetermined⟩
  memberRole := .obj
  qualifierRole := .nmod
  referent edge := if edge.modifier.value == conduct.otherOperator then some person else some edge.modifier.value
  identity _ edge actual := if edge.modifier.value == conduct.otherOperator then
      (if actual == victim || actual == agent then .established else .undetermined)
    else FactStatus.ofBool (actual == edge.modifier.value)
  qualification _ q actual := if q.modifier.value == conduct.lawful && actual == victim then lawful else .undetermined
  reference _ := none
  observe modality content edge actual :=
    if inSameEvent && modality.value == .prohibition && content.predicate == some conduct.harm &&
      edge.governed.value == target && actual == owner then injury else .undetermined

private def statuses : List FactStatus := [.established,.negated,.undetermined]
#guard [conduct.permit,conduct.license].all fun kind =>
  statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
    (conduct.restraint.query.evaluate (caseFacts kind conduct.rights victim victim .established event .established legal injury)).toOption.any
      (fun (due, reports) => due == event &&
        reports.map (fun r => (r.edge.governed.value,r.edge.modifier.value,r.status)) ==
          [(conduct.interests,conduct.state,event.and .undetermined),
           (conduct.interests,conduct.community,event.and .undetermined),
           (conduct.rights,conduct.otherOperator,(event.and legal).and injury),
           (conduct.freedoms,conduct.otherOperator,(event.and legal).and .undetermined)])
#guard statuses.all fun event => statuses.all fun legal => statuses.all fun injury =>
  (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.interests conduct.state victim .established event .established legal injury)).toOption.any
    (fun (due,reports) => due == event && (reports.take 2).map (·.status) == [event.and injury,event.and .undetermined])
#guard (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.rights agent agent .established .established .established .established .established)).toOption.any
  (fun (_,reports) => (reports.drop 2).all (·.status == .negated))
#guard (conduct.restraint.query.evaluate (caseFacts other conduct.rights victim victim .established .established .established .established .established)).toOption.any
  (fun (due,reports) => due == .negated && reports.all (·.status == .negated))
#guard (conduct.restraint.query.evaluate (caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established false)).toOption.any
  (fun (due,reports) => due == .undetermined && reports.all (·.observation == .undetermined))
-- Alter the source meaning without changing its text; a stale source query
-- cannot continue to assert the original temporal or referential semantics.
#guard
  [``conduct.timing,``conduct.distinct].all fun key =>
    let original := conduct.syntax
    let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
      let updated := if label.cat.fields.contains key then
        match label with
        | .terminal cat tok => .terminal { cat with payloads := cat.payloads.map fun payload =>
            if payload.declaration == (some key) then { payload with meaning := none } else payload } tok
        | _ => label
      else label
      RoseTree.node updated children
    original.components.map (·.text) == changed.components.map (·.text) &&
      (({ conduct.restraint.query with originCertificate := none, tree := changed }).evaluate
        (caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established)).toOption.isNone
formalized_article multipleFixture retained_from .enactedinitial where
  | S multiple source 1 "1" model restraint
    | NOUN .nsubj
      | ADJ "licensed" .amod => model licensed : ObjectId := ⟨"fixture.licensed"⟩ => { explanation := "Independent holder qualification." }
      | NOUN "operator" => model operator : ObjectId := ⟨"fixture.operator"⟩ => { explanation := "Actual holder category." }
    | ADP .adjunction .obl
      | ADP "during", { explanation := "Actual temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model timing : PredicativeNominalContent := .duringEvent => { explanation := "Actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model useAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Actual temporal action." }
          | NOUN .obj
            | NOUN "permit" => model permit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "First type." }
            | CCONJ "or"
            | NOUN "license" .conj => model license : ObjectId := ⟨"fixture.license"⟩ => { explanation := "Second type." }
    | ADP .adjunction .advmod
      | ADP "while", { explanation := "Independent temporal adposition." }
      | NOUN .obl
        | NOUN "time" => model secondTiming : PredicativeNominalContent := .duringEvent => { explanation := "Another actual event bounds applicability." }
        | VERB .adjunction .acl
          | VERB "using" => model secondAction : ObjectId := ⟨"fixture.use"⟩ => { explanation := "Same action identity, different occurrence." }
          | NOUN "permit" .obj => model secondPermit : ObjectId := ⟨"fixture.permit"⟩ => { explanation := "Same object identity, different occurrence." }
    | VERB
      | AUX "must not" .aux => model banKind : NKind := .prohibition => { explanation := "Actual prohibition." }
      | VERB "harm" => model harm : ObjectId := ⟨"fixture.harm"⟩ => { explanation := "Actual harm." }
      | NOUN .obj
        | NOUN
          | NOUN .adjunction .nmod
            | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "First owner." }
            | CCONJ "and"
            | NOUN "community" .conj => model community : ObjectId := ⟨"fixture.community"⟩ => { explanation := "Second owner." }
          | NOUN "interests" => model interests : ObjectId := ⟨"fixture.interests"⟩ => { explanation := "One target with two owner occurrences." }
        | CCONJ "and"
        | NOUN .conj
          | NOUN .adjunction .nmod
            | NOUN
              | DET "other" .det => model distinct : ReferentConstraint := (.distinctFromDependency .nsubj) => { explanation := "Different from this actual grammatical subject." }
              | NOUN "operators" => model otherOperator := multiple.operator => { explanation := "Same category, independently selected referent." }
            , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
          | NOUN
            | ADJ .adjunction .amod
              | ADJ "lawful" => model lawful : ObjectId := ⟨"fixture.lawful"⟩ => { explanation := "Separate qualifier." }
              , { description := "Applies to each protected right.", adjunctDistribution := .distributive }
            | NOUN
              | NOUN "rights" => model rights : ObjectId := ⟨"fixture.rights"⟩ => { explanation := "First private target." }
              | CCONJ "and"
              | NOUN "freedoms" .conj => model freedoms : ObjectId := ⟨"fixture.freedoms"⟩ => { explanation := "Second private target." }

#guard (multiple.syntax.normativeFrameFor? ``multiple.restraint).any fun n =>
  n.temporalPremises.map (·.source.declaration) == [``multiple.timing, ``multiple.secondTiming] &&
  (n.temporalPremises.map (·.source.source)).eraseDups.length == 2

#guard statuses.all fun first => statuses.all fun second =>
  let facts := caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established
  let facts := { facts with temporal := some (fun p =>
    if p.source.declaration == ``multiple.timing then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => first⟩ : TemporalNominalMemberEvidence)
    else if p.source.declaration == ``multiple.secondTiming then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => second⟩ : TemporalNominalMemberEvidence)
    else none) }
  (multiple.restraint.query.evaluate facts).toOption.any fun (due, _) => due == first.and second

#guard
  let facts := caseFacts conduct.permit conduct.rights victim victim .established .established .established .established .established
  let facts := { facts with temporal := some (fun p =>
    if p.source.declaration == ``multiple.timing then
      some (⟨.dependency .obj, multiple.permit, fun _ _ _ => .established⟩ : TemporalNominalMemberEvidence)
    else none) }
  (multiple.restraint.query.evaluate facts).toOption.any fun (due, _) => due == .undetermined

end TemporalNominalReference
