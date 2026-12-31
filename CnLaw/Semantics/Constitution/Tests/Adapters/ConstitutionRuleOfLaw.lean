-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Predication
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Semantics.Constitution.«0-Preamble».«001-HistoricalOrigins»
import CnLaw.Semantics.Constitution.«0-Preamble».«005-NewDemocraticRevolution»
import CnLaw.Semantics.Constitution.«0-Preamble».«006-SocialistTransformation»
import CnLaw.Semantics.Constitution.«0-Preamble».«011-EthnicRelations»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
open CnLawNormVerify CnLawNormVerify.ArticleAlignment CnLaw.Syntax.Static
open CnLaw.Objects CnLaw.Organization GeneralPrinciple EthnicRelations RuleOfLaw

def inputs := [CnLaw.Semantics.Constitution.Preamble.Paragraph05.preamble, CnLaw.Semantics.Constitution.Preamble.Paragraph06.preamble, CnLaw.Semantics.Constitution.Preamble.Paragraph13.preamble,article1,article4,article5]
private def id5 (name : String) : ObjectId := ⟨"cn.constitution.art5." ++ name⟩

variable {db : Registry Edition} {key : ProvisionId} {s : Selected db key}

private def word (s : Selected db key) (name : Lean.Name) : Option (Cursor s) := do
  return (← (query s name).toOption).cursor

private def universal (s : Selected db key) (owner : Lean.Name) (fields : List Lean.Name) :
    Option Unit := do
  for name in fields do
    guard ((← (← word s (owner ++ name)).binding).meaning == some (.quantifier .universal))

def govern (root : Cursor s) (kind : NKind) : Option Norm := do
  let [state,tasks,_] ← root.children | none
  let [implement,_,build] ← tasks.children | none
  let [first,governing] ← implement.children | none
  let [ground,governed] ← governing.children | none
  let [verb,target] ← governed.children | none
  let [second,goal] ← build.children | none
  let [socialist,category] ← goal.children | none
  let [law,head] ← category.children | none
  guard ((← state.objectId.toOption) == ⟨"cn-prc"⟩ &&
    state.node.row.grammar.dependency == some .nsubj &&
    first.identity == some (id5 "implementRuleOfLaw") &&
    governing.node.row.grammar.dependency == some .xcomp &&
    ground.node.row.grammar.dependency == some .obl &&
    (← ground.role .obl).identity == some (id5 "governanceLegalBasis") &&
    verb.identity == some (id5 "governUnderLaw") &&
    target.node.row.grammar.dependency == some .obj && target.identity == some ⟨"cn-prc"⟩ &&
    build.node.row.grammar.dependency == some .conj &&
    second.identity == some (id5 "buildRuleOfLawState") &&
    goal.node.row.grammar.dependency == some .obj &&
    (← socialist.objectId.toOption) == ⟨"cn.constitution.socialism"⟩ &&
    [socialist,law].all (·.node.row.grammar.dependency == some .compound) &&
    law.identity == some (id5 "ruleOfLawStateKind") &&
    head.identity == some (id5 "socialistRuleOfLawState"))
  simplePredication root kind

def maintain (root : Cursor s) (kind : NKind) : Option Norm := do
  let [state,predicate,_] ← root.children | none
  let [act,obj] ← predicate.children | none
  let group ← obj.projectedGroup
  guard (state.node.row.grammar.dependency == some .nsubj &&
    (← state.objectId.toOption) == ⟨"cn-prc"⟩ && act.modality == some .duty &&
    obj.node.row.grammar.dependency == some .obj &&
    group.members.mapM Cursor.identity == some [id5 "legalSystemUnity",id5 "legalSystemDignity"])
  for member in group.members do
    let [scope] ← group.modifiersFor member | none
    let [system,_] ← scope.children | none
    let [qualifier,head] ← system.children | none
    guard (scope.node.row.grammar.dependency == some .nmod &&
      qualifier.node.row.grammar.dependency == some .compound &&
      (← qualifier.objectId.toOption) == ⟨"cn.constitution.socialism"⟩ &&
      head.identity == some (id5 "socialistLegalSystem"))
  simplePredication root kind

private def distributed (root : Cursor s) (kind : NKind) : Option Norm := do
  let [subject,predicate,stop] ← root.children | none
  let each :: rest ← predicate.children | none
  guard (each.spelling == "都" && stop.spelling == "。" && !rest.isEmpty &&
    (← each.binding).meaning == some (.quantifier .universal))
  return {
    kind, who := subject.spelling, what := String.join (rest.map Cursor.spelling),
    quote := root.spelling }

def superior (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `constitutionalSupremacy
  universal s owner [`quantified,`each]
  let [subject,predicate,_] ← root.children | none
  let [_,instruments] ← subject.children | none
  let group ← instruments.coordination
  let [_,admin,localRule] := group.members | none
  let [first,_] ← admin.children | none
  let [second,_] ← localRule.children | none
  let [_,modal,verb] ← predicate.children | none
  let [oblique,_,action] ← verb.children | none
  let [_,constitution] ← oblique.children | none
  let kinds : List ObjectId := [⟨"cn.legal.nationalLaw"⟩,
    ⟨"cn.legal.administrativeRegulation"⟩,⟨"cn.legal.localRegulation"⟩]
  guard (subject.node.row.grammar.dependency == some .nsubj &&
    first.node.row.grammar.dependency == some .compound &&
    first.identity == some (id5 "administrativeScope") &&
    second.node.row.grammar.dependency == some .amod &&
    second.identity == some (id5 "localScope") &&
    oblique.node.row.grammar.dependency == some .obl &&
    (← verb.head).id == action.id && action.node.row.grammar.dependency.isNone &&
    constitution.identity == some ((⟨"cn.constitution"⟩ : ObjectId)) &&
    modal.modality == some .prohibition && action.identity == some (id5 "constitutionalConflict"))
  let heads ← group.members.mapM (·.nominalHead.toOption)
  guard (heads.mapM Cursor.identity == some kinds)
  let plan ← (interpret (← (query s owner).toOption)).toOption
  for instrument in heads do
    for observed in [FactStatus.established,.undetermined,.negated] do
      let facts : Facts := fun field =>
        if field == owner ++ `conflict then observed
        else FactStatus.ofBool ((word s field).map (·.id) == some instrument.id)
      guard (plan.evaluate facts == observed)
  distributed root kind

private def sources (law : Cursor s) : Option Unit := do
  let [constitution,_,laws] ← law.children | none
  let link ← (constitution.resolve `constitutionalSupremacy.constitutionTerm).toOption
  guard (link.targetKey == article5.key `constitutionalSupremacy &&
    link.origin.identity == some ((⟨"cn.constitution"⟩ : ObjectId)) && laws.identity == some (id5 "complianceLaws"))

def comply (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `complianceDuty
  universal s owner [`publicScope,`partyScope,`associationScope,`unitScope,`quantified]
  let [subject,predicate,_] ← root.children | none
  let [publicBodies,_,civilBodies,_,organizations] ← subject.children | none
  let [_,organs,_,forces] ← publicBodies.children | none
  let [country,head] ← organs.children | none
  let [parties,_,associations] ← civilBodies.children | none
  let [_,party] ← parties.children | none
  let [_,association] ← associations.children | none
  let [_,units] ← organizations.children | none
  let [constituents,unit] ← units.children | none
  let [_,modal,act,law] ← predicate.children | none
  sources law
  guard (country.node.row.grammar.dependency == some .compound &&
    (← organs.nominalHead.toOption).id == head.id && country.identity == some ⟨"cn-prc"⟩ &&
    [head,forces,party,association,unit].mapM Cursor.identity == some
      [⟨"cn.category.stateOrgans"⟩,⟨"cn.category.armedForces"⟩,
        ⟨"cn.category.politicalParties"⟩,⟨"cn.category.socialAssociations"⟩,
        ⟨"cn.category.enterpriseAndInstitutionOrganizations"⟩] &&
    (← constituents.children).filterMap Cursor.identity ==
      [(⟨"cn.category.enterpriseOrganization"⟩ : ObjectId),(⟨"cn.category.institutionOrganization"⟩ : ObjectId)] &&
    modal.modality == some .duty && act.identity == some (id5 "complyWithLaw"))
  distributed root kind

def pursue (root : Cursor s) (kind : NKind) : Option Norm := do
  universal s `accountability [`quantified]
  let [subject,comma,predicate,stop] ← root.children | none
  let [_,modifier,conduct] ← subject.children | none
  let [violate,law,_] ← modifier.children | none
  sources law
  let [modal,verb] ← predicate.children | none
  let [_,act] ← verb.children | none
  guard (comma.spelling == "，" && stop.spelling == "。" && modal.modality == some .duty &&
    violate.identity == some (id5 "violatesApplicableLaw") && act.identity == some (id5 "pursueAccountability"))
  for member in (← law.coordination).members do
    let matched ← (law.evaluateMembers fun c => FactStatus.ofBool (c.id == member.id)).toOption
    guard (matched == .established &&
      (conduct.sameObject (some ⟨"case"⟩) (some ⟨"case"⟩)).toOption == some .established &&
      (conduct.sameObject (some ⟨"case"⟩) (some ⟨"other"⟩)).toOption == some .negated)
  return { kind, who := subject.spelling, what := predicate.spelling, quote := root.spelling }

def noExemption (root : Cursor s) (kind : NKind) : Option Norm := do
  let owner := `noPrivilege
  universal s owner [`subjects,`each]
  let [subject,predicate,_] ← root.children | none
  let [_,actors] ← subject.children | none
  let group ← actors.coordination
  let [_,modal,possess,obj] ← predicate.children | none
  let [qualifier,privileged] ← obj.children | none
  let [exceeds,law,_] ← qualifier.children | none
  sources law
  guard (subject.node.row.grammar.dependency == some .nsubj &&
    group.members.mapM Cursor.identity == some [id5 "organizations",id5 "persons"] &&
    modal.modality == some .prohibition && possess.identity == some (id5 "holdsPrivilege") &&
    obj.node.row.grammar.dependency == some .obj && privileged.identity == some (id5 "extraLegalPrivilege") &&
    qualifier.node.row.grammar.dependency == some .acl &&
    exceeds.identity == some (id5 "exceedsConstitutionAndLaws") &&
    law.node.row.grammar.dependency == some .obj)
  let plan ← (interpret (← (query s owner).toOption)).toOption
  for who in group.members do
    for observed in [FactStatus.established,.negated,.undetermined] do
      let facts : Facts := fun field =>
        if field == owner ++ `privilege then observed
        else FactStatus.ofBool ((word s field).map (·.id) == some who.id)
      guard (plan.evaluate facts == observed)
  distributed root kind

def reviewInputs : List Author := registered_articles%

def governance : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `ruleOfLawState
    [`ruleOfLawState.principle] .purpose govern⟩

def unity : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `legalUnity
    [`legalUnity.modality] .duty maintain⟩

def supremacy : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `constitutionalSupremacy
    [`constitutionalSupremacy.modality] .prohibition superior⟩

def compliance : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `complianceDuty
    [`complianceDuty.modality] .duty comply⟩

def pursuit : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `accountability
    [`accountability.modality] .duty pursue
    (.discrepancy .penalty "违反宪法和法律的行为")⟩

def privilege : CheckedSentence.Binding Edition :=
  ⟨article5,reviewed2018 reviewInputs article5 `noPrivilege
    [`noPrivilege.modality] .prohibition noExemption⟩

#guard governance.describe.isSome
#guard unity.describe.isSome
#guard supremacy.describe.isSome
#guard compliance.describe.isSome
#guard pursuit.describe.isSome
#guard privilege.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionRuleOfLaw
