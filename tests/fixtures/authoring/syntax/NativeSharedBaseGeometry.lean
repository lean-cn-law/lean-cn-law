import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Source.EditionRegistry
import CnLaw.Kernel.Syntax.Tree.Qualification
import CnLaw.Kernel.Syntax.Tree.Relation
import CnLaw.Kernel.Syntax.Tree.Operations
import CnLaw.Kernel.Syntax.Tree.Audit

namespace SharedAdjunctNativeBase
open CnLaw CnLaw.Syntax CnLaw.Syntax.Static CnLaw.LegalModel CnLaw.Organization CnLaw.Objects

private def archive {E : Type} [DecidableEq E] (articles : List (Article E Label Bindings))
    (ref : E → Option CnLaw.Edition.Reference) (editions : List E)
    (printed : ProvisionId → E → Option (ArticleId × String × String)) : Option (Registry E) := do
  let pin := fun (id : ProvisionId) (e : E) => do
    let edition ← ref e
    let (number,paragraph,text) ← printed id e
    return (⟨id,⟨"fixture","fixture-digest",number,[← paragraph.toNat?]⟩,.paragraph paragraph,
      LawSource.SourceText.inEdition edition number paragraph text⟩ : Site)
  (registry ref (fun id r => do
    let e ← editions.find? (fun e => ref e == some r)
    pin id e) pin articles).toOption

private def field {E : Type} {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (name : Lean.Name) : Option (Cursor s) := (query s name).toOption.map (·.cursor)

private def edit {E : Type} [DecidableEq E] {db : Registry E} {key : ProvisionId} (s : Selected db key)
    (change : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry E) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => change i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : E) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
  return {db with record := replace}

namespace Local
edition_family for registered "native-shared-base-controls" titled "Synthetic role and enumeration controls" where
  enacted ("2020-01-01", 20200101)

private def nativePrinted : List (Lean.Name × Nat × String × String) := [
  (`actualScope,912,"2","法律规定范围"),
  (`modifierFrame, 922, "1", "actoraccording tobasisact"),
  (`derivedRelation, 910, "1", "甲实施事项关系"),
  (`missingSlots, 911, "1", "甲事项"),
  (`nominalFrames, 912, "1", "限定甲限定乙中心，法律规定"),
  (`payloads, 913, "1", "甲乙丙"),
  (`copularFrame, 914, "1", "办理为条件"),
  (`referenceFrame, 914, "2", "人员办理事项"),
  (`groupedFrames, 915, "1", "主体为基础、统分合"),
  (`nestedNominals, 916, "1", "领域人员的培训和考核制度")]

private def nativeSelected (a : Article Edition Label Bindings) (owner : Lean.Name) :
    Option (Σ db : Registry Edition, Selected db (a.key owner)) := do
  let pin := fun (id : ProvisionId) (edition : Edition) => do
    let ref ← articlePreparedWindows.referenceFor? edition
    let (_,n,p,text) ← nativePrinted.find? (fun (name,_,_,_) => a.key name == id)
    let number := ArticleId.ordinary n
    return (⟨id,⟨"fixture","fixture-digest",number,[← p.toNat?]⟩,.paragraph p,
      LawSource.SourceText.inEdition ref number p text⟩ : Site)
  let db ← (registry articlePreparedWindows.referenceFor? (fun id ref => do
    let edition ← articleOrdinals.editions.find? (fun e => articlePreparedWindows.referenceFor? e == some ref)
    pin id edition) pin [a]).toOption
  let selected ← (db.atEdition (a.key owner) .enacted2020).toOption
  return ⟨db,selected⟩

private def nativeField {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (name : Lean.Name) : Option (Cursor s) :=
  (query s name).toOption.map (·.cursor)

private def nativePath {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (path : List Nat) : Option (Cursor s) := do
  let root ← Cursor.at? s (s.record.tree.index.nodes.size-1)
  path.foldlM (fun c i => do (← c.children)[i]?) root

private def nativeEdit {db : Registry Edition} {key : ProvisionId}
    (s : Selected db key) (edit : Nat → Row Label Bindings → Row Label Bindings) : Option (Registry Edition) := do
  let rows := s.record.tree.rows.zipIdx.map fun (row,i) => edit i row
  let tree ← certify rows
  guard (tree.index.text == s.record.tree.index.text)
  let replace (k : ProvisionId) (atEdition : Edition) : Except Failure (Record Label Bindings) :=
    if k == key && atEdition == s.edition then .ok ⟨s.record.site,tree⟩ else db.record k atEdition
  return {db with record := replace}

formalized_article adverbialRoleFixture retained_from .enacted2020 where
  | S modifierFrame source 922 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Subject." }
    | VERB as basisFrame
      | ADP .adjunction .advmod
        | ADP "according to", { explanation := "A syntactic preposition." }
        | NOUN "basis" .obl => model basis : ObjectId := ⟨"fixture.basis"⟩ => { explanation := "Reference." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected adverbialRoleFixture `modifierFrame
  let head ← nativeField s `modifierFrame.act
  let basis ← nativeField s `modifierFrame.basis
  let owner ← nativeField s `modifierFrame.basisFrame
  let frame ← owner.owningPredicateContent.toOption
  let [adv] := frame.roleNodes | none
  let (_,body) ← adv.adposition .obl
  guard (frame.predicate.id == head.id && frame.object.isNone && body.id == basis.id &&
    adv.node.row.grammar.dependency == some .advmod &&
    head.objectId.toOption == some ⟨"fixture.act"⟩ && body.objectId.toOption == some ⟨"fixture.basis"⟩)
  let bad ← nativeEdit s (fun i row => if i == basis.id then
    {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition (adverbialRoleFixture.key `modifierFrame) .enacted2020).toOption
  let changedHead ← nativeField changed `modifierFrame.basisFrame
  let changedFrame ← changedHead.owningPredicateContent.toOption
  let [changedAdv] := changedFrame.roleNodes | none
  return changedAdv.id == adv.id && (changedAdv.adposition .obl).isNone).getD false

formalized_article derivedRelationArticle retained_from .enacted2020 where
  | S derivedRelation source 910 "1" model relation
    | NOUN "甲" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ =>
        { relationSlot := .participant ⟨"role.actor"⟩, explanation := "实际参与者" }
    | VERB "实施" => model action : ObjectId := ⟨"fixture.action"⟩ =>
        { relationSlot := .participant ⟨"role.action"⟩, explanation := "实际行为" }
    | NOUN "事项" .obj => model matter : ObjectId := ⟨"fixture.matter"⟩ =>
        { relationSlot := .participant ⟨"role.matter"⟩, explanation := "实际事项" }
    | NOUN "关系" => model relationId : ObjectId := ⟨"fixture.relation"⟩ =>
        { relationSlot := .identity, explanation := "关系身份" }

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected derivedRelationArticle `derivedRelation
  let root ← nativeField s `derivedRelation
  let reading : LegalModel.ConceptReading :=
    {source := s.record.site.source, methods := [.literal], conclusion := "synthetic relation", scopeNote := "actual named roles"}
  let relation ← (root.relation articlePreparedWindows CnLaw.TemporalValidity.dateClock reading).toOption
  guard (relation.history.id == ⟨"fixture.relation"⟩ && relation.matchesRoles
    [(⟨"role.actor"⟩,⟨"fixture.actor"⟩),(⟨"role.action"⟩,⟨"fixture.action"⟩),(⟨"role.matter"⟩,⟨"fixture.matter"⟩)])
  return true).getD false

formalized_article missingRelationSlots retained_from .enacted2020 where
  | S missingSlots source 911 "1" model relation
    | NOUN "甲" => model actor : CnLaw.Objects.ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Source identity without declared relation slot." }
    | NOUN "事项" => model matter : CnLaw.Objects.ObjectId := ⟨"fixture.matter"⟩ => { explanation := "Source identity without declared relation slot." }

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected missingRelationSlots `missingSlots
  let root ← nativeField s `missingSlots
  let reading : LegalModel.ConceptReading :=
    {source := s.record.site.source, methods := [.literal], conclusion := "synthetic relation", scopeNote := "missing semantic identity and roles"}
  return (root.relation articlePreparedWindows CnLaw.TemporalValidity.dateClock reading).toOption.isNone).getD false

formalized_article nominalFrameArticle retained_from .enacted2020 where
  | S nominalFrames source 912 "1"
    | NOUN as qualified
      | ADJ "限定甲" .amod => model firstQualifier : ObjectId := ⟨"fixture.firstQualifier"⟩ =>
          { explanation := "第一项修饰" }
      | NOUN "限定乙" .nmod => model secondQualifier : ObjectId := ⟨"fixture.secondQualifier"⟩ =>
          { explanation := "第二项修饰" }
      | NOUN "中心" => model head : ObjectId := ⟨"fixture.head"⟩ =>
          { explanation := "中心词" }
    | PUNCT "，"
    | NOUN as basis
      | NOUN "法律" .nmod => model instrument : ObjectId := ⟨"fixture.instrument"⟩ =>
          { explanation := "依据的法源" }
      | NOUN "规定" => model prescription : ObjectId := ⟨"fixture.prescription"⟩ =>
          { explanation := "实际规定" }

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected nominalFrameArticle `nominalFrames
  let qualified ← nativeField s `nominalFrames.qualified
  let head ← nativeField s `nominalFrames.head
  let first ← nativeField s `nominalFrames.firstQualifier
  let second ← nativeField s `nominalFrames.secondQualifier
  let (actual,mods) ← qualified.nominalStructure.toOption
  guard (actual.id == head.id && mods.map (·.id) == [first.id,second.id] &&
    mods.map (·.node.row.grammar.dependency) == [some .amod,some .nmod] &&
    (← nativePath s [0]).id == qualified.id && (← nativePath s [0,2]).id == head.id &&
    (← nativePath s [0,0]).id == first.id && (← nativePath s [0,1]).id == second.id &&
    actual.objectId.toOption == some ⟨"fixture.head"⟩ &&
    first.objectId.toOption == some ⟨"fixture.firstQualifier"⟩ &&
    second.objectId.toOption == some ⟨"fixture.secondQualifier"⟩ &&
    (qualified.nominalModifier .compound).toOption.any Option.isNone)
  let bad ← nativeEdit s (fun i row => if i == first.id then
    {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition (nominalFrameArticle.key `nominalFrames) .enacted2020).toOption
  let badRoot ← nativeField changed `nominalFrames.qualified
  return badRoot.nominalStructure.toOption.isNone).getD false

formalized_article namedPayloadArticle retained_from .enacted2020 where
  | S payloads source 913 "1"
    | NOUN model phraseObject : ObjectId := ⟨"fixture.phrase"⟩
      | NOUN "甲"
    | NOUN "乙" .nsubj => model categoryRef : ObjectRef :=
        (.category ⟨"fixture.system"⟩ ⟨"fixture.category"⟩) =>
          { explanation := "分类指称" }
    | NOUN model firstObject : ObjectId := ⟨"fixture.first"⟩ model secondObject : ObjectId := ⟨"fixture.second"⟩
      | NOUN "丙"

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected namedPayloadArticle `payloads
  let phrase ← nativeField s `payloads.phraseObject
  let category ← nativeField s `payloads.categoryRef
  let first ← nativeField s `payloads.firstObject
  let second ← nativeField s `payloads.secondObject
  guard ((← nativePath s [0]).id == phrase.id && (← nativePath s [1]).id == category.id &&
    (← nativePath s [2]).id == first.id && first.id == second.id &&
    phrase.objectId.toOption == some ⟨"fixture.phrase"⟩ &&
    category.objectReference.toOption == some (.category ⟨"fixture.system"⟩ ⟨"fixture.category"⟩) &&
    category.identity.isNone && phrase.id != second.id)
  guard (first.binding.isNone && !(phrase.node.row.value.getD []).any (fun b => b.declaration == some `payloads.secondObject))
  return first.node.row.value.any fun bindings =>
    bindings.any (fun b => b.declaration == some `payloads.secondObject &&
      b.identity == some ⟨"fixture.second"⟩)).getD false

formalized_article actualPredicateFrames retained_from .enacted2020 where
  | S copularFrame source 914 "1" model frame
    | S .csubj model conduct : ObjectId := ⟨"fixture.conduct"⟩
      | VERB "办理" => model lexicalAction : ObjectId := ⟨"fixture.innerAction"⟩ =>
          { explanation := "从句内部行为" }
    | AUX "为" .cop, { explanation := "系词，非独立对象" }
    | NOUN "条件" => model priority : ObjectId := ⟨"fixture.priority"⟩ =>
        { explanation := "名词谓词" }
  | S referenceFrame source 914 "2" model frame
    | NOUN "人员" .nsubj => model actor : ObjectRef :=
        (.category ⟨"fixture.identitySystem"⟩ ⟨"fixture.person"⟩) =>
          { explanation := "人员类别" }
    | VERB "办理" => model action : ObjectId := ⟨"fixture.action"⟩ =>
        { explanation := "行为" }
    | NOUN "事项" .obj => model target : ObjectId := ⟨"fixture.target"⟩ =>
        { explanation := "对象" }

#guard (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected actualPredicateFrames `copularFrame
  let root ← nativeField s `copularFrame
  let [frame] ← root.copularPredications.toOption | none
  let subject ← frame.subject
  let conduct ← nativeField s `copularFrame.conduct
  let priority ← nativeField s `copularFrame.priority
  guard (subject.id == conduct.id && frame.head.id == priority.id &&
    (← nativePath s [0]).id == conduct.id && (← nativePath s [2]).id == priority.id &&
    conduct.objectId.toOption == some ⟨"fixture.conduct"⟩ && priority.objectId.toOption == some ⟨"fixture.priority"⟩)
  let ⟨_,r⟩ ← nativeSelected actualPredicateFrames `referenceFrame
  let act ← nativeField r `referenceFrame.action
  let actor ← nativeField r `referenceFrame.actor
  let target ← nativeField r `referenceFrame.target
  let p ← act.predicateContentFor none |>.toOption
  guard (p.subject.map (·.id) == some actor.id && p.object.map (·.id) == some target.id &&
    actor.objectReference.toOption == some (.category ⟨"fixture.identitySystem"⟩ ⟨"fixture.person"⟩) &&
    actor.objectId.toOption.isNone && target.objectId.toOption == some ⟨"fixture.target"⟩)
  let bad ← nativeEdit s (fun i row => if i == conduct.id then
    {row with grammar.dependency := some .obj} else row)
  let changed ← (bad.atEdition (actualPredicateFrames.key `copularFrame) .enacted2020).toOption
  let badRoot ← nativeField changed `copularFrame
  return badRoot.copularPredications.toOption.all (fun frames => frames.all (·.subject.isNone))).getD false

formalized_article coordinatedPredicateFrames retained_from .enacted2020 where
  | S groupedFrames source 915 "1"
    | S as frames
      | S
        | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.groupActor"⟩ =>
            { explanation := "第一项主体" }
        | AUX "为" .cop, { explanation := "系词" }
        | NOUN "基础" => model basis : ObjectId := ⟨"fixture.groupBasis"⟩ =>
            { explanation := "名词谓词" }
      | PUNCT "、"
      | VERB .conj model integration : ObjectId := ⟨"fixture.integration"⟩
        | VERB as nestedModes
          | VERB "统" => model firstMode : ObjectId := ⟨"fixture.firstMode"⟩ =>
              { explanation := "从属并列成员" }
          | VERB "分" .conj => model secondMode : ObjectId := ⟨"fixture.secondMode"⟩ =>
              { explanation := "从属并列成员" }
        | VERB "合"

formalized_article nestedNominalScopes retained_from .enacted2020 where
  | S nestedNominals source 916 "1"
    | NOUN as target
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN "领域" .compound => model domain : ObjectId := ⟨"fixture.domain"⟩ =>
              { explanation := "领域限定人员" }
          | NOUN "人员" => model party : ObjectId := ⟨"fixture.party"⟩ =>
              { explanation := "制度覆盖对象" }
        | PART "的", { explanation := "人员限定制度" }
      | NOUN
        | NOUN .compound
          | NOUN "培训" => model training : ObjectId := ⟨"fixture.training"⟩ =>
              { explanation := "制度方面" }
          | CCONJ "和"
          | NOUN "考核" .conj => model evaluation : ObjectId := ⟨"fixture.evaluation"⟩ =>
              { explanation := "并列制度方面" }
        | NOUN "制度" => model arrangement : ObjectId := ⟨"fixture.arrangement"⟩ =>
            { explanation := "制度中心" }


formalized_article actualProvisionScope retained_from .enacted2020 where
  | S actualScope source 912 "2"
    | NOUN model inScope : SourceOperation := .inProvision
      | NOUN .adjunction
        | NOUN "法律" .nmod => model instrument : ObjectId := ⟨"fixture.instrument"⟩ => { explanation := "Actual source." }
        | NOUN "规定" => model prescription : ObjectId := ⟨"fixture.prescription"⟩ => { explanation := "Actual provision." }
      | NOUN "范围" => model scope : ObjectId := ⟨"scope"⟩ => { explanation := "Actual scope." }

private def scopeChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected nominalFrameArticle `nominalFrames
  let qualified ← nativeField s `nominalFrames.qualified
  let basis ← nativeField s `nominalFrames.basis
  guard (qualified.provisionScope.toOption.isNone && basis.provisionScope.toOption.isNone)
  let ⟨_,r⟩ ← nativeSelected actualProvisionScope `actualScope
  let root ← nativeField r `actualScope.inScope
  let actual ← root.provisionScope.toOption
  let .ok status := actual.evaluate (fun law rule scope =>
    if law == ⟨"fixture.instrument"⟩ && rule == ⟨"fixture.prescription"⟩ &&
        scope == ⟨"scope"⟩ then .established else .negated) | return false
  return status == .established).getD false
#guard scopeChecks

private def groupedChecks : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected coordinatedPredicateFrames `groupedFrames
  let frame ← nativeField s `groupedFrames.frames
  let actor ← nativeField s `groupedFrames.actor
  let basis ← nativeField s `groupedFrames.basis
  let integration ← nativeField s `groupedFrames.integration
  let g ← frame.coordination
  let [first,second] := g.members | none
  let [p] ← first.copularPredications.toOption | none
  guard (p.subject.any (·.id == actor.id) && p.head.id == basis.id &&
    second.id == integration.id && integration.objectId.toOption == some ⟨"fixture.integration"⟩)
  let bad ← nativeEdit s fun i row =>
    if i == integration.id then {row with grammar := {row.grammar with dependency := some .obj}} else row
  let changed ← (bad.atEdition (coordinatedPredicateFrames.key `groupedFrames) .enacted2020).toOption
  let badFrame ← Cursor.at? changed frame.id
  return badFrame.coordination.isNone).getD false
#guard groupedChecks

private def nominalNesting : Bool := (show Option Bool from do
  let ⟨_,s⟩ ← nativeSelected nestedNominalScopes `nestedNominals
  let root ← nativeField s `nestedNominals.target
  let arrangement ← nativeField s `nestedNominals.arrangement
  let training ← nativeField s `nestedNominals.training
  let evaluation ← nativeField s `nestedNominals.evaluation
  let party ← nativeField s `nestedNominals.party
  let domain ← nativeField s `nestedNominals.domain
  let [(head,edges)] ← root.nominalGroupQualifications.toOption | none
  let direct := edges.filter (·.governor == head.occurrence)
  guard (head.occurrence == arrangement.id &&
    (direct.filter (·.relation == .compound)).map (·.member.occurrence) == [training.id,evaluation.id] &&
    (direct.filter (·.relation == .nmod)).map (·.member.occurrence) == [party.id] &&
    edges.any (fun edge => edge.governor == party.id && edge.member.occurrence == domain.id) &&
    !(direct.any (·.member.occurrence == domain.id)))
  let bad ← nativeEdit s fun i row => if i == evaluation.id then
    {row with grammar := {row.grammar with dependency := some .obj}} else row
  let changed ← (bad.atEdition (nestedNominalScopes.key `nestedNominals) .enacted2020).toOption
  let badRoot ← Cursor.at? changed root.id
  guard badRoot.nominalGroupQualifications.toOption.isNone
  -- Postorder shape change moves the same domain leaf from the nested
  -- person head to the outer root, without copying or changing printed text.
  let personPhrase ← party.parent?
  let moved ← nativeEdit s fun i row =>
    if i == personPhrase.id then {row with shape := .branch 1}
    else if i == root.id then {row with shape := .branch 3} else row
  let selected ← (moved.atEdition (nestedNominalScopes.key `nestedNominals) .enacted2020).toOption
  let newRoot ← Cursor.at? selected root.id
  let [(_,changedEdges)] ← newRoot.nominalGroupQualifications.toOption | none
  return changedEdges.any (fun edge => edge.governor == arrangement.id && edge.member.occurrence == domain.id) &&
    !(changedEdges.any (fun edge => edge.governor == party.id && edge.member.occurrence == domain.id))).getD false
#guard nominalNesting

end Local
end SharedAdjunctNativeBase
