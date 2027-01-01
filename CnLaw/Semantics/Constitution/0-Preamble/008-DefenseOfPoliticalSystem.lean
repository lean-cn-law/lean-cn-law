import CnLaw.Kernel.Syntax.Article
import CnLaw.Semantics.Constitution.Editions

namespace CnLaw.Semantics.Constitution.Preamble.Paragraph08
open CnLaw CnLaw.Syntax CnLaw.Objects

formalized_article preamble
  retained_from .enacted1982
  source body
  where
  | S paragraph8.sentence1 source "8[1]"
    | ADP .adjunction .obl
      | ADP "在"
      | PRON "我国" .obl => use_term preamble.paragraph5.sentence1.prcTerm as state
    | PUNCT "，"
    | S
      | NOUN "剥削阶级" .nsubj => model exploitingClass : ObjectId := ⟨"cn.preamble.exploitingClass"⟩
      | VERB
        | ADP .adjunction .obl
          | ADP "作为"
          | NOUN "阶级" .obl => model socialClassType := CnLaw.Objects.RelationClaims.Category.socialClassRef
        | ADV "已经" .advmod => model perfect1 : Aspect.ViewpointType := .perfect
        | VERB "消灭" => model eliminateClass : ObjectId := ⟨"cn.preamble.eliminateExploitingClassAsClass"⟩
    | PUNCT "，"
    | CCONJ "但是" => model contrastLink : Clause.Linking := .contrast
    | S .conj
      | NOUN "阶级斗争" .nsubj => model classStruggle : ObjectId := ⟨"cn.preamble.classStruggle"⟩
      | VERB
        | ADV "还" .advmod => model continuingRelevance : LexicalModifier := .continuingRelevance
        | AUX "将" .aux => model prospective1 : Aspect.ViewpointType := .prospective
        | ADP .adjunction .obl
          | ADP "在"
          | NOUN "一定范围" .obl => model restrictedDomain : SourceOperation := .unspecifiedDomain
          | ADP "内" .case
        | ADV "长期" .advmod => model extendedDuration : LexicalPredicateModifier := .extendedDuration
        | VERB "存在" => model persistClassStruggle : ObjectId := ⟨"cn.preamble.persistClassStruggle"⟩
    | PUNCT "。"

  | S literalStruggleDuty source "8[2]"
    | NOUN "中国人民" .nsubj => use_term preamble.paragraph2.sentence2.chinesePeopleTerm as chinesePeople
    | ADP .adjunction .obl
      | ADP "对"
      | NOUN .obl
        | VERB .adjunction .acl
          | VERB
            | VERB "敌视" => model hostility : ObjectId := ⟨"cn.preamble.hostilityTowardSocialistSystem"⟩
            | CCONJ "和"
            | VERB "破坏" .conj => model disrupt : ObjectId := ⟨"cn.preamble.disruptSocialistSystem"⟩
          | NOUN "我国社会主义制度" .obj => use_term preamble.paragraph6.sentence2.socialistSystemTerm as socialistSystem
          | PART "的" .case
        | NOUN "国内外的敌对势力" => model hostileForces : ObjectId := ⟨"cn.preamble.hostileForces"⟩
        | CCONJ "和"
        | NOUN "敌对分子" .conj => model hostileElements : ObjectId := ⟨"cn.preamble.hostileElements"⟩
    | PUNCT "，"
    | VERB
      | AUX "必须" .aux => model duty : CnLaw.NKind := .duty
      | VERB "进行" => model conductStruggle : ObjectId := ⟨"cn.preamble.conductStruggleAgainstHostileForces"⟩
      | NOUN "斗争" .obj => model struggle : ObjectId := ⟨"cn.preamble.struggleAgainstHostileForces"⟩
    | PUNCT "。"

end CnLaw.Semantics.Constitution.Preamble.Paragraph08

/- CNLAW-EMBEDDED-TESTS
import CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage
import CnLaw.Semantics.Constitution.«0-Preamble».«008-DefenseOfPoliticalSystem»
import CnLaw.Kernel.Syntax.Tree.Qualification

open CnLaw CnLaw.Semantics.Constitution
open CnLaw.Semantics.Constitution.Tests.Sources.CorpusParagraphCoverage in
#guard checks Preamble.Paragraph08.preamble (.ordinary 0) 8
open CnLaw.Syntax.Static
open CnLaw.Semantics.Constitution.Tests.Sources.HistoricalCorpus
private def unknownScope8 (e : Edition) : Option Bool := do
  let a := Preamble.Paragraph08.preamble
  let db ← (registryFor [a]).toOption
  let s ← (db.atEdition (a.key `paragraph8.sentence1) e).toOption
  let scope ← (query s `paragraph8.sentence1.restrictedDomain).toOption
  let action ← (query s `paragraph8.sentence1.persistClassStruggle).toOption
  let subject ← (query s `paragraph8.sentence1.classStruggle).toOption
  let unrelated ← (query s `paragraph8.sentence1.eliminateClass).toOption
  let frame ← (action.cursor.predicateContentFor none).toOption
  let other ← (unrelated.cursor.predicateContentFor none).toOption
  let domain : CnLaw.Objects.ObjectId := ⟨"fixture.observed-domain"⟩
  let key ← (frame.unspecifiedDomainDemand domain (1 : Nat)).toOption
  let .withinScope observed actionId member (some source) := key.role | none
  let parent ← scope.cursor.parent?
  guard (scope.cursor.spelling == "一定范围" && scope.cursor.objectReference.toOption.isNone &&
    scope.cursor.binding.bind (·.meaning) == some (.operation .unspecifiedDomain) &&
    scope.cursor.modality.isNone && frame.modal.isNone &&
    key.site == s.record.site && key.occurrence == scope.id && observed == domain &&
    source.predicate == action.id && source.subject == subject.id &&
    source.domain == scope.id && source.attachment == parent.id &&
    actionId == ⟨"cn.preamble.persistClassStruggle"⟩ && member == ⟨"cn.preamble.classStruggle"⟩)
  let wrongDomain ← (frame.unspecifiedDomainDemand ⟨"fixture.different-domain"⟩ (1 : Nat)).toOption
  let wrongSource : FactKey Nat := {
    key with
    role := .withinScope observed actionId member (some { source with predicate := unrelated.id }) }
  return key.read [] == .undetermined &&
    key.read [(key,.established)] == .established && key.read [(key,.negated)] == .negated &&
    key.read [(wrongDomain,.established)] == .undetermined &&
    key.read [(wrongSource,.established)] == .undetermined &&
    key.read [({key with instanceId := 2},.established)] == .undetermined &&
    key.read [(key,.established),(key,.negated)] == .undetermined &&
    (other.unspecifiedDomainDemand domain (1 : Nat)).toOption.isNone
#guard supportedEditions.all fun e => unknownScope8 e == some true
CNLAW-END-TESTS -/
