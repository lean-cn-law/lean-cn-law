import CnLaw.Kernel.Syntax.Query.SourceQueries.EffectCases
import CnLaw.Kernel.Syntax.Query.SourceQueries.Cases
import CnLaw.Kernel.Syntax.Article
import CnLaw.Kernel.Syntax.Query.Conditions
import CnLaw.Kernel.Syntax.Source.EditionRegistry

open CnLaw.Syntax CnLaw.LegalModel

private def compile (tree : ClauseTree ReviewTypeBinding) : Tree :=
  (tree.layout.tree? (tree.components.map (·.text))).getD (Tree.word "invalid")

private def verb := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .VERB .projection
private def adjunct (text : String) (distribution : AdjunctDistribution := .unresolved) :
    ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.adjoin
    { linguistic := some (.lex .ADP), note := some { description := "", adjunctDistribution := distribution } }
    [ClauseTree.writtenToken .ADP text]
private def predicate (text : String) := verb [ClauseTree.writtenToken .VERB text]
private def comma := (ClauseTree.writtenToken .PUNCT "，").withDependency .punct
private def first := predicate "甲"
private def second := (predicate "乙").withDependency .conj
private def third := (predicate "丙").withDependency .conj
private def coordinated := verb [first, comma, second, comma, third]
private def sentence := verb [adjunct "分项" .distributive, comma, adjunct "共同" .collective,
  comma, coordinated]

#guard (compile sentence).sharedAdjunctAttachments ==
  [⟨[0], [4, 0], .distributive⟩, ⟨[0], [4, 2], .distributive⟩,
   ⟨[0], [4, 4], .distributive⟩, ⟨[2], [4], .collective⟩]
#guard (compile (verb [adjunct "未定", coordinated])).sharedAdjunctAttachments ==
  [⟨[0], [1], .unresolved⟩]
#guard (compile (verb [verb [adjunct "局部" .distributive, first], comma, second, comma, third]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive, verb [first, comma, predicate "乙"]]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive, ClauseTree.writtenToken .PUNCT "。", coordinated]))
  |>.sharedAdjunctAttachments |>.isEmpty
#guard (compile (verb [adjunct "分项" .distributive,
  verb [first, ClauseTree.writtenToken .CCONJ "和", second]])).sharedAdjunctAttachments ==
  [⟨[0], [1, 0], .distributive⟩, ⟨[0], [1, 2], .distributive⟩]
#guard (compile sentence).tokens == ["分项", "，", "共同", "，", "甲", "，", "乙", "，", "丙"]

-- A shared modifier may govern the same actual coordination through
-- intervening unambiguous projections with additional local modifiers.
private def deeplyShared := verb [adjunct "outer" .distributive,
  verb [adjunct "inner" .distributive, verb [coordinated]]]
#guard (compile deeplyShared).sharedAdjunctAttachments ==
  [⟨[0], [1, 1, 0, 0], .distributive⟩, ⟨[0], [1, 1, 0, 2], .distributive⟩,
   ⟨[0], [1, 1, 0, 4], .distributive⟩, ⟨[1, 0], [1, 1, 0, 0], .distributive⟩,
   ⟨[1, 0], [1, 1, 0, 2], .distributive⟩, ⟨[1, 0], [1, 1, 0, 4], .distributive⟩]
-- A unique predicate projection may retain its marked shared object.
private def sharedObject := (ClauseTree.writtenToken .NOUN "对象").withDependency .obj
private def predicateWithObject := verb [coordinated, sharedObject]
#guard (compile (verb [adjunct "范围" .distributive, comma, predicateWithObject])).sharedAdjunctAttachments ==
  [⟨[0],[2,0,0],.distributive⟩, ⟨[0],[2,0,2],.distributive⟩, ⟨[0],[2,0,4],.distributive⟩]
#guard (compile (verb [adjunct "范围" .distributive, comma,
  verb [coordinated, ClauseTree.writtenToken .NOUN "对象"]])).sharedAdjunctAttachments.isEmpty
#guard (compile (verb [adjunct "范围" .distributive, comma,
  verb [coordinated, first, sharedObject]])).sharedAdjunctAttachments.isEmpty
#guard (compile (verb [adjunct "范围" .collective, comma, predicateWithObject])).sharedAdjunctAttachments ==
  [⟨[0],[2,0],.collective⟩]
#guard (compile (verb [adjunct "范围", comma, predicateWithObject])).sharedAdjunctAttachments ==
  [⟨[0],[2,0],.unresolved⟩]
-- A root-bound consumer must get precisely the root edges, never
-- descendants' same-shaped sibling sources.
#guard [sentence, deeplyShared, verb [sentence, deeplyShared]].all fun original =>
  let tree := compile original
  tree.localSharedAdjunctAttachments ==
    tree.sharedAdjunctAttachments.filter (fun edge => edge.source.length == 1)
#guard (compile deeplyShared).localSharedAdjunctAttachments ==
  [⟨[0], [1, 1, 0, 0], .distributive⟩, ⟨[0], [1, 1, 0, 2], .distributive⟩,
   ⟨[0], [1, 1, 0, 4], .distributive⟩]
#guard (compile (verb [adjunct "collective" .collective, verb [verb [coordinated]]])).sharedAdjunctAttachments ==
  [⟨[0], [1, 0, 0], .collective⟩]
#guard (compile (verb [adjunct "outer" .distributive, verb [first, coordinated]])).sharedAdjunctAttachments.isEmpty
#guard (compile (verb [adjunct "outer" .distributive, verb [coordinated.withDependency .xcomp]])).sharedAdjunctAttachments.isEmpty
#guard (compile (verb [adjunct "outer" .distributive,
  verb [ClauseTree.nativeClause (Component := ReviewTypeBinding) .projection [coordinated]]])).sharedAdjunctAttachments.isEmpty

private def twoOccurrences :=
  ClauseTree.nativePhrase .NOUN .projection [sentence, comma, sentence]
#guard (compile twoOccurrences).sharedAdjunctAttachments.map (fun e => (e.source, e.target)) ==
  [([0, 0], [0, 4, 0]), ([0, 0], [0, 4, 2]), ([0, 0], [0, 4, 4]), ([0, 2], [0, 4]),
   ([2, 0], [2, 4, 0]), ([2, 0], [2, 4, 2]), ([2, 0], [2, 4, 4]), ([2, 2], [2, 4])]

-- A repeated subtree has equal content at distinct Linglib addresses.
#guard (compile twoOccurrences).positionedSubtrees.all fun (path, node) =>
  ((compile twoOccurrences).atPath? path.toList).any fun found => found.tokens == Tree.tokens node
#guard ((compile twoOccurrences).atPath? [2, 4, 5]).isNone

private def clause := ClauseTree.nativeClause (Component := ReviewTypeBinding) .projection
private def punct (mark : String) := ClauseTree.writtenToken .PUNCT mark
private def boundaryNotes (node : ClauseTree ReviewTypeBinding) :=
  node.components.map fun word => !word.scopeFacets.isEmpty

-- Same spelling in three positions. Only the final direct leaf belongs to
-- the sentence boundary. Attachment across punctuation needs a dependency.
#guard [".", "。", "،", "।", "።", "…"].all fun mark =>
  let token := punct mark
  let modifier := adjunct "scope" .distributive
  boundaryNotes (clause [token, first, token]) == [false, false, true] &&
  boundaryNotes (clause [verb [first, token]]) == [false, false] &&
  boundaryNotes (clause [first, token.withDependency .punct]) == [false, false] &&
  boundaryNotes (clause [first, ClauseTree.writtenToken .NOUN mark]) == [false, false] &&
  (compile (verb [modifier, token, coordinated])).sharedAdjunctAttachments.isEmpty &&
  (compile (verb [modifier, token.withDependency .punct, coordinated])).sharedAdjunctAttachments ==
    [⟨[0], [2, 0], .distributive⟩, ⟨[0], [2, 2], .distributive⟩, ⟨[0], [2, 4], .distributive⟩]
#guard boundaryNotes (clause [first]) == [false]

open CnLaw CnLaw.Organization

private def subject := ((ClauseTree.writtenToken .NOUN "A").withDependency .nsubj).withConditionInput `eligible
private def predicateNode :=
  (verb [ClauseTree.writtenToken .VERB "acts"]).withConditionSubject (.operand `eligible)
    |>.withModelNames [`rule]
private def wholeClause := ClauseTree.nativeClause .projection
  [(ClauseTree.nativeClause .projection [subject, predicateNode]).withDependency .ccomp]
private def splitClause := ClauseTree.nativeClause .projection
  [subject, (ClauseTree.nativeClause .projection [predicateNode]).withDependency .ccomp]
private def reading : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "v1", 1, "1"⟩, "Aacts"⟩
    methods := [.literal], conclusion := "Fixture rule", scopeNote := "Embedded clause" }
@[instance_reducible] private def evidence : ConditionEvidence FactStatus := .single `eligible id
private def model := LegalModel.mk reading (wholeClause.deriveRule reading `rule evidence NKind.duty)
private abbrev FixtureRule := RulePair.Rule (FactStatus × FactStatus) NKind FactStatus
private def field : ClauseField FixtureRule FixtureRule := ⟨`rule, id⟩

-- Identical wording and evidence with two attachments. A predicate cannot
-- borrow a subject from the containing clause.
#guard
  let query := fun (tree : ClauseTree ReviewTypeBinding) =>
    tree.queryRule model field .established FactStatus.established
      (evidence := evidence) (agreement := none)
  splitClause.components.map (·.text) == wholeClause.components.map (·.text) &&
  (query wholeClause).toOption.any (fun answer =>
    answer.status == .established && answer.candidate.expected == .duty &&
    answer.subject == some (⟨[0,0]⟩, .operand `eligible) &&
    (answer.conditions? model wholeClause).isSome &&
    (answer.conditions? model splitClause).isNone) &&
  (match query splitClause with | .error .invalidScope => true | _ => false)

-- Duplicate the field identity on a different occurrence without changing
-- the text. The citation and the condition query reject the same ambiguity.
#guard
  let ambiguous := ClauseTree.nativeClause .projection
    [(ClauseTree.nativeClause .projection
      [subject.withModelNames [`rule], predicateNode]).withDependency .ccomp]
  let cited := wholeClause.bindField none field model [model]
  let duplicate := ambiguous.bindField none field model [model]
  let badEdition := { reading.source with provision.edition := "v0" }
  let query := ambiguous.queryRule model field .established FactStatus.established
    (evidence := evidence) (agreement := none)
  cited.firstToken == some 1 && cited.tokenCount == 1 &&
  (cited.resolve? reading.source).isSome && (cited.resolve? badEdition).isNone &&
  (duplicate.resolve? reading.source).isNone &&
  (match query with | .error .missingRoot => true | _ => false)


private def argumentFixture (embeddedRole : UD.DepRel) : ClauseTree ReviewTypeBinding :=
  let noun := fun text role => (ClauseTree.writtenToken .NOUN text).withDependency role
  let nested := (ClauseTree.nativeClause .projection [noun "乙" .nsubj, noun "丙" .obj]).withDependency embeddedRole
  ClauseTree.nativeClause .projection [noun "甲" .nsubj, nested]

#guard (argumentFixture .acl).argumentsAt? ⟨[]⟩ == some [(.nsubj, ⟨[0]⟩)]
#guard (argumentFixture .ccomp).argumentsAt? ⟨[]⟩ == some [(.nsubj, ⟨[0]⟩), (.ccomp, ⟨[1]⟩)]
#guard (argumentFixture .acl).argumentsAt? ⟨[1]⟩ == some [(.nsubj, ⟨[1,0]⟩), (.obj, ⟨[1,1]⟩)]
#guard ((argumentFixture .acl).argumentsAt? ⟨[0]⟩).isNone
#guard ((ClauseTree.nativePhrase .NOUN .adjunction
    [(argumentFixture .acl).withDependency .acl, ClauseTree.writtenToken .NOUN "甲",
      ClauseTree.writtenToken .NOUN "乙"]).relativeHeadAt? ⟨[0]⟩).isNone

edition_family for registered "fixture-shared-adjunct-errors" titled "合成拒绝语法夹具" where
  enacted ("2020-01-01", 20200101)

-- Same words as a predicate pair, but the second action is attached as an object.
/-- error: expected a predicate head or conjunct in the condition -/
#guard_msgs in
formalized_article rejectedStandalone1 retained_from .enacted2020 where
  | S rejected source 901 "1"
    | VERB
      | S .conditional condition
        | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => {}
        | VERB "执行" .obj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => {}
      | VERB
        | VERB "逮捕"

/-- error: ambiguous condition predicates require a grouping -/
#guard_msgs in
formalized_article rejectedStandalone2 retained_from .enacted2020 where
  | S rejected source 902 "1"
    | VERB
      | S .conditional condition
        | VERB
          | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => {}
          | VERB "决定" .conj => model authorize : CnLaw.Objects.ObjectId := ⟨"test.decision"⟩ => {}
        | VERB "执行" => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => {}
      | VERB
        | VERB "逮捕"

-- An ordinary coordination has no evidence operation. Explicit connectives
-- require separate operands, and mixed readings need different tree levels.
/-- error: expected separate condition operands -/
#guard_msgs in
formalized_article rejectedStandalone3 retained_from .enacted2020 where
  | S rejected source 903 "1"
    | VERB
      | VERB "批准"
      | CCONJ "或者" .any
      | VERB "决定" .conj

/-- error: nest mixed condition groups explicitly -/
#guard_msgs in
formalized_article rejectedStandalone4 retained_from .enacted2020 where
  | S rejected source 904 "1"
    | VERB
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => {}
      | CCONJ "或者" .any
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => {}
      | CCONJ "并" .all
      | VERB "执行" .conj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.executeCase"⟩ => {}

/-- error: misplaced condition coordinator -/
#guard_msgs in
formalized_article rejectedStandalone5 retained_from .enacted2020 where
  | S rejected source 905 "1"
    | VERB
      | CCONJ "或者" .any
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => {}
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => {}

/-- error: expected one focal sibling for the clause relation -/
#guard_msgs in
formalized_article rejectedStandalone6 retained_from .enacted2020 where
  | S rejected source 906 "1"
    | VERB
      | S .conditional
        | VERB "批准"
      | VERB
        | VERB "执行"
      | VERB
        | VERB "决定"

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article rejectedStandalone7 retained_from .enacted2020 where
  | S rejected source 907 "1"
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "规定"
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => {}
      | VERB
        | VERB "管理"

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
formalized_article rejectedStandalone8 retained_from .enacted2020 where
  | S rejected source 908 "1"
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "法律" => model statute : CnLaw.Objects.ObjectId := ⟨"law"⟩ => {}
        | NOUN "规定" => model basis : CnLaw.Objects.ObjectId := ⟨"basis"⟩ => {}
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => {}
      | VERB
        | VERB "管理"

-- The same operand can be selected on different constituents. Changing the
-- grammatical attachment alone does not select it as a legal condition.
private def clauseWithReading (role : UD.DepRel) (restricts : Bool) :=
  let word := ClauseTree.writtenToken .VERB "qualifies"
  let body := if restricts then word.withConditionInput `qualifies else word
  let embedded := (clause [body]).withDependency role
  let act := ClauseTree.writtenToken .VERB "acts"
  match role with
  | .acl => clause [ClauseTree.nativePhrase .NOUN .projection
      [ClauseTree.writtenToken .NOUN "holder", embedded], act]
  | .csubj => clause [embedded, act]
  | _ => clause [act, embedded]

#guard ([.csubj, .ccomp, .acl, .advcl] : List UD.DepRel).all fun role =>
  let explanatory := clauseWithReading role false
  let limiting := clauseWithReading role true
  let evidence := fun (key : Lean.Name) =>
    if key == `qualifies then some (id : FactStatus → FactStatus) else none
  explanatory.components.map (·.text) == limiting.components.map (·.text) &&
  (match explanatory.compileCondition evidence with | .error .missingRoot => true | _ => false) &&
  (limiting.compileCondition evidence).toOption.any fun plan =>
    [FactStatus.established, .negated, .undetermined].all fun status => plan.evaluate status == status

-- A selected clausal subject can supply a source-bound requirement. The
-- same clause as an object, or a clausal subject without that binding, cannot.
private def subjectClause (role : UD.DepRel) (selected : Bool) :=
  let token := ClauseTree.writtenToken .VERB "A"
  let content := if selected then token.withConditionInput `eligible else token
  clause [(clause [content]).withDependency role, predicateNode]

private def selectedSubject := subjectClause .csubj true
private def clausalSubjectModel :=
  LegalModel.mk reading (selectedSubject.deriveRule reading `rule evidence NKind.duty)

#guard
  let read := fun (tree : ClauseTree ReviewTypeBinding) status =>
    tree.queryRule clausalSubjectModel field .established status
      (evidence := evidence) (agreement := none)
  [FactStatus.established, .negated, .undetermined].all (fun status =>
    (read selectedSubject status).toOption.any fun answer =>
      answer.subject == some (⟨[0]⟩, .operand `eligible) &&
      answer.status == status &&
      (answer.conditions? clausalSubjectModel selectedSubject).isSome) &&
  [subjectClause .ccomp true, subjectClause .csubj false].all (fun alternate =>
    alternate.components.map (·.text) == selectedSubject.components.map (·.text) &&
    (match read alternate .established with | .error .invalidScope => true | _ => false))

/-- error: an inherited relation requires one relation on the direct parent -/
#guard_msgs in
formalized_article rejectedStandalone9 retained_from .enacted2020 where
  | S rejected source 909 "1"
    | VERB
      | PART "的" [] , { explanation := "没有父关系。" }

-- A source candidate may have arbitrarily many direct conjuncts. The
-- separator display is derived from the realized tree, not stated as a model.
private def coordinationFixture (secondConj thirdConj : Bool) (nestedFirst := false) : ClauseTree ReviewTypeBinding :=
  let member := fun key text =>
    ClauseTree.terminology (ClauseTree.writtenToken .VERB text) ⟨key⟩ true []
  let first := member `first "甲"
  let second := (member `second "乙").withDependency (if secondConj then .conj else .obj)
  let third := (member `third "丙").withDependency (if thirdConj then .conj else .obj)
  let marker := ClauseTree.writtenToken .PUNCT "、"
  let members := if nestedFirst then
      [first, (ClauseTree.nativePhrase .VERB .projection [marker, second]).withDependency .conj]
    else [first, marker, second]
  let group : ClauseTree ReviewTypeBinding := PhraseStructure.Tree.node {
    linguistic := some (.lex .VERB)
    note := some {
      description := "测试"
      syntaxCandidates := [{
        key := some `alternate
        modifiers := [[`first], [`second], [`third]]
        fromTargets := [`baseline, `baseline, `baseline]
        target := `destination
        reason := "测试。"}] } }
    (members ++ [ClauseTree.writtenToken .CCONJ "和", third])
  ClauseTree.nativePhrase .VERB .projection [group, member `baseline "原", member `destination "新"]

private def candidateEvidence (tree : ClauseTree ReviewTypeBinding) : List String :=
  match tree.layout.tree? (tree.components.map (·.text)) with
  | none => []
  | some rendered => rendered.subtrees.flatMap fun part =>
    part.value.cat.review.toList.flatMap fun note =>
      note.scope.filterMap fun (label, text) =>
        if label == "句法候选（非默认）" then some text else none

#guard (coordinationFixture true true).syntaxReferenceProblems.isEmpty
#guard candidateEvidence (coordinationFixture true true) ==
  ["「甲」「乙」「丙」并列修饰「新」。第1、2项之间有「、」，第2、3项之间有「和」，测试。"]
-- Same printed text and explicitly proposed alternative. Moving the third
-- constituent out of the native coordination must remove only its evidence.
#guard (coordinationFixture true false).syntaxReferenceProblems.isEmpty
#guard candidateEvidence (coordinationFixture true false) ==
  ["「甲」「乙」「丙」并列修饰「新」。第1、2项之间有「、」，测试。"]
-- The second gap alone must not be mislabeled as a separator of items 1–2.
#guard (coordinationFixture false true).syntaxReferenceProblems.isEmpty
#guard candidateEvidence (coordinationFixture false true) ==
  ["「甲」「乙」「丙」并列修饰「新」。第2、3项之间有「和」，测试。"]
-- The same punctuation inside the second constituent is not a direct gap.
#guard candidateEvidence (coordinationFixture true true true) ==
  ["「甲」「乙」「丙」并列修饰「新」。第2、3项之间有「和」，测试。"]

private def syntaxReferenceFixture (targets : List Lean.Name)
    (target : Lean.Name := `destination) (modifiers : List (List Lean.Name) := []) :
    ClauseTree ReviewTypeBinding :=
  PhraseStructure.Tree.node {} <|
    [PhraseStructure.Tree.node {
      note := some {
        description := "测试"
        syntaxRef := some `modifier
        syntaxCandidates := [{
          key := some `alternative, modifiers, fromTargets := [`baseline], target
          reason := "仅用于测试引用。" }] } } [ClauseTree.writtenToken .ADJ "限定"],
     PhraseStructure.Tree.node { note := some { description := "", syntaxRef := some `sameBaseline } }
      [ClauseTree.terminology (ClauseTree.writtenToken .NOUN "原项") ⟨`baseline⟩ true []]] ++
    (targets.map fun key =>
      ClauseTree.terminology (ClauseTree.writtenToken .NOUN "目标") ⟨key⟩ true [])

#guard (syntaxReferenceFixture [`destination]).syntaxReferenceProblems.isEmpty
#guard (syntaxReferenceFixture [`elsewhere]).syntaxReferenceProblems ==
  ["missing syntax candidate reference `destination`"]
#guard (syntaxReferenceFixture [`alpha.destination, `beta.destination]).syntaxReferenceProblems ==
  ["ambiguous syntax candidate reference `destination` (2 matching nodes)"]
#guard (syntaxReferenceFixture [`destination] `sameBaseline).syntaxReferenceProblems ==
  ["syntax candidate changes no attachment"]
#guard (syntaxReferenceFixture [`destination] `modifier).syntaxReferenceProblems ==
  ["syntax candidate attaches a source span to an overlapping target"]
#guard (syntaxReferenceFixture [`destination] (modifiers := [[]])).syntaxReferenceProblems ==
  ["syntax candidate has an empty source span"]
#guard (syntaxReferenceFixture [`destination]
    (modifiers := [[`modifier, `modifier]])).syntaxReferenceProblems ==
  ["syntax candidate modifier pieces must be disjoint and contiguous within each group"]

private def checkedChoice := syntaxReferenceFixture [`destination]
private def twenty (key : Lean.Name) :
    SyntaxModelAlternative 10 (fun (n : Nat) (_ : Unit) => n) :=
  ⟨key, 20, .different () (by decide)⟩
#guard (checkedChoice.selectSyntaxModel none 10 [twenty `alternative]).toOption == some 10
#guard (checkedChoice.selectSyntaxModel (some `alternative) 10 [twenty `alternative]).toOption == some 20
#guard match checkedChoice.selectSyntaxModel (some `alternative) 10
    (observe := fun (n : Nat) (_ : Unit) => n) [] with
  | .error .noRuleForCandidate => true
  | _ => false
#guard match checkedChoice.selectSyntaxModel (some `missing) 10 [twenty `missing] with
  | .error .unknownCandidate => true
  | _ => false
#guard match (syntaxReferenceFixture [`destination] `sameBaseline).selectSyntaxModel
    (some `alternative) 10 [twenty `alternative] with
  | .error .invalidCandidateTree => true
  | _ => false


-- The source query captures actual endpoint spans: two equal printed
-- targets are not interchangeable. A moved reference still has valid
-- syntax and the same text, but cannot reuse the original typed reading.
#guard
  let source := syntaxReferenceFixture [`destination, `other]
  let moved := syntaxReferenceFixture [`other, `destination]
  let query := SourceQuery.forNode source { _root_.reading with
    source.quotation := String.join (source.components.map (·.text)) } `alternative (twenty `alternative)
  (query.evaluate (⟨none⟩ : SyntaxChoiceCase)).toOption == some 10 &&
  (query.evaluate (⟨some `alternative⟩ : SyntaxChoiceCase)).toOption == some 20 &&
  moved.syntaxReferenceProblems.isEmpty &&
  match ({ query with originCertificate := none, tree := moved }).evaluate (⟨some `alternative⟩ : SyntaxChoiceCase) with
  | .error .invalidCandidateTree => true
  | _ => false

-- The selected fast path and raw realized tree use the exact same typed
-- choice. Unknown candidates, missing legal interpretations and bad source
-- identity must remain distinguishable.
#guard
  let source := checkedChoice
  let query := SourceQuery.forNode source { _root_.reading with
    source.quotation := String.join (source.components.map (·.text)) } `alternative (twenty `alternative)
  let raw := { query with originCertificate := none }
  (raw.selectSyntaxModel (some `alternative)).toOption == some 20 &&
  (query.selectSyntaxModel none).toOption == some 10 &&
  (query.selectSyntaxModel (some `alternative)).toOption == some 20 &&
  (match query.selectSyntaxModel (some `missing) with
  | .error .unknownCandidate => true
  | _ => false) &&
  (match ({ query with value := twenty `missing }).selectSyntaxModel (some `alternative) with
  | .error .noRuleForCandidate => true
  | _ => false) &&
  (match ({ query with selectedProvision := none }).selectSyntaxModel none with
  | .error .invalidCandidateTree => true
  | _ => false) &&
  (match ({ query with reading := { query.reading with source.quotation := "wrong text" } }).evaluate
      (⟨some `alternative⟩ : SyntaxChoiceCase) with
  | .error .invalidCandidateTree => true
  | _ => false)

section ActionConclusions
open CnLaw.Organization (FactStatus)

private def actions (combine : FactStatus → FactStatus → FactStatus)
    (allows performs : Bool → FactStatus) :=
  RelationClaims.actionConclusions [false, true] CnLaw.NKind.power CnLaw.NKind.duty
    () combine FactStatus.and allows performs

#guard (actions FactStatus.and (fun _ => .established) (fun _ => .established)).1.2 == .established
#guard (actions FactStatus.and (fun _ => .established) (fun _ => .undetermined)).2.2.2 == .undetermined
#guard (actions FactStatus.or FactStatus.ofBool (fun action => FactStatus.ofBool (!action))).2.2.2 == .negated

end ActionConclusions


-- A condition belongs to its nearest clause, not a neighbouring subject.
-- These typed bindings are on the source nodes, not on a hand-written
-- mapping. Move only the subject roles to falsify the actor resolution.
open CnLaw.Objects in
private def conditionActorWord (name : String) (id : ObjectRef) (role : UD.DepRel := .nsubj) :
    ClauseTree ReviewTypeBinding :=
  ((ClauseTree.writtenToken .NOUN name).withDependency role).withObjectReferent (some id)

open CnLaw.Objects in
private def conditionActionWord (key : Lean.Name) (id : ObjectId) : ClauseTree ReviewTypeBinding :=
  ((ClauseTree.writtenToken .VERB "act").withObjectBinding (some (key, id))).withConditionInput key

open CnLaw.Objects in
private def actorConditionFixture (firstRole : UD.DepRel := .nsubj)
    (sharedAction : Bool := false) (group : ConditionGrouping := .any) :
    ClauseTree ReviewTypeBinding :=
  (ClauseTree.nativeClause .projection [
    ClauseTree.nativeClause .projection [
      conditionActorWord "A" (.object ⟨"fixture.A"⟩) firstRole,
      conditionActionWord `first ⟨"fixture.first"⟩],
    (ClauseTree.nativeClause .projection [
      conditionActorWord "B" (.object ⟨"fixture.B"⟩),
      conditionActionWord `second (if sharedAction then ⟨"fixture.first"⟩ else ⟨"fixture.second"⟩)]).withDependency .conj
  ]).withConditionGrouping group

open CnLaw.Objects in
#guard actorConditionFixture.conditionActors.toOption ==
  some [(`first, (⟨"fixture.first"⟩, .object ⟨"fixture.A"⟩)),
    (`second, (⟨"fixture.second"⟩, .object ⟨"fixture.B"⟩))]
#guard (actorConditionFixture .obj).conditionActors.toOption.isNone

-- A single action identity may occur in two source clauses with distinct
-- participants. A proof by B must not be copied to A or discarded as a duplicate.
open CnLaw.Objects CnLaw.Organization in
#guard
  let evidence : ObjectId → ObjectRef → FactStatus := fun action who =>
    if action == ⟨"fixture.first"⟩ && who == .object ⟨"fixture.B"⟩ then .established else .undetermined
  (((actorConditionFixture .nsubj true .any).compileBoundConditions (Facts := ObjectId → ObjectRef → FactStatus)).toOption.any fun p =>
    p.inputs == [`first, `second] && p.evaluate evidence == .established) &&
  (((actorConditionFixture .nsubj true .all).compileBoundConditions (Facts := ObjectId → ObjectRef → FactStatus)).toOption.any fun p =>
    p.evaluate evidence == .undetermined) &&
  ((actorConditionFixture .obj true).compileBoundConditions (Facts := ObjectId → ObjectRef → FactStatus)).toOption.isNone

-- Rule generation and a real source query must consume the very same
-- participant-aware evidence, not a manually supplied positional rule.
open CnLaw.Objects in
private def actorRuleTree (role : UD.DepRel := .nsubj) :=
  (actorConditionFixture role true).withModelNames [`actorRule]

private def actorReading : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "v1", 1, "2"⟩, "AactBact"⟩
    methods := [.literal], conclusion := "Fixture actor rule", scopeNote := "" }

open CnLaw.Objects CnLaw.Organization in
private abbrev ActorFacts := Objects.ObjectId → Objects.ObjectRef → FactStatus

private def actorRuleModel :=
  LegalModel.mk actorReading
    (actorRuleTree.deriveRule actorReading `actorRule
      (inferInstance : ConditionEvidence ActorFacts) NKind.duty)

private abbrev ActorRule := RulePair.Rule (FactStatus × ActorFacts) NKind FactStatus
private def actorRuleField : ClauseField ActorRule ActorRule := ⟨`actorRule, id⟩

open CnLaw.Objects CnLaw.Organization in
#guard
  let read : ActorFacts := fun _ actor =>
    if actor == .object ⟨"fixture.B"⟩ then .established else .undetermined
  let actual := actorRuleTree.queryRule actorRuleModel actorRuleField .established read
    (agreement := none)
  let invalid := (actorRuleTree .obj).queryRule actorRuleModel actorRuleField .established read
    (agreement := none)
  actorRuleModel.expected.activeStatus (.established, read) == .established &&
  actual.toOption.any (fun answer => answer.status == .established &&
    answer.pending == [] && answer.observations == [(`first, .undetermined), (`second, .established)]) &&
  invalid.toOption.isNone

-- The rule belongs to the focal constituent, not to an author-created
-- outer result. Resolve the supporting condition through its actual link.
private def linkedFixture (kind : Clause.Linking := .conditional)
    (reverse : Bool := false) : ClauseTree ReviewTypeBinding :=
  let support := clause [(ClauseTree.writtenToken .VERB "before").withConditionInput `ready]
  let focal := (verb [ClauseTree.writtenToken .VERB "act"]).withModelNames [`linkedRule]
  (clause [support, focal]).withClauseLink kind
    (some (if reverse then 1 else 0)) (some (if reverse then 0 else 1))

private def linkedReading : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "v1", 1, "3"⟩, "beforeact"⟩
    methods := [.literal], conclusion := "Fixture linked condition", scopeNote := "" }

@[instance_reducible] private def linkedEvidence : ConditionEvidence FactStatus := .single `ready id
private def linkedModel := LegalModel.mk linkedReading
  (linkedFixture.deriveRule linkedReading `linkedRule linkedEvidence NKind.duty)
private def linkedField : ClauseField FixtureRule FixtureRule := ⟨`linkedRule, id⟩

#guard
  let result := fun (tree : ClauseTree ReviewTypeBinding) (status : FactStatus) =>
    tree.queryRule linkedModel linkedField .established status (evidence := linkedEvidence) (agreement := none)
  [FactStatus.established, .negated, .undetermined].all (fun status =>
    (result linkedFixture status).toOption.any fun answer =>
      answer.status == status && answer.path == ⟨[]⟩ && (answer.conditions? linkedModel linkedFixture).isSome) &&
  (result (linkedFixture .purpose) .established).toOption.isNone &&
  (result (linkedFixture .conditional true) .established).toOption.isNone

-- The general generated rule has one query model. A participant-specific
-- caller adapts concrete evidence through the same ConditionEvidence
-- instance, including source-role validation before case evaluation.
private def boundActorRuleModel :=
  LegalModel.mk actorReading
    (actorRuleTree.deriveRule actorReading `actorRule
      (inferInstance : ConditionEvidence (BoundCondition → FactStatus)) NKind.duty)

private abbrev BoundActorRule := RulePair.Rule
  (FactStatus × (BoundCondition → FactStatus)) NKind FactStatus
private def boundActorField : ClauseField BoundActorRule BoundActorRule := ⟨`actorRule, id⟩

open CnLaw.Objects CnLaw.Organization in
#guard
  let read : ActorFacts := fun _ actor =>
    if actor == .object ⟨"fixture.B"⟩ then .established else .undetermined
  (actorRuleTree.queryRule boundActorRuleModel boundActorField .established read
    (agreement := none)).toOption.any (fun result => result.status == .established &&
    result.observations == [(`first, .undetermined), (`second, .established)]) &&
  ((actorRuleTree .obj).queryRule boundActorRuleModel boundActorField .established read
    (agreement := none)).toOption.isNone

-- Case role bindings come from actual case data, not from an article-side
-- argument table. A caller cannot overwrite a core role or repeat a qualifier.
open CnLaw.Objects in
#guard
  let actual : RelationClaims.ActionCase :=
    ⟨⟨"event"⟩, ⟨"actor"⟩, ⟨"act"⟩, ⟨"matter"⟩, [(⟨"role.method"⟩, ⟨"method"⟩)]⟩
  actual.roles?.any (fun roles => roles.lookup ⟨"role.actor"⟩ == some ⟨"actor"⟩ &&
    roles.lookup ⟨"role.method"⟩ == some ⟨"method"⟩) &&
  ({actual with additionalRoles := [(⟨"role.actor"⟩, ⟨"other"⟩)]}).roles?.isNone &&
  ({actual with additionalRoles := [(⟨"role.method"⟩, ⟨"a"⟩), (⟨"role.method"⟩, ⟨"b"⟩)]}).roles?.isNone

-- A paired observation reads its own structurally related local object.
-- Context does not become a second condition; ambiguous or incorrectly
-- attached objects must not be selected by spelling or source order.
open CnLaw.Objects in
private def pairedFixture (relation : UD.DepRel := .compound)
    (conjunct : Bool := false) (ambiguous : Bool := false) : ClauseTree ReviewTypeBinding :=
  let qualifier := (ClauseTree.writtenToken .NOUN "context")
    |>.withObjectBinding (some (`context, ⟨"fixture.context"⟩))
  let qualifier := if conjunct then qualifier else qualifier.withDependency relation
  let other := (ClauseTree.writtenToken .NOUN "other")
    |>.withObjectBinding (some (`other, ⟨"fixture.other"⟩))
    |>.withDependency .compound
  let target := ((ClauseTree.writtenToken .NOUN "target").withObjectBinding (some (`target, ⟨"fixture.target"⟩))).withConditionInput `target
  let target := if conjunct then target.withDependency .conj else target
  clause [ClauseTree.nativePhrase .NOUN .projection
    (if ambiguous then [qualifier, other, target] else [qualifier, target])]

open CnLaw.Objects CnLaw.Organization in
#guard
  let read : ObjectId → ObjectId → FactStatus := fun related target =>
    .ofBool (related == ⟨"fixture.context"⟩ && target == ⟨"fixture.target"⟩)
  (pairedFixture.compileBoundConditions (Facts := ObjectId → ObjectId → FactStatus)).toOption.any
    (fun plan => plan.inputs == [`target] && plan.evaluate read == .established) &&
  ((pairedFixture .compound true).compileBoundConditions (Facts := ObjectId → ObjectId → FactStatus)).toOption.any
    (fun plan => plan.evaluate read == .established) &&
  ((pairedFixture .obj).compileBoundConditions (Facts := ObjectId → ObjectId → FactStatus)).toOption.isNone &&
  ((pairedFixture .compound false true).compileBoundConditions (Facts := ObjectId → ObjectId → FactStatus)).toOption.isNone

-- One nominal qualification reader handles direct adjectives, compounds
-- and a local verbal modifier. A determiner is not an extra qualification,
-- and a typed unmarked sibling cannot disappear from the factual contract.
open CnLaw.Objects in
private def qualifiedNominalFixture (fault : Nat := 0) : ClauseTree ReviewTypeBinding :=
  let bound := fun pos text name => (ClauseTree.writtenToken pos text)
    |>.withObjectBinding (some (name, (⟨name.toString⟩ : ObjectId)))
  let head := ((ClauseTree.writtenToken .NOUN "head").withObjectBinding (some (`target, ⟨"head"⟩))).withConditionInput `target
  let kind := bound .ADJ "quality" `quality
  let kind := if fault == 1 then kind else kind.withDependency .amod
  let descriptor := (bound .NOUN "matter" `matter).withDependency (if fault == 2 then .obj else .compound)
  let determiner := (bound .DET "other" `other).withDependency .det
  let manner := (bound .ADV "manner" `manner).withDependency .advmod
  let action := bound .VERB "action" `action
  let modifier := (ClauseTree.nativePhrase .VERB .adjunction [manner, action]).withDependency .acl
  let modifier := if fault == 3 then (modifier.withObjectBinding (some (`ambiguous, ⟨"action"⟩))).withConditionInput `ambiguous else modifier
  clause [ClauseTree.nativePhrase .NOUN .projection [determiner, kind, descriptor, modifier, head]]

open CnLaw.Objects in
#guard ((qualifiedNominalFixture 0).qualifiedNominalAt `target) ==
  some (⟨"head"⟩, [⟨"quality"⟩, ⟨"matter"⟩, ⟨"action"⟩, ⟨"manner"⟩])

#guard [1, 2, 3].all fun fault =>
  ((qualifiedNominalFixture fault).qualifiedNominalAt `target).isNone

-- A paired case provider also queries an existing object-addressed rule
-- through the common typed evidence adapter; its input mapping comes
-- from the same source, not a second read of the case facts.
private def pairedRuleTree (dep : UD.DepRel := .compound) :=
  (pairedFixture dep).withModelNames [`pairedRule]

private def pairedReading : ConceptReading :=
  { source := ⟨⟨.registered "fixture", "v1", 1, "4"⟩, "contexttarget"⟩
    methods := [.literal], conclusion := "Fixture contextual condition", scopeNote := "" }

open CnLaw.Objects CnLaw.Organization in
private def pairedRuleModel := LegalModel.mk pairedReading
  (pairedRuleTree.deriveRule pairedReading `pairedRule
    (inferInstance : ConditionEvidence (ObjectId → FactStatus)) NKind.duty)

open CnLaw.Objects CnLaw.Organization in
private abbrev PairedRule := RulePair.Rule (FactStatus × (ObjectId → FactStatus)) NKind FactStatus

private def pairedField : ClauseField PairedRule PairedRule := ⟨`pairedRule, id⟩

open CnLaw.Objects CnLaw.Organization in
#guard
  let read : ObjectId → ObjectId → FactStatus := fun context target =>
    .ofBool (context == ⟨"fixture.context"⟩ && target == ⟨"fixture.target"⟩)
  (pairedRuleTree.queryRule pairedRuleModel pairedField .established read
    (agreement := none)).toOption.any (fun answer => answer.status == .established &&
    answer.observations == [(`target, .established)]) &&
  ((pairedRuleTree .obj).queryRule pairedRuleModel pairedField .established read
    (agreement := none)).toOption.isNone

-- The fixed source adapter and the full interpretation-specific query
-- consume the same rule and contextual operands in all three cases.
open CnLaw.Objects CnLaw.Organization in
#guard
  let direct := pairedRuleTree.derivePairedQuery pairedRuleModel pairedField .established
  [FactStatus.established, .negated, .undetermined].all fun status =>
    let read : ObjectId → ObjectId → FactStatus := fun context target =>
      if context == ⟨"fixture.context"⟩ && target == ⟨"fixture.target"⟩ then status else .negated
    direct read == status &&
    (pairedRuleTree.queryRule pairedRuleModel pairedField .established read
      (agreement := none)).toOption.any (fun answer => answer.status == status)

-- A different coordinated phrase has two recipients and four nominal
-- members (including a nested pair). The same spelling of a verb does
-- not establish evidence about the wrong recipient or the wrong member.
open CnLaw.Objects in
private def scopedGoalFixture (role : UD.DepRel := .obl) : ClauseTree ReviewTypeBinding :=
  let token := fun (pos : UD.UPOS) (text : String) (key : Lean.Name) =>
    (ClauseTree.writtenToken pos text).withObjectBinding (some (key, ⟨key.toString⟩))
  let nominal := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .NOUN .projection
  let recipient := fun (key : Lean.Name) =>
    (ClauseTree.nativePhrase .ADP .adjunction
      [ClauseTree.writtenToken .ADP "to", (token .NOUN "recipient" key).withDependency .obl]).withDependency role
  let goal := fun (key : Lean.Name) => verb [recipient key, token .VERB "serve" `serve]
  let modifier : ClauseTree ReviewTypeBinding := PhraseStructure.Tree.adjoin
    { linguistic := some (.lex .VERB)
      note := some {
        description := ""
        syntaxCandidates := [{
          key := some `narrow
          fromTargets := [`members]
          target := `firstMember
          reason := "narrow attachment" }] } }
    [verb [goal `recipientA, comma, (goal `recipientB).withDependency .conj]]
  let firstMember : ClauseTree ReviewTypeBinding := PhraseStructure.Tree.node
    { linguistic := some (.lex .NOUN), note := some { description := "", syntaxRef := some `firstMember } }
    [token .NOUN "member" `a]
  let pair := (nominal [token .NOUN "member" `b, comma,
    (token .NOUN "member" `c).withDependency .conj]).withDependency .conj
  let group : ClauseTree ReviewTypeBinding := PhraseStructure.Tree.node
    { linguistic := some (.lex .NOUN), note := some { description := "", syntaxRef := some `members } }
    [firstMember, comma, pair, comma, (token .NOUN "member" `d).withDependency .conj]
  clause [(token .NOUN "actor" `actor).withDependency .nsubj,
    verb [token .VERB "develop" `develop, nominal [modifier, group]]]

open CnLaw.Objects CnLaw.Organization in
#guard
  let tree := scopedGoalFixture
  let alternative : SyntaxModelAlternative true (fun (all : Bool) (_ : Unit) => all) :=
    ⟨`narrow, false, .different () (by decide)⟩
  let query := SourceQuery.forNode tree { _root_.reading with
    source.quotation := String.join (tree.components.map (·.text)) } `narrow alternative
  let evidence : ObjectId → ObjectId → ObjectId → FactStatus := fun member action recipient =>
    if action != ⟨"serve"⟩ then .negated
    else if recipient == ⟨"recipientA"⟩ then .established
    else if recipient == ⟨"recipientB"⟩ && member != ⟨"c"⟩ then .established
    else .undetermined
  (query.evaluate (⟨none, ⟨"actor"⟩, evidence⟩ : ScopedModifierGoalsCase)).toOption ==
    some [(⟨"a"⟩, some .established), (⟨"b"⟩, some .established),
      (⟨"c"⟩, some .undetermined), (⟨"d"⟩, some .established)] &&
  (query.evaluate (⟨some `narrow, ⟨"actor"⟩, evidence⟩ : ScopedModifierGoalsCase)).toOption ==
    some [(⟨"a"⟩, some .established), (⟨"b"⟩, none), (⟨"c"⟩, none), (⟨"d"⟩, none)] &&
  (({query with originCertificate := none, tree := scopedGoalFixture .obj}).evaluate
    (⟨none, ⟨"actor"⟩, evidence⟩ : ScopedModifierGoalsCase)).toOption.isNone

-- A purpose link identifies the implemented action and independently
-- assessable relational goal. The test varies actual participant roles,
-- evidence for the two conditions and the link (not the printed words).
open CnLaw.Objects in
private def relationPurposeFixture (reverse : Bool := false)
    (comparisonRole : UD.DepRel := .obl) : ClauseTree ReviewTypeBinding :=
  let tok := fun (pos : UD.UPOS) (word : String) (key : Lean.Name) =>
    (ClauseTree.writtenToken pos word).withObjectBinding (some (key, ⟨key.toString⟩))
  let noun := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .NOUN .projection
  let modifier := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .NOUN .adjunction
  let actionObject := (noun [(tok .NOUN "kind" `kind).withDependency .compound,
    tok .VERB "train" `training]).withDependency .obj
  let principal := verb [tok .VERB "institute" `institute, actionObject]
  let left := (noun [modifier [tok .NOUN "students" `students,
    ClauseTree.writtenToken .PART "'s"], tok .NOUN "skill" `skill]).withDependency .nsubj
  let domains := modifier [tok .NOUN "science" `science, ClauseTree.writtenToken .CCONJ "&",
    (tok .NOUN "art" `art).withDependency .conj]
  let right := noun [domains, (tok .NOUN "learning" `learning).withDependency .compound,
    tok .NOUN "plan" `plan]
  let comparison := (ClauseTree.nativePhrase .ADP .adjunction
    [ClauseTree.writtenToken .ADP "with", right.withDependency .obl]).withDependency comparisonRole
  let embedded := (clause [left, verb [comparison, tok .VERB "align" `align]]).withDependency .ccomp
  let goal := (verb [tok .VERB "enable" `enable, embedded]).withDependency .conj
  let pair := (verb [principal, comma, goal]).withClauseLink .purpose
    (some (if reverse then 0 else 2)) (some (if reverse then 2 else 0))
  clause [(tok .NOUN "school" `school).withDependency .nsubj, pair]

open CnLaw.Objects CnLaw.Organization in
#guard
  let tree := relationPurposeFixture
  let model := LegalModel.mk { _root_.reading with
    source.quotation := String.join (tree.components.map (·.text)) } CnLaw.NKind.purpose
  let query := SourceQuery.forModel tree `purpose model
  let direct := RelationPurposeEvidence.direct
    (fun key => if key == ⟨"skill"⟩ || key == ⟨"plan"⟩ then .established else .negated)
    (fun act target => .ofBool (act == ⟨"institute"⟩ && target == ⟨"training"⟩))
    (fun relation left right => if relation == ⟨"align"⟩ && left == ⟨"skill"⟩ &&
      right == ⟨"plan"⟩ then .undetermined else .negated)
  let qualified := fun status => RelationPurposeEvidence.qualified
    (fun owner target => .ofBool (owner == ⟨"students"⟩ && target == ⟨"skill"⟩))
    (fun p a d => if p == ⟨"plan"⟩ && a == ⟨"learning"⟩ then
      if d == ⟨"science"⟩ then .established else if d == ⟨"art"⟩ then status else .negated
      else .negated)
    (fun a o k => .ofBool (a == ⟨"institute"⟩ && o == ⟨"training"⟩ && k == ⟨"kind"⟩))
    (fun r l v => .ofBool (r == ⟨"align"⟩ && l == ⟨"skill"⟩ && v == ⟨"plan"⟩))
  (query.evaluate (⟨⟨"school"⟩, direct⟩ : RelationPurposeCase)).toOption ==
    some (.established, .undetermined) &&
  (query.evaluate (⟨⟨"wrong"⟩, direct⟩ : RelationPurposeCase)).toOption ==
    some (.negated, .negated) &&
  [FactStatus.established, .undetermined, .negated].all (fun status =>
    (query.evaluate (⟨⟨"school"⟩, qualified status⟩ : RelationPurposeCase)).toOption ==
      some (.established, status)) &&
  (({query with originCertificate := none, tree := relationPurposeFixture true}).evaluate
    (⟨⟨"school"⟩, direct⟩ : RelationPurposeCase)).toOption.isNone &&
  (({query with originCertificate := none, tree := relationPurposeFixture false .obj}).evaluate
    (⟨⟨"school"⟩, direct⟩ : RelationPurposeCase)).toOption.isNone

-- Independently bound action/target pairs and a shared legal range.
-- A collective rather than distributive attachment, or incorrectly typed
-- direct object, is an invalid realization, not a missing case fact.
open CnLaw.Objects in
private def activityRangeFixture (distribution : AdjunctDistribution := .distributive)
    (role : UD.DepRel := .obj) : ClauseTree ReviewTypeBinding :=
  let tok := fun (pos : UD.UPOS) (word : String) (key : Lean.Name) =>
    (ClauseTree.writtenToken pos word).withObjectBinding (some (key, ⟨key.toString⟩))
  let noun := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .NOUN .projection
  let modVerb := ClauseTree.nativePhrase (Component := ReviewTypeBinding) .VERB .adjunction
  let member := (noun [modVerb [tok .VERB "join" `joins,
    (tok .NOUN "guild" `guild).withDependency .obj], (tok .NOUN "worker" `worker).withConditionInput `worker])
    |>.withDependency .nsubj
  let domain := (noun [modVerb [(tok .NOUN "statute" `statute).withDependency .nsubj,
    tok .VERB "define" `define], (tok .NOUN "range" `range).withConditionInput `range])
  let scope : ClauseTree ReviewTypeBinding := PhraseStructure.Tree.adjoin
    { linguistic := some (.lex .ADP),
      note := some { description := "", adjunctDistribution := distribution } }
    [ClauseTree.writtenToken .ADP "inside", domain]
  let operate := verb [(tok .VERB "repair" `repair).withConditionInput `repair,
    (noun [tok .NOUN "vehicle" `vehicle, comma,
      (tok .NOUN "machine" `machine).withDependency .conj]).withDependency role]
  let inspect := (verb [(tok .VERB "inspect" `inspect).withConditionInput `inspect,
    (tok .NOUN "building" `building).withDependency .obj]).withDependency .conj
  let activities := (verb [operate, comma, inspect]).withConditionGrouping .any
  (clause [member, (verb [scope, activities]).withConditionGrouping .all])
    |>.withConditionGrouping .all |>.withModelNames [`rangeRule]

open CnLaw.Objects CnLaw.Organization in
private def activityRangeRule :=
  let source := activityRangeFixture
  let reading := { _root_.reading with source.quotation := String.join (source.components.map (·.text)) }
  SourceQuery.forNode source reading `rangeRule
    (source.deriveRule reading `rangeRule (inferInstance : ConditionEvidence (ObjectId → FactStatus)) CnLaw.NKind.right)

open CnLaw.Objects CnLaw.Organization in
#guard
  let query := activityRangeRule
  let actual : ActivityRangeEvidence :=
    ⟨(fun who rel group => .ofBool (who == ⟨"worker"⟩ && rel == ⟨"joins"⟩ && group == ⟨"guild"⟩)),
      some (fun rule act => .ofBool (rule == ⟨"statute"⟩ && act == ⟨"define"⟩)),
      (fun scope action target => if scope == ⟨"range"⟩ && action == ⟨"repair"⟩ &&
        target == ⟨"machine"⟩ then .established else .undetermined), ⟨"repair"⟩, ⟨"machine"⟩⟩
  let status := fun (facts : ActivityRangeEvidence) =>
    (query.evaluate (⟨.established, facts⟩ : RuleCase ActivityRangeEvidence)).toOption.map (·.status)
  status actual == some .established &&
  status {actual with target := ⟨"vehicle"⟩} == some .undetermined &&
  status {actual with target := ⟨"building"⟩} == some .negated &&
  status {actual with sourced := some (fun _ _ => .undetermined)} == some .undetermined &&
  (({query with originCertificate := none, tree := activityRangeFixture .collective}).evaluate
    (⟨.established, actual⟩ : RuleCase ActivityRangeEvidence)).toOption.isNone &&
  (({query with originCertificate := none, tree := activityRangeFixture .distributive .obl}).evaluate
    (⟨.established, actual⟩ : RuleCase ActivityRangeEvidence)).toOption.isNone

-- Applicability and performance are independent evidence observations.
-- The selected local predicate and its direct object supply the
-- exact operands of the performance request; ambiguity fails closed.
open CnLaw.Objects in
private def nominalPerformanceFixture (fault : Nat := 0) : ClauseTree ReviewTypeBinding :=
  let tok := fun (pos : UD.UPOS) (word : String) => (ClauseTree.writtenToken pos word)
    |>.withObjectBinding (some (Lean.Name.mkSimple word, ⟨word⟩))
  let subject := (ClauseTree.nativePhrase .NOUN .projection [
    (tok .ADJ "eligible").withDependency .amod,
    (tok .NOUN "member").withConditionInput `member]).withDependency .nsubj
  let object := (ClauseTree.nativePhrase .NOUN .projection [
    (tok .NOUN "jurisdiction").withDependency (if fault == 3 then .obj else .nmod),
    tok .NOUN "statute"]).withDependency (if fault == 1 then .obl else .obj)
  let predicate := verb [tok .VERB "observe", object]
  let competing := verb [tok .VERB "competing"]
  let competing := if fault == 2 then competing else competing.withDependency .advmod
  (clause [subject, predicate, competing]).withModelNames [`performanceRule]

open CnLaw.Objects CnLaw.Organization in
private def nominalPerformanceQuery :=
  let source := nominalPerformanceFixture 0
  let reading := { _root_.reading with source.quotation := String.join (source.components.map (·.text)) }
  SourceQuery.forNode source reading `performanceRule
    (source.deriveRule reading `performanceRule
      (inferInstance : ConditionEvidence (ObjectId → FactStatus)) CnLaw.NKind.duty)

open CnLaw.Objects CnLaw.Organization in
#guard
  let actual : QualifiedNominalPerformanceCase := {
    scope := .established
    eligibility := {
      participant := ⟨"person"⟩
      unqualified := fun _ _ => .undetermined
      qualified := fun who head facet =>
        .ofBool (who == ⟨"person"⟩ && head == ⟨"member"⟩ && facet == ⟨"eligible"⟩) }
    performed := fun who action object qualifiers =>
      .ofBool (who == ⟨"person"⟩ && action == ⟨"observe"⟩ &&
        object == ⟨"statute"⟩ && qualifiers == [⟨"jurisdiction"⟩]) }
  (nominalPerformanceQuery.evaluate actual).toOption == some (.duty, .established, .established) &&
  (nominalPerformanceQuery.evaluate {actual with performed := fun _ _ _ _ => .undetermined}).toOption ==
    some (.duty, .established, .undetermined) &&
  (nominalPerformanceQuery.evaluate {actual with eligibility := {
    actual.eligibility with qualified := fun _ _ _ => .negated }}).toOption ==
      some (.duty, .negated, .negated) &&
  [1, 2, 3].all fun fault => (({nominalPerformanceQuery with originCertificate := none, tree := nominalPerformanceFixture fault}).evaluate actual).toOption.isNone

-- The local source and the actual referred source are distinct, even
-- when the payloads are definitionally equal. Alias chains preserve
-- their citing origins and one common semantic evaluation.
open CnLaw.Objects CnLaw.Organization in
#guard
  let aliasTree := (clause [ClauseTree.writtenToken .PRON "this"]).withModelNames [`alias]
  let aliasReading := { _root_.reading with source.quotation := "this" }
  let aliasQuery := (SourceQuery.forNode aliasTree aliasReading `alias
    nominalPerformanceQuery.value).withReference nominalPerformanceQuery
  let secondTree := (clause [ClauseTree.writtenToken .PRON "that"]).withModelNames [`secondAlias]
  let secondReading := { _root_.reading with source.quotation := "that" }
  let second := (SourceQuery.forNode secondTree secondReading `secondAlias
    aliasQuery.value).withReference aliasQuery
  let actual : QualifiedNominalPerformanceCase := {
    scope := .established
    eligibility := {
      participant := ⟨"person"⟩
      unqualified := fun _ _ => .undetermined
      qualified := fun _ _ _ => .established }
    performed := fun _ _ _ _ => .established }
  (second.evaluate SourceNodeCase.selected).toOption.any (fun node => node.quotation == "that") &&
  (second.evaluate actual).toOption == some (.duty, .established, .established) &&
  second.reference.any (fun ref => ref.path.map Prod.fst == [`alias, `performanceRule]) &&
  second.resolved.name == `performanceRule &&
  -- Equal values without an actual reference do not acquire a semantic source.
  ((SourceQuery.forNode secondTree secondReading `secondAlias aliasQuery.value).evaluate actual).toOption.isNone

-- A local predicate is not restricted to a pair. Its distinct immediate
-- grammatical roles, including an internally coordinated object, remain
-- named and can be queried independently.
open CnLaw.Objects in
private def multiRoleFrameFixture (duplicate : Bool := false) : ClauseTree ReviewTypeBinding :=
  let tok := fun (pos : UD.UPOS) (name : String) =>
    (ClauseTree.writtenToken pos name).withObjectBinding (some (Lean.Name.mkSimple name, ⟨name⟩))
  let targets := (ClauseTree.nativePhrase .NOUN .projection [
    tok .NOUN "first", comma, (tok .NOUN "second").withDependency .conj]).withDependency .obj
  verb ([tok .VERB "transfer", (tok .NOUN "actor").withDependency .nsubj,
    targets, (tok .NOUN "recipient").withDependency .iobj,
    (ClauseTree.nativePhrase .ADP .projection [
      ClauseTree.writtenToken .ADP "at", (tok .NOUN "place").withDependency .obl]).withDependency .obl] ++
    (if duplicate then [(tok .NOUN "other").withDependency .obj] else []))

open CnLaw.Objects in
#guard (multiRoleFrameFixture false).localPredicateFrame?.any fun frame =>
  frame.predicate == some ⟨"transfer"⟩ &&
  frame.headSource == ⟨[0]⟩ &&
  frame.arguments.length == 4 &&
  (frame.memberBindingsAt? .obj).any
    (fun members => members.map (·.source) == [⟨[2, 0]⟩, ⟨[2, 2]⟩]) &&
  (frame.memberBindingsAt? .obl).any
    (fun members => members.map (·.source) == [⟨[4, 1]⟩]) &&
  frame.membersAt? .nsubj == some [⟨"actor"⟩] &&
  frame.membersAt? .obj == some [⟨"first"⟩, ⟨"second"⟩] &&
  frame.membersAt? .iobj == some [⟨"recipient"⟩] &&
  frame.membersAt? .obl == some [⟨"place"⟩]

#guard (multiRoleFrameFixture true).localPredicateFrame?.isNone

-- The actual prepositional referent must have its local role. A same-text
-- wrong attachment cannot supply the relation merely by containing a noun.
#guard
  let tree := multiRoleFrameFixture false
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.objectBindings.any (·.1 == `place) then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    changed.localPredicateFrame?.isNone

open CnLaw.Objects in
formalized_article adverbialRoleFixture retained_from .enacted2020 where
  | S modifierFrame source 922 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.actor"⟩ => { explanation := "Subject." }
    | VERB as basisFrame
      | ADP .adjunction .advmod
        | ADP "according to", { explanation := "A syntactic preposition.", value := .fromSyntax }
        | NOUN "basis" .obl => model basis : ObjectId := ⟨"fixture.basis"⟩ => { explanation := "Reference." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "Predicate." }

#guard modifierFrame.basisFrame.predicate == some modifierFrame.act &&
  modifierFrame.basisFrame.membersAt? .advmod == some [modifierFrame.basis] &&
  modifierFrame.basisFrame.membersAt? .obj == none

#guard
  let original := modifierFrame.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``modifierFrame.basis then node.withDependency .obj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.predicateFrameFor? ``modifierFrame.basisFrame).any (fun frame =>
      (frame.membersAt? .advmod).isNone)


-- A subject clause, a content clause and an open complement each
-- preserve their entire original occurrence, not an inner object ID.
open CnLaw.Objects in
#guard
  let tok := fun (pos : UD.UPOS) (name : String) =>
    (ClauseTree.writtenToken pos name).withObjectBinding (some (Lean.Name.mkSimple name, ⟨name⟩))
  let tree := verb [tok .VERB "govern",
    (clause [tok .NOUN "one"]).withDependency .csubj,
    (clause [tok .NOUN "two"]).withDependency .ccomp,
    (verb [tok .VERB "act"]).withDependency .xcomp]
  tree.localPredicateFrame?.any fun frame =>
    frame.clauseAt? .csubj == some ⟨[1]⟩ &&
    frame.clauseAt? .ccomp == some ⟨[2]⟩ &&
    frame.clauseAt? .xcomp == some ⟨[3]⟩ &&
    (frame.membersAt? .csubj).isNone &&
    (frame.membersAt? .ccomp).isNone &&
    (frame.membersAt? .xcomp).isNone

-- An identified relation can own more than two independent named roles.
-- The bound object, named role and exact occurrence are not positional data.
open CnLaw.Objects in
private def semanticRelationFixture (fault : Nat := 0) : ClauseTree ReviewTypeBinding :=
  let tok := fun (pos : UD.UPOS) (name : String) (slot : SourceRelationSlot) =>
    let tree := ClauseTree.writtenToken pos name
    (if fault == 1 && name == "receiver" then tree
      else tree.withObjectBinding (some (Lean.Name.mkSimple name, ⟨name⟩))).withRelationSlot slot
  let receiver := if fault == 2 then SourceRelationSlot.participant ⟨"role.actor"⟩
    else .participant ⟨"role.recipient"⟩
  let property := if fault == 3 then SourceRelationSlot.identity else .attribute ⟨"property.degree"⟩
  clause [tok .NOUN "actor" (.participant ⟨"role.actor"⟩),
    verb [tok .VERB "act" (.participant ⟨"role.action"⟩),
      tok .NOUN "receiver" receiver,
      tok .NOUN "relation" .identity,
      tok .ADJ "degree" property]]

open CnLaw.Objects in
#guard (semanticRelationFixture 0).relationFrameAt? ⟨[]⟩ |>.any fun frame =>
  frame.relation.identity == ⟨"relation"⟩ &&
  frame.relation.source == ⟨[1, 2]⟩ &&
  frame.relation.binding.semanticSlot == some .identity &&
  frame.participants.length == 3 &&
  frame.participants.any (fun binding =>
    binding.slot == .participant ⟨"role.recipient"⟩ &&
    binding.identity == ⟨"receiver"⟩ && binding.source == ⟨[1, 1]⟩) &&
  frame.attributes.length == 1

#guard ([1, 2, 3] : List Nat).all fun fault =>
  ((semanticRelationFixture fault).relationFrameAt? ⟨[]⟩).isNone

-- A subconstituent without the actual identity cannot borrow another.
#guard ((semanticRelationFixture 0).relationFrameAt? ⟨[0]⟩).isNone

-- The author names the derived model and marks independent semantics at
-- source nodes. No constructor, type family, reading or window is supplied.
open CnLaw.Objects in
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

open CnLaw.Objects in
#guard
  let relation := derivedRelation.relation CnLaw.TemporalValidity.Day CnLaw.TemporalValidity.dateClock
  relation.history.id == ⟨"fixture.relation"⟩ &&
  relation.participants ⟨"role.actor"⟩ == some ⟨"fixture.actor"⟩ &&
  relation.participants ⟨"role.matter"⟩ == some ⟨"fixture.matter"⟩

/-- error: a source-derived sentence model requires a grammatical predicate or semantic relation slots -/
#guard_msgs in
formalized_article missingRelationSlots retained_from .enacted2020 where
  | S missingSlots source 911 "1" model relation
    | NOUN "甲" => model actor : CnLaw.Objects.ObjectId := ⟨"fixture.actor"⟩ => {}
    | NOUN "事项" => model matter : CnLaw.Objects.ObjectId := ⟨"fixture.matter"⟩ => {}

-- Nominal grouping names an actual qualified constituent, not a product
-- constructor. Multiple modifiers use precisely the same derived frame.
open CnLaw.Objects in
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

open CnLaw.Objects in
#guard nominalFrames.qualified.head == nominalFrames.head &&
  nominalFrames.qualified.qualifiers == [nominalFrames.firstQualifier, nominalFrames.secondQualifier] &&
  nominalFrames.qualified.source == ⟨[0]⟩ &&
  nominalFrames.qualified.headBinding.source == ⟨[0, 2]⟩ &&
  nominalFrames.qualified.modifierBindings.map (·.source) == [⟨[0, 0]⟩, ⟨[0, 1]⟩] &&
  nominalFrames.qualified.modifierBindings.map (·.dependency) == [some .amod, some .nmod] &&
  (nominalFrames.qualified.modifierAt? .amod).map (·.value) == some nominalFrames.firstQualifier &&
  (nominalFrames.qualified.modifierAt? .nmod).map (·.value) == some nominalFrames.secondQualifier &&
  (nominalFrames.qualified.modifierAt? .compound).isNone &&
  Observation.inProvision ⟨"scope"⟩ nominalFrames.qualified (fun _ _ _ => .established) == .undetermined &&
  Observation.inProvision ⟨"scope"⟩ nominalFrames.basis (fun law rule scope =>
    if law == nominalFrames.instrument && rule == nominalFrames.prescription && scope == ⟨"scope"⟩
      then .established else .negated) == .established

#guard
  let source := nominalFrames.syntax
  let changed : ClauseTree ReviewTypeBinding := source.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``nominalFrames.firstQualifier then node.withDependency .obj else node
  changed.components.map (·.text) == source.components.map (·.text) &&
    (changed.nominalFrameFor? ``nominalFrames.qualified).isNone

-- The same payload registry stores actual declared models on phrases and
-- leaves. A classification referent is not its category object's identity.
open CnLaw.Objects in
formalized_article namedPayloadArticle retained_from .enacted2020 where
  | S payloads source 913 "1"
    | NOUN model phraseObject : ObjectId := ⟨"fixture.phrase"⟩
      | NOUN "甲"
    | NOUN "乙" .nsubj => model categoryRef : ObjectRef :=
        (.category ⟨"fixture.system"⟩ ⟨"fixture.category"⟩) =>
          { explanation := "分类指称" }
    | NOUN model firstObject : ObjectId := ⟨"fixture.first"⟩ model secondObject : ObjectId := ⟨"fixture.second"⟩
      | NOUN "丙"

open CnLaw.Objects in
#guard
  let tree := payloads.syntax
  (tree.sourceBindingAt? ⟨[0]⟩).any (fun binding =>
    binding.declaration == ``payloads.phraseObject && binding.value == some payloads.phraseObject &&
      binding.referent.isNone) &&
  (tree.sourceBindingAt? ⟨[1]⟩).any (fun binding =>
    binding.declaration == ``payloads.categoryRef && binding.value.isNone &&
      binding.referent == some payloads.categoryRef) &&
  (tree.sourceBindingAt? ⟨[2]⟩).isNone &&
  (tree.subtreeAt ⟨[2]⟩).any (fun node =>
    (sourceBindingOfNamed ⟨[2]⟩ ``payloads.secondObject node.value).any
      (fun binding => binding.value == some payloads.secondObject)) &&
  (tree.subtreeAt ⟨[0]⟩).any (fun node =>
    (sourceBindingOfNamed ⟨[0]⟩ ``payloads.secondObject node.value).isNone)

-- The same source frame handles a whole declared subject clause and a
-- typed category referent; neither is replaced by an inner lexical ID.
open CnLaw.Objects in
formalized_article actualPredicateFrames retained_from .enacted2020 where
  | S copularFrame source 914 "1" model frame
    | S .csubj model conduct : ObjectId := ⟨"fixture.conduct"⟩
      | VERB "办理" => model lexicalAction : ObjectId := ⟨"fixture.innerAction"⟩ =>
          { explanation := "从句内部行为" }
    | AUX "为" .cop, { explanation := "系词，非独立对象", value := .fromSyntax }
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

open CnLaw.Objects in
#guard copularFrame.frame.clauseAt? .csubj == some ⟨[0]⟩ &&
  (copularFrame.frame.subjectBinding?.bind (·.value)) == some copularFrame.conduct &&
  copularFrame.frame.predicate == some copularFrame.priority &&
  copularFrame.frame.headSource == ⟨[2]⟩ &&
  (referenceFrame.frame.subjectBinding?).any (fun actor =>
    actor.value.isNone && actor.referent == some referenceFrame.actor && actor.source == ⟨[0]⟩) &&
  (referenceFrame.frame.membersAt? .nsubj).isNone &&
  (referenceFrame.frame.argumentAt? .nsubj).any (fun argument => argument.nominalFrames.isEmpty) &&
  referenceFrame.frame.membersAt? .obj == some [referenceFrame.target]

#guard
  let tree := copularFrame.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .csubj then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (changed.predicateFrameFor? ``copularFrame.frame).isNone

-- A mixed coordination of predications uses the grammatical members,
-- not the author's enumeration or a clause-specific result container.
open CnLaw.Objects in
formalized_article coordinatedPredicateFrames retained_from .enacted2020 where
  | S groupedFrames source 915 "1"
    | S as frames
      | S
        | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.groupActor"⟩ =>
            { explanation := "第一项主体" }
        | AUX "为" .cop, { explanation := "系词", value := .fromSyntax }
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

#guard groupedFrames.frames.length == 2 &&
  (groupedFrames.frames[0]?).any (fun frame =>
    frame.subjectBinding?.bind (·.value) == some groupedFrames.actor &&
    frame.predicate == some groupedFrames.basis) &&
  (groupedFrames.frames[1]?).any (fun frame =>
    frame.predicate == some groupedFrames.integration)

#guard
  let tree := groupedFrames.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``groupedFrames.integration then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (changed.predicateFramesFor? ``groupedFrames.frames).isNone

-- Nested nominal qualifications and coordinated compounds share the
-- same attachment and typed source resolver, keeping each local head.
open CnLaw.Objects in
formalized_article nestedNominalScopes retained_from .enacted2020 where
  | S nestedNominals source 916 "1"
    | NOUN as target
      | NOUN .adjunction .nmod
        | NOUN
          | NOUN "领域" .compound => model domain : ObjectId := ⟨"fixture.domain"⟩ =>
              { explanation := "领域限定人员" }
          | NOUN "人员" => model party : ObjectId := ⟨"fixture.party"⟩ =>
              { explanation := "制度覆盖对象" }
        | PART "的", { explanation := "人员限定制度", value := .fromSyntax }
      | NOUN
        | NOUN .compound
          | NOUN "培训" => model training : ObjectId := ⟨"fixture.training"⟩ =>
              { explanation := "制度方面" }
          | CCONJ "和"
          | NOUN "考核" .conj => model evaluation : ObjectId := ⟨"fixture.evaluation"⟩ =>
              { explanation := "并列制度方面" }
        | NOUN "制度" => model arrangement : ObjectId := ⟨"fixture.arrangement"⟩ =>
            { explanation := "制度中心" }

#guard nestedNominals.target.head == nestedNominals.arrangement &&
  (nestedNominals.target.directQualifications.filter (·.role == .compound)).map
    (·.modifier.value) == [nestedNominals.training, nestedNominals.evaluation] &&
  (nestedNominals.target.directQualifications.filter (·.role == .nmod)).map
    (·.modifier.value) == [nestedNominals.party] &&
  nestedNominals.target.qualifications.any (fun edge =>
    edge.governed.value == nestedNominals.party && edge.modifier.value == nestedNominals.domain) &&
  !(nestedNominals.target.directQualifications.any (fun edge => edge.modifier.value == nestedNominals.domain))

#guard
  let tree := nestedNominals.syntax
  let changed : ClauseTree ReviewTypeBinding := tree.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``nestedNominals.evaluation then node.withDependency .obj else node
  changed.components.map (·.text) == tree.components.map (·.text) &&
    (changed.nominalFrameFor? ``nestedNominals.target).isNone

-- Moving the identical marked domain to a different attachment changes
-- its governing nominal, not its identity. Preserve the source wording.
#guard
  let original := nestedNominals.syntax
  match original.children with
  | [target] =>
    match target.children with
    | [modifier, system] =>
      match modifier.children with
      | [person, particle] =>
        match person.children with
        | [domain, namedPerson] =>
          let personOnly : ClauseTree ReviewTypeBinding := RoseTree.node person.value [namedPerson]
          let modifierOnly : ClauseTree ReviewTypeBinding := RoseTree.node modifier.value [personOnly, particle]
          let moved : ClauseTree ReviewTypeBinding := RoseTree.node target.value [domain, modifierOnly, system]
          let changed : ClauseTree ReviewTypeBinding := RoseTree.node original.value [moved]
          changed.components.map (·.text) == original.components.map (·.text) &&
            (changed.nominalFrameFor? ``nestedNominals.target).any (fun frame =>
              frame.directQualifications.any (fun edge => edge.modifier.value == nestedNominals.domain &&
                edge.governed.value == nestedNominals.arrangement) &&
              !(frame.qualifications.any (fun edge => edge.modifier.value == nestedNominals.domain &&
                edge.governed.value == nestedNominals.party)))
        | _ => false
      | _ => false
    | _ => false
  | _ => false

-- Single structural observations reuse the generated condition rule.
-- The author merely marks the intended condition on its actual phrase.
open CnLaw.Objects in
formalized_article structuralConditionArticle retained_from .enacted2020 where
  | S nominalCondition source 917 "1"
    | S model obligation := CnLaw.NKind.duty
      | NOUN as qualified condition
        | VERB "退休" .acl => model status : ObjectId := ⟨"fixture.retired"⟩ =>
            { explanation := "修饰人员的实际身份" }
        | NOUN "人员" => model person : ObjectId := ⟨"fixture.person"⟩ =>
            { explanation := "被限定对象" }
      | VERB "保障"
  | S predicateCondition source 918 "1"
    | S model obligation := CnLaw.NKind.duty
      | VERB as comparison condition
        | ADJ "同" => model compare : ObjectId := ⟨"fixture.compare"⟩ =>
            { explanation := "述谓关系" }
        | NOUN "工" .obj => model work : ObjectId := ⟨"fixture.work"⟩ =>
            { explanation := "实际比较对象" }
      | VERB "实行"

open CnLaw.Organization in
#guard
  let states := [FactStatus.established, .negated, .undetermined]
  states.all fun status =>
    nominalCondition.obligation.activeStatus (.established, fun person condition =>
      if person == nominalCondition.person && condition == nominalCondition.status then status else .undetermined) == status &&
    predicateCondition.obligation.activeStatus (.established, fun compare work =>
      if compare == predicateCondition.compare && work == predicateCondition.work then status else .undetermined) == status

#guard nominalCondition.qualified.head == nominalCondition.person &&
  nominalCondition.qualified.qualifiers == [nominalCondition.status] &&
  predicateCondition.comparison.predicate == some predicateCondition.compare &&
  predicateCondition.comparison.singleComplement? == some predicateCondition.work

-- Concrete qualified members and the ordinary nominal argument share
-- their actual source binding. Independent qualification failure does
-- not erase an otherwise valid ordinary grammatical head.
open CnLaw.Objects in
formalized_article nominalArgumentViews retained_from .enacted2020 where
  | S argumentViews source 920 "1" model frame
    | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.viewsActor"⟩ =>
        { explanation := "实际主体" }
    | VERB "办理" => model action : ObjectId := ⟨"fixture.viewsAction"⟩ =>
        { explanation := "实际谓词" }
    | NOUN .obj
      | NOUN
        | ADJ "甲类" .amod => model firstQualifier : ObjectId := ⟨"fixture.viewsFirstQualifier"⟩ =>
            { explanation := "限定第一项" }
        | NOUN "事项" => model firstItem : ObjectId := ⟨"fixture.viewsFirstItem"⟩ =>
            { explanation := "第一项" }
      | CCONJ "和"
      | NOUN .conj
        | ADJ "乙类" .amod => model secondQualifier : ObjectId := ⟨"fixture.viewsSecondQualifier"⟩ =>
            { explanation := "限定第二项" }
        | NOUN "事项" => model secondItem : ObjectId := ⟨"fixture.viewsSecondItem"⟩ =>
            { explanation := "第二项" }
  | S malformedViews source 920 "2" model frame
    | NOUN "主体" .nsubj => model actor : ObjectId := ⟨"fixture.badActor"⟩ =>
        { explanation := "实际主体" }
    | VERB "办理" => model action : ObjectId := ⟨"fixture.badAction"⟩ =>
        { explanation := "实际谓词" }
    | NOUN .obj
      | ADJ "限定" .amod => model qualifier : ObjectId := ⟨"fixture.badQualifier"⟩ =>
          { explanation := "实际限定" }
      | NOUN "事项" => model target : ObjectId := ⟨"fixture.badTarget"⟩ =>
          { explanation := "实际对象" }

#guard (argumentViews.frame.argumentAt? .obj).any (fun argument =>
  argument.nominalFrames.map (·.head) == [argumentViews.firstItem, argumentViews.secondItem] &&
  argumentViews.frame.memberBindingsAt? .obj ==
    some (argument.nominalFrames.map (·.headBinding.optionalObject)))

#guard
  let original := malformedViews.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``malformedViews.qualifier then node.withDependency .obj else node
  changed.components.map (·.text) == original.components.map (·.text) &&
  (changed.predicateFrameFor? ``malformedViews.frame).any (fun frame =>
    frame.memberBindingsAt? .obj == malformedViews.frame.memberBindingsAt? .obj &&
    frame.qualifiedObject?.isNone)

-- A source frame preserves an independently typed semantic value at its
-- actual role, without making it a legal object. The nominalized auxiliary
-- has its own real object binding; a grammatical auxiliary is not a head.
open CnLaw.Objects in
formalized_article scopePayloadFixture retained_from .enacted2020 where
  | S scopedPredicate source 923 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.scopeActor"⟩ => { explanation := "Subject." }
    | VERB as predicate
      | ADV "each" .advmod => model scope : CnLaw.LegalModel.ScopeQuantifier := .universal =>
          { explanation := "An independently specified quantifier." }
      | ADV "carefully" .advmod => model manner : ObjectId := ⟨"fixture.manner"⟩ =>
          { explanation := "Manner, not quantification." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.scopeAct"⟩ => { explanation := "Action." }
      | NOUN .obj
        | PART "what", { explanation := "Nominalizer.", value := .fromSyntax }
        | AUX "can" => model capability : ObjectId := ⟨"fixture.capability"⟩ =>
            { explanation := "The actual nominalized concept." }
  | S modalScope source 923 "2" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.modalActor"⟩ => { explanation := "Subject." }
    | VERB "must" => model modal : CnLaw.NKind := .duty => { explanation := "Expressly modeled duty." }
    | VERB "act" .xcomp => model act : ObjectId := ⟨"fixture.modalAct"⟩ => { explanation := "Action." }

#guard scopedPredicate.predicate.quantifierAt? .advmod == some .universal &&
  (scopedPredicate.predicate.singleBindingAt? .advmod).isNone &&
  (scopedPredicate.predicate.quantifierBindingAt? .advmod).any (fun scope =>
    scope.referent.isNone && scope.declaration == ``scopedPredicate.scope &&
      (scopedPredicate.syntax.sourceBindingAt? scope.source).any (fun original =>
        original.value.isNone && original.declaration == scope.declaration)) &&
  scopedPredicate.predicate.membersAt? .obj == some [scopedPredicate.capability]

#guard modalScope.frame.modality? == some .duty && modalScope.frame.predicate.isNone &&
  (modalScope.frame.singleBindingAt? .xcomp).any (fun action => action.value == some modalScope.act)

#guard
  let original := scopedPredicate.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``scopedPredicate.scope then node.withDependency .amod else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.predicateFrameFor? ``scopedPredicate.predicate).any (fun frame =>
      frame.quantifierAt? .advmod == none && frame.quantifierAt? .amod == some .universal)

-- Same text and native role but two separate typed occurrences is still
-- ambiguous; do not deduplicate merely because both meanings agree.
#guard
  let original := scopedPredicate.syntax
  let duplicated : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let updated := match label with
      | .terminal cat tok =>
        if cat.fields.contains ``scopedPredicate.manner then
          .terminal { cat with payloads := cat.payloads.map fun payload =>
            if payload.declaration == some ``scopedPredicate.manner then
              { payload with identity := none, meaning := some (.quantifier .universal) }
            else payload } tok
        else label
      | _ => label
    RoseTree.node updated children
  original.components.map (·.text) == duplicated.components.map (·.text) &&
    (duplicated.predicateFrameFor? ``scopedPredicate.predicate).any (fun frame =>
      frame.quantifierAt? .advmod == none)


-- A modality on an actual auxiliary is distinct from the lexical event.
-- Multiple auxiliaries are allowed, but two actual typed modalities are
-- ambiguous even if they express the same value.
open CnLaw.Objects in
formalized_article auxiliaryModalityFixture retained_from .enacted2020 where
  | S auxiliaryModal source 924 "1" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.auxActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "must" .aux => model duty : NKind := .duty => { explanation := "Actual normative auxiliary." }
      | AUX "will" .aux, { explanation := "A grammatical auxiliary.", value := .fromSyntax }
      | VERB "act" => model act : ObjectId := ⟨"fixture.auxAct"⟩ => { explanation := "Event." }
      | NOUN "object" .obj => model target : ObjectId := ⟨"fixture.auxObject"⟩ => { explanation := "Object." }
  | S ambiguousModal source 924 "2" model frame
    | NOUN "actor" .nsubj => model actor : ObjectId := ⟨"fixture.duplicateAuxActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "must" .aux => model duty : NKind := .duty => { explanation := "First modality." }
      | AUX "ought" .aux => model duplicate : NKind := .duty => { explanation := "Second modality, not an alias." }
      | VERB "act" => model act : ObjectId := ⟨"fixture.duplicateAuxAct"⟩ => { explanation := "Event." }
      | NOUN "object" .obj => model target : ObjectId := ⟨"fixture.duplicateAuxObject"⟩ => { explanation := "Object." }

#guard auxiliaryModal.frame.predicate == some auxiliaryModal.act &&
  auxiliaryModal.frame.membersAt? .obj == some [auxiliaryModal.target] &&
  (auxiliaryModal.frame.singleBindingAt? .aux).isNone

#guard (auxiliaryModal.frame.modalityBinding?).any (fun binding =>
  binding.value == NKind.duty && binding.declaration == ``auxiliaryModal.duty &&
    binding.dependency == some .aux && binding.referent.isNone) &&
  ambiguousModal.frame.modality?.isNone

#guard
  let original := auxiliaryModal.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``auxiliaryModal.duty then node.withDependency .advmod else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.predicateFrameFor? ``auxiliaryModal.frame).any (fun frame =>
      frame.predicate == some auxiliaryModal.act && frame.modality?.isNone)


-- The same semantic source can generate the conditional norm at the root;
-- the author does not repeat its independent modal value in a root term.
open CnLaw.Objects in
formalized_article derivedModalRuleFixture retained_from .enacted2020 where
  | S automaticDuty source 925 "1" model obligation
    | NOUN .nsubj condition actor
      | NOUN "actor" => model actor : ObjectId := ⟨"fixture.ruleActor"⟩ => { explanation := "Qualified subject." }
    | VERB
      | AUX "must" .aux => model kind : NKind := .duty => { explanation := "Actual modality." }
      | VERB "perform" => model act : ObjectId := ⟨"fixture.ruleAct"⟩ => { explanation := "Action." }
      | NOUN "task" .obj => model target : ObjectId := ⟨"fixture.ruleTarget"⟩ => { explanation := "Object." }

#guard automaticDuty.obligation.effect.positions.map (·.modality.value) == [NKind.duty] &&
  automaticDuty.obligation.effect.governing.predicate == some automaticDuty.act
#guard [FactStatus.established, .negated, .undetermined].all fun state =>
  automaticDuty.obligation.activeStatus (.established, state) == state


-- A typed auxiliary which is not a legal modality does not select the
-- normative effect schema. The actual predicate frame is still inferred.
open CnLaw.Objects in
formalized_article nonModalAuxiliaryFixture retained_from .enacted2020 where
  | S nonModalAux source 925 "2" model frame
    | NOUN .nsubj condition actor
      | NOUN "actor" => model actor : ObjectId := ⟨"fixture.nonModalActor"⟩ => { explanation := "Subject." }
    | VERB
      | AUX "will" .aux => model future : ObjectId := ⟨"fixture.future"⟩ => { explanation := "Future quality, not a modality." }
      | VERB "perform" => model act : ObjectId := ⟨"fixture.nonModalAct"⟩ => { explanation := "Action." }
      | NOUN "task" .obj => model target : ObjectId := ⟨"fixture.nonModalTarget"⟩ => { explanation := "Object." }

#guard nonModalAux.frame.effect.predicate == some nonModalAux.act &&
  nonModalAux.frame.effect.modality?.isNone


-- A purely grammatical lexical carrier can govern a nominal whose head
-- carries a modality, with an actual content dependent. Mentioning a
-- right is not the assertion of a right: the governing frame's modality
-- stays absent. No invented declaration is assigned to the lexical carrier.
open CnLaw.Objects in
formalized_article nominalModalityFixture retained_from .enacted2020 where
  | S mentionedRight source 926 "1" model frame
    | NOUN "person" .nsubj => model person : ObjectId := ⟨"fixture.mentionPerson"⟩ => { explanation := "Subject." }
    | VERB "discusses", { explanation := "Grammatical carrier.", value := .fromSyntax }
    | NOUN .obj
      | VERB .acl
        | VERB "rest" => model rest : ObjectId := ⟨"fixture.mentionRest"⟩ => { explanation := "Content." }
      | NOUN "right" => model kind : NKind := .right => { explanation := "Mentioned right." }

#guard mentionedRight.frame.headSource == ⟨[1]⟩ && mentionedRight.frame.head.isNone &&
  mentionedRight.frame.predicate.isNone && mentionedRight.frame.modality?.isNone &&
  (mentionedRight.frame.argumentAt? .obj).any (fun argument =>
    argument.bindings.any (fun member =>
      member.value.isNone && member.declaration == ``mentionedRight.kind &&
      member.meaning == some (.modality .right) &&
      (mentionedRight.syntax.nominalMemberDependents? argument member .acl).any (fun contents =>
        contents == [⟨[2, 0]⟩] && contents.all (fun source =>
          (mentionedRight.syntax.predicateFrameAt? source).any (fun content =>
            content.predicate == some mentionedRight.rest && content.modality?.isNone)))))

#guard
  let original := mentionedRight.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .advcl else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    -- The earlier argument now retains the exact relative-predicate edge.
    -- It is stale after mutation and must be rejected. Read the actual
    -- changed argument to establish the absence of an .acl dependent.
    (mentionedRight.frame.argumentAt? .obj).any (fun arg => arg.bindings.any (fun member =>
      (changed.nominalMemberDependents? arg member .acl).isNone)) &&
    (changed.predicateFrameFor? ``mentionedRight.frame).any (fun frame =>
      (frame.argumentAt? .obj).any (fun arg => arg.bindings.any (fun member =>
        (changed.nominalMemberDependents? arg member .acl).any List.isEmpty)))


#guard (mentionedRight.syntax.normativeAscriptionFor? ``mentionedRight.frame).isNone

open CnLaw.Objects in
formalized_article assertedNominalModalityFixture retained_from .enacted2020 where
  | S assertedRight source 927 "1" model entitlement
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.assertedPerson"⟩ => { explanation := "Subject." }
    | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Affirmatively attributes a normative position." }
    | NOUN .obj
      | VERB .acl
        | VERB "rest" => model rest : ObjectId := ⟨"fixture.assertedRest"⟩ => { explanation := "Content." }
      | NOUN "right" => model kind : NKind := .right => { explanation := "Actual kind." }

#guard assertedRight.entitlement.effect.positions.map (·.modality.value) == [.right] &&
  assertedRight.entitlement.effect.positions.map (fun position => position.contents.map (·.predicate)) ==
    [[some assertedRight.rest]]

#guard
  let original := assertedRight.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withDependency .advcl else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``assertedRight.entitlement).isNone

-- Removing the actual holder cannot ascribe a normative position to an
-- arbitrary case participant, and an ambiguous direct modality cannot be
-- silently treated as absent merely because it has no unique value.
#guard
  let original := assertedRight.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .nsubj then node.withDependency .nmod else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``assertedRight.entitlement).isNone

#guard
  (ambiguousModal.syntax.fieldOccurrence? ``ambiguousModal.duty).any (fun (_, first) =>
    (ambiguousModal.syntax.fieldOccurrence? ``ambiguousModal.duplicate).any (fun (_, second) =>
      let original := assertedRight.syntax
      let changed : ClauseTree ReviewTypeBinding := RoseTree.node original.value (original.children ++ [first, second])
      (changed.predicateFrameFor? ``assertedRight.entitlement).any (fun frame =>
        frame.modality?.isNone && (changed.normativeAscriptionFor? ``assertedRight.entitlement).isNone)))


-- Nested lexical content, independently observed coordinated objects;
-- the relativizer and the grammatical wrapper are not extra predicates.
open CnLaw.Objects in
formalized_article assertedMembersFixture retained_from .enacted2020 where
  | S assertedMembers source 928 "1" model obligation
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.memberPerson"⟩ => { explanation := "Holder." }
    | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
    | NOUN .obj
      | VERB .adjunction .acl
        | VERB
          | VERB "maintain" => model maintain : ObjectId := ⟨"fixture.maintain"⟩ => { explanation := "Content." }
          | NOUN .obj
            | NOUN "order" => model order : ObjectId := ⟨"fixture.order"⟩ => { explanation := "First object." }
            | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
            | NOUN "unity" .conj => model unity : ObjectId := ⟨"fixture.unity"⟩ => { explanation := "Second object." }
        | PART "of", { explanation := "Relativizer.", value := .fromSyntax }
      | NOUN "duty" => model kind : NKind := .duty => { explanation := "Actual modality." }

#guard (assertedMembers.obligation.query.evaluate (NormativeMemberCase.mk .established
    (⟨assertedMembers.person, fun _ _ => .established, fun _ _ _ => .undetermined⟩ : QualifiedNominalEvidence) (.dependency .obj)
    (fun _ frame member => if frame.predicate != some assertedMembers.maintain then .undetermined
      else if member.value == some assertedMembers.order then .established else .negated))).toOption.any
  (fun (status, positions) => status == .established && positions.map (fun (kind, contents) =>
    (kind, contents.map (List.map (fun report => (report.member.value, report.status))))) ==
      [(.duty, [[(some assertedMembers.order, .established), (some assertedMembers.unity, .negated)]])])


-- A typed quantifier on a nested nominal is a semantic qualification
-- of that actual head, not a synthetic object or an outer quantifier.
open CnLaw.Objects in
formalized_article nominalMeaningFixture retained_from .enacted2020 where
  | S nestedMeaning source 929 "1"
    | NOUN as target
      | NOUN .nmod
        | DET "every" .det => model scope : ScopeQuantifier := .universal => { explanation := "Nested universal." }
        | NOUN "member" => model member : ObjectId := ⟨"fixture.quantifiedMember"⟩ => { explanation := "Nested head." }
      | NOUN "interest" => model interest : ObjectId := ⟨"fixture.quantifiedInterest"⟩ => { explanation := "Outer head." }
  | S duplicateMeaning source 929 "2"
    | NOUN as target
      | NOUN .nmod
        | DET "every" .det => model scope : ScopeQuantifier := .universal => { explanation := "First actual quantifier." }
        | DET "each" .det => model second : ScopeQuantifier := .universal => { explanation := "Second actual quantifier." }
        | NOUN "member" => model member : ObjectId := ⟨"fixture.duplicateMember"⟩ => { explanation := "Nested head." }
      | NOUN "interest" => model interest : ObjectId := ⟨"fixture.duplicateInterest"⟩ => { explanation := "Outer head." }

#guard nestedMeaning.target.head == nestedMeaning.interest &&
  nestedMeaning.target.qualifiers == [nestedMeaning.member] &&
  nestedMeaning.target.quantifierAt? nestedMeaning.target.headBinding.source == none &&
  nestedMeaning.target.meanings.any (fun edge =>
    edge.governed.value == nestedMeaning.member && edge.modifier.value.isNone &&
    edge.modifier.declaration == ``nestedMeaning.scope &&
    nestedMeaning.target.quantifierAt? edge.governed.source == some .universal)
#guard duplicateMeaning.target.meanings.length == 2 &&
  duplicateMeaning.target.meanings.all (fun edge => duplicateMeaning.target.quantifierAt? edge.governed.source == none)


-- A typed export chooses a legal property projection of the actual
-- nominal frame; the export keeps the same typed interpretation without
-- declaring a positional property constructor or its operands.
open CnLaw.Objects in
formalized_article nominalProjectionFixture retained_from .enacted2020 where
  | S projectedProperty source 930 "1"
    | NOUN export_term ownerProperty as property : (PropertyAttribution ObjectId ObjectId)
      | NOUN "owner" .nmod => model owner : ObjectId := ⟨"fixture.projectedOwner"⟩ => { explanation := "Actual owner." }
      | NOUN "property" => model asset : ObjectId := ⟨"fixture.projectedAsset"⟩ => { explanation := "Actual property." }

#guard projectedProperty.property == ⟨projectedProperty.owner, projectedProperty.asset⟩ &&
  projectedProperty.ownerProperty.exportedModel.value == projectedProperty.property
#guard
  let original := projectedProperty.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``projectedProperty.owner then node.withDependency .obj else node
  original.components.map (·.text) == changed.components.map (·.text) &&
    (changed.nominalProjectFor? (Value := CnLaw.Objects.PropertyAttribution CnLaw.Objects.ObjectId CnLaw.Objects.ObjectId)
      ``projectedProperty.property).isNone


-- The authority is a real basis modifier, not any nearby adverbial or
-- the head of a different content. General position, concrete
-- applicability, and raw performance remain separate.
open CnLaw.Objects in
formalized_article legalBasisFixture retained_from .enacted2020 where
  | S basisDuty source 931 "1" model obligation
    | NOUN .nsubj condition person
      | NOUN "person" => model person : ObjectId := ⟨"fixture.basisPerson"⟩ => { explanation := "Holder." }
    | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
    | NOUN .obj
      | VERB .adjunction .acl
        | ADP .adjunction .advmod
          | ADP "according to" => model basis : NormativeBasis := .sourceRequired => { explanation := "Legal source requirement." }
          | NOUN "law" .obl => model law : ObjectId := ⟨"fixture.basisLaw"⟩ => { explanation := "Actual source." }
        | VERB "pay" => model act : ObjectId := ⟨"fixture.basisAction"⟩ => { explanation := "Action." }
      | NOUN "duty" => model kind : NKind := .duty => { explanation := "Actual modality." }
#guard basisDuty.obligation.effect.positions.any (fun position => position.contents.any (fun frame =>
  frame.predicate == some basisDuty.act && (frame.legalBasisBinding?).map (·.value) == some basisDuty.law))
#guard [FactStatus.established, .negated, .undetermined].all fun authority =>
  let subject : QualifiedNominalEvidence :=
    ⟨basisDuty.person, fun _ _ => .established, fun _ _ _ => .undetermined⟩
  let facts : NormativePerformanceCase QualifiedNominalEvidence :=
    { scope := .established, subject,
      procedure := fun frame binding =>
        if binding.value == basisDuty.law && frame.predicate == some basisDuty.act
        then authority else .undetermined
      performed := fun _ => .established }
  let result : Except ConditionError (FactStatus × List (NKind × List NormativePerformanceReport)) :=
    basisDuty.obligation.query.evaluate facts
  result.toOption.any fun (duty, positions) =>
      duty == .established && positions.any (fun (kind, reports) =>
        kind == .duty && reports.length == 1 && reports.all (fun report =>
          report.duty == .established && report.procedure == authority &&
          report.performance == .established && report.fulfilled == authority))

-- Keep the same words, typed meaning and instrument, but change the
-- attachment or the preposition's actual oblique role. Neither is a basis.
#guard
  let original := basisDuty.syntax
  let wrongAttachment : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if children.any (fun child => child.value.cat.fields.contains ``basisDuty.basis) then
      node.withDependency .amod
    else node
  let wrongOblique : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``basisDuty.law then node.withDependency .nmod else node
  [wrongAttachment, wrongOblique].all fun changed =>
    changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``basisDuty.obligation).any fun frame =>
      frame.positions.all fun position =>
        position.contents.all (fun content => content.legalBasisBinding?.isNone)

-- Identical values still represent two actual source requirements; do
-- not choose the first. The mutation uses the real source occurrence.
#guard
  let original := basisDuty.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let sources := children.filter (fun child => child.value.cat.dependency == some .advmod &&
      child.children.any (fun part => part.value.cat.fields.contains ``basisDuty.basis))
    RoseTree.node label (children ++ sources)
  (changed.normativeAscriptionFor? ``basisDuty.obligation).any fun frame =>
    frame.positions.all fun position =>
      position.contents.all (fun content => content.legalBasisBinding?.isNone)


open CnLaw.Objects in
formalized_article sharedModalContentFixture retained_from .enacted2020 where
  | S rightsAndDuties source 932 "1" model position
    | NOUN .nsubj condition holder
      | NOUN "person" => model holder : ObjectId := ⟨"fixture.sharedHolder"⟩ => { explanation := "Holder." }
    | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Normative assertion." }
    | NOUN .obj
      | VERB .adjunction .acl
        | VERB "study" => model act : ObjectId := ⟨"fixture.sharedContent"⟩ => { explanation := "Shared action." }
        | PART "of", { explanation := "Relativizer.", value := .fromSyntax }
        , { description := "Applies separately to both modalities.", adjunctDistribution := .distributive }
      | NOUN
        | NOUN
          | NOUN "right" => model right : NKind := .right => { explanation := "Actual right." }
        | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
        | NOUN "duty" .conj => model duty : NKind := .duty => { explanation := "Actual duty." }
#guard rightsAndDuties.position.effect.positions.map (·.modality.value) == [.right, .duty]
#guard rightsAndDuties.position.effect.positions.all (fun p =>
    p.contents.map (·.predicate) == [some rightsAndDuties.act])
#guard [FactStatus.established, .negated, .undetermined].all fun access =>
  [FactStatus.established, .negated, .undetermined].all fun compliance =>
    (rightsAndDuties.position.query.evaluate (NormativeAscriptionCase.mk .established
      ⟨rightsAndDuties.holder, fun _ _ => .established, fun _ _ _ => .undetermined⟩
      (fun modality content => if content.predicate != some rightsAndDuties.act then .undetermined
        else if modality.value == .right then access else compliance))).toOption ==
      some (.established, [(.right, [access]), (.duty, [compliance])])

-- Same text, identities, and local dependency labels. A clause moved to
-- the first conjunct cannot supply the second conjunct's content.
#guard
  let original := rightsAndDuties.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    match children with
    | [modifier, group] =>
      if label.cat.dependency == some .obj && modifier.value.cat.dependency == some .acl then
        match group.children with
        | first :: rest => RoseTree.node label
            [RoseTree.node group.value (RoseTree.node first.value (modifier :: first.children) :: rest)]
        | _ => RoseTree.node label children
      else RoseTree.node label children
    | _ => RoseTree.node label children
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``rightsAndDuties.position).isNone

-- The very same structural attachment with no distributing
-- interpretation cannot yield two individual normative positions.
#guard
  let original := rightsAndDuties.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.dependency == some .acl then node.withReview "Unresolved distribution" else node
  changed.components.map (·.text) == original.components.map (·.text) &&
    (changed.normativeAscriptionFor? ``rightsAndDuties.position).isNone


-- Open enumeration and its actual scope are independently interpreted.
-- A non-exhaustive marker is not a fact about the additional candidate.
open CnLaw.Objects in
formalized_article enumerationFixture retained_from .enacted2020 where
  | S aspectsOpen source 933 "1"
    | NOUN as range
      | NOUN .nmod
        | NOUN "first" => model first : ObjectId := ⟨"fixture.enumFirst"⟩ => { explanation := "Listed." }
        | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.enumSecond"⟩ => { explanation := "Listed." }
      | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Not exhaustive." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.enumAspect"⟩ => { explanation := "Actual scope." }
  | S aspectsClosed source 933 "2"
    | NOUN as range
      | NOUN .nmod
        | NOUN "first" => model first : ObjectId := ⟨"fixture.enumFirst"⟩ => { explanation := "Listed." }
        | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.enumSecond"⟩ => { explanation := "Listed." }
      | PART "only" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .exhaustive => { explanation := "Exhaustive." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.enumAspect"⟩ => { explanation := "Actual scope." }
#guard [FactStatus.established, .negated, .undetermined].all fun extra =>
  (aspectsOpen.range.query.evaluate (EnumerationMembershipCase.mk aspectsOpen.first (fun _ _ => extra))).toOption == some .established &&
  (aspectsOpen.range.query.evaluate (EnumerationMembershipCase.mk ⟨"fixture.otherAspect"⟩ (fun scope candidate =>
    if scope == aspectsOpen.aspect && candidate == ⟨"fixture.otherAspect"⟩ then extra else .undetermined))).toOption == some extra &&
  (aspectsClosed.range.query.evaluate (EnumerationMembershipCase.mk ⟨"fixture.otherAspect"⟩ (fun _ _ => extra))).toOption == some .negated

-- Do not silently treat an extent marker on a different scope as open.
#guard
  let original := aspectsOpen.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``aspectsOpen.extent then node.withDependency .obj else node
  let query := { aspectsOpen.range.query with originCertificate := none, tree := changed }
  changed.components.map (·.text) == original.components.map (·.text) &&
    (query.evaluate (EnumerationMembershipCase.mk ⟨"fixture.otherAspect"⟩
      (fun _ _ => .established))).toOption.isNone
#guard
  let original := aspectsOpen.syntax
  let changed : ClauseTree ReviewTypeBinding := original.fold fun label children =>
    let duplicate := children.filter (fun child => child.value.cat.fields.contains ``aspectsOpen.extent)
    RoseTree.node label (children ++ duplicate)
  let query := { aspectsOpen.range.query with originCertificate := none, tree := changed }
  (query.evaluate (EnumerationMembershipCase.mk ⟨"fixture.otherAspect"⟩
    (fun _ _ => .established))).toOption.isNone

-- A list can qualify an actual inner head while the open extent and
-- scope head attach outside it. Only the real grouped qualifiers are
-- members; the intervening governing head does not become a member.
open CnLaw.Objects in
formalized_article nestedEnumerationFixture retained_from .enacted2020 where
  | S nestedAspects source 934 "1"
    | NOUN as range
      | NOUN .nmod
        | NOUN .nmod
          | NOUN "politics" => model politics : ObjectId := ⟨"fixture.nestedPolitics"⟩ => { explanation := "Listed." }
          | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
          | NOUN "culture" .conj => model culture : ObjectId := ⟨"fixture.nestedCulture"⟩ => { explanation := "Listed." }
        | NOUN "life" => model life : ObjectId := ⟨"fixture.nestedLife"⟩ => { explanation := "Inner governed head." }
      | PART "etc" .det => model extent : CnLaw.Interpretation.EnumerationExtent := .nonExhaustive => { explanation := "Open, no automatic membership." }
      | NOUN "aspect" => model aspect : ObjectId := ⟨"fixture.nestedAspect"⟩ => { explanation := "Actual outer category." }
#guard (nestedAspects.range.query.evaluate (EnumerationMembershipCase.mk nestedAspects.politics
  (fun _ _ => .negated))).toOption == some .established
#guard (nestedAspects.range.query.evaluate (EnumerationMembershipCase.mk nestedAspects.life
  (fun _ _ => .undetermined))).toOption == some .undetermined
#guard (nestedAspects.range.query.evaluate (EnumerationMembershipCase.mk ⟨"fixture.additionalAspect"⟩
  (fun scope candidate => if scope == nestedAspects.aspect && candidate == ⟨"fixture.additionalAspect"⟩
    then .established else .undetermined))).toOption == some .established


open CnLaw.Objects in
formalized_article sourceBenefitFixture retained_from .enacted2020 where
  | S conditionalBenefit source 935 "1" model entitlement
    | NOUN .nsubj condition actor
      | NOUN "holder" => model actor : ObjectId := ⟨"fixture.benefitHolder"⟩ => { explanation := "Actual holder." }
    | VERB .adjunction .advmod condition trigger
      | ADV "fully" .advmod => model degree : ObjectId := ⟨"fixture.benefitDegree"⟩ => { explanation := "Degree qualification, not an independent condition." }
      | VERB "qualify" => model trigger : ObjectId := ⟨"fixture.benefitTrigger"⟩ => { explanation := "Actual circumstance." }
      | NOUN .obj
        | NOUN "criterion" .nmod => model criterion : ObjectId := ⟨"fixture.triggerCriterion"⟩ => { explanation := "Qualification." }
        | NOUN "status" => model target : ObjectId := ⟨"fixture.triggerStatus"⟩ => { explanation := "Actual condition object." }
    | VERB "has" => model assertion : NormativeAscription := .ascribes => { explanation := "Actual ascription." }
    | NOUN .obj
      | VERB .adjunction .acl
        | ADP .adjunction .advmod
          | ADP "from" => model sourceRole : ArgumentStructure.ThetaRole := .source => { explanation := "Actual providers." }
          | NOUN .obl
            | NOUN "one" => model one : ObjectId := ⟨"fixture.firstProvider"⟩ => { explanation := "First source." }
            | CCONJ "and", { explanation := "Coordination.", value := .fromSyntax }
            | NOUN "two" .conj => model two : ObjectId := ⟨"fixture.secondProvider"⟩ => { explanation := "Second source." }
        | ADV "regularly" .advmod => model frequency : ObjectId := ⟨"fixture.frequency"⟩ => { explanation := "Not a source." }
        | VERB "receive" => model act : ObjectId := ⟨"fixture.benefitReceipt"⟩ => { explanation := "Actual action." }
        | NOUN "aid" .obj => model aid : ObjectId := ⟨"fixture.benefitAid"⟩ => { explanation := "Actual object." }
      | NOUN "right" => model kind : NKind := .right => { explanation := "Actual right." }
#guard
  (conditionalBenefit.syntax.conditionSource? `trigger).any (fun condition =>
    condition.role == .advmod &&
    match condition.content with
    | .predicate frame =>
      frame.predicate == some conditionalBenefit.trigger &&
      (frame.argumentAt? .advmod).any (fun argument =>
          argument.bindings.map (·.value) == [some conditionalBenefit.degree])
    | _ => false) &&
  (conditionalBenefit.syntax.conditionSource? `degree).isNone
#guard [FactStatus.established, .negated, .undetermined].all fun holder =>
  [FactStatus.established, .negated, .undetermined].all fun trigger =>
    (conditionalBenefit.entitlement.query.evaluate (NormativeMemberCase.mk .established
      (SourceConditionEvidence.mk fun source =>
        if source.role == .nsubj && source.binding.value == conditionalBenefit.actor then holder
        else if source.role == .advmod && source.binding.value == conditionalBenefit.trigger then
          match source.content with
          | .predicate frame => if frame.predicate == some conditionalBenefit.trigger &&
              frame.qualifiedObject?.any (fun nominal => nominal.head == conditionalBenefit.target &&
                nominal.qualifiers == [conditionalBenefit.criterion]) then trigger else .undetermined
          | _ => .undetermined
        else .undetermined)
      (.thematic .source) (fun modality content member =>
        if modality.value != .right || content.predicate != some conditionalBenefit.act then .undetermined
        else if member.value == some conditionalBenefit.one then .established else .negated))).toOption.any
      (fun (scope, positions) => scope == holder.and trigger &&
        positions.map (fun (kind, contents) =>
          (kind, contents.map (List.map (fun report => (report.member.value, report.status))))) ==
            [(.right, [[(some conditionalBenefit.one,.established),(some conditionalBenefit.two,.negated)]])])


-- Distinguish the actual nested target of each predicative qualifier.
-- These are structural links, not an automatic assertion that every
-- modifier is a legal applicability condition.
open CnLaw.Objects in
formalized_article nestedPredicateQualificationsFixture retained_from .enacted2020 where
  | S qualifiedWork source 936 "1"
    | NOUN as workFrame
      | NOUN .nmod
        | VERB .adjunction .acl
          | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engages"⟩ => { explanation := "Actual activity relation." }
          | NOUN "field" .obj => model field : ObjectId := ⟨"fixture.field"⟩ => { explanation := "Actual activity field." }
        | NOUN "person" => model person : ObjectId := ⟨"fixture.workPerson"⟩ => { explanation := "Actual owner." }
      | ADJ .adjunction .amod
        | ADP .adjunction .obl
          | ADP "to", { explanation := "Actual beneficiary.", value := .fromSyntax }
          | NOUN "people" .obl => model people : ObjectId := ⟨"fixture.workPeople"⟩ => { explanation := "Actual beneficiary." }
        | ADJ "useful" => model useful : ObjectId := ⟨"fixture.workUseful"⟩ => { explanation := "Actual benefit predicate." }
      | ADJ "creative" .amod => model creative : ObjectId := ⟨"fixture.workCreative"⟩ => { explanation := "Actual attribute." }
      | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual outer head." }

#guard qualifiedWork.workFrame.head == qualifiedWork.work &&
  qualifiedWork.workFrame.qualifications.map (fun edge => (edge.governed.value, edge.modifier.value)) ==
    [(qualifiedWork.work, qualifiedWork.person),(qualifiedWork.work, qualifiedWork.creative)]
#guard qualifiedWork.workFrame.predications.map (fun edge =>
  (edge.governed.value, edge.role, (qualifiedWork.syntax.predicateFrameAt? edge.attachment).bind (·.predicate))) ==
    [(qualifiedWork.person,.acl,some qualifiedWork.engages),(qualifiedWork.work,.amod,some qualifiedWork.useful)]

-- Both qualifying predicates are marked conditions on real nested heads.
-- A provider receives the actual nominal owner of each occurrence;
-- the object of a qualifier does not become its nominal owner.
open CnLaw.Objects in
formalized_article nestedPredicateConditionsFixture retained_from .enacted2020 where
  | S nestedWork source 937 "1" model supportRule
    | NOUN .nsubj condition actor
      | NOUN "state" => model actor : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual normative actor." }
    | VERB
      | ADP .adjunction .obl
        | ADP "for", { explanation := "Actual target of support.", value := .fromSyntax }
        | NOUN .obl
          | NOUN .nmod
            | VERB .adjunction .acl condition engages
              | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engaged"⟩ => { explanation := "Actual activity relation." }
              | NOUN "field" .obj => model field : ObjectId := ⟨"fixture.field"⟩ => { explanation := "Actual field." }
            | NOUN "person" => model person : ObjectId := ⟨"fixture.person"⟩ => { explanation := "Actual owner." }
          | ADJ .adjunction .amod condition useful
            | ADP .adjunction .obl
              | ADP "to", { explanation := "Actual beneficiary.", value := .fromSyntax }
              | NOUN "people" .obl => model people : ObjectId := ⟨"fixture.people"⟩ => { explanation := "Actual beneficiary." }
            | ADJ "useful" => model useful : ObjectId := ⟨"fixture.useful"⟩ => { explanation := "Actual benefit relation." }
          | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual support target." }
      | VERB "support" => model duty : NKind := .duty => { explanation := "Actual normative effect." }
      | NOUN .obj
        | NOUN "encourage" => model encourage : ObjectId := ⟨"fixture.encourage"⟩ => { explanation := "Actual measure." }
        | CCONJ "and", { explanation := "Separate measures.", value := .fromSyntax }
        | NOUN "assist" .conj => model assist : ObjectId := ⟨"fixture.assist"⟩ => { explanation := "Actual measure." }

#guard nestedWork.syntax.conditionSource? `engages |>.any (fun condition =>
  condition.governed.any (·.value == nestedWork.person) && condition.role == .acl &&
    (match condition.content with
    | .predicate frame => frame.predicate == some nestedWork.engages &&
        frame.singleComplement? == some nestedWork.field
    | _ => false))
#guard nestedWork.syntax.conditionSource? `useful |>.any (fun condition =>
  condition.governed.any (·.value == nestedWork.work) && condition.role == .amod &&
    (match condition.content with
    | .predicate frame => frame.predicate == some nestedWork.useful &&
        frame.singleComplement? == some nestedWork.people
    | _ => false))
#guard (nestedWork.syntax.normativeFrameFor? ``nestedWork.supportRule).any (fun frame =>
  frame.qualifyingPredications.length == 2 &&
    frame.qualifyingPredications.any (fun q => q.target.value == some nestedWork.person &&
      q.role == .acl && q.predicate.predicate == some nestedWork.engages) &&
    frame.qualifyingPredications.any (fun q => q.target.value == some nestedWork.work &&
      q.role == .amod && q.predicate.predicate == some nestedWork.useful))

-- A typed determiner attached to an actual group is its scope, not a
-- third participant or an obstacle to the group's independent members.
open CnLaw.Objects CnLaw.LegalModel in
formalized_article quantifiedGroupFixture retained_from .enacted2020 where
  | S quantifiedGroup source 938 "1" model frame
    | NOUN .nsubj
      | DET "any" => model scope : ScopeQuantifier := .universal => { explanation := "Quantifies the actual group." }
      | NOUN .any
        | NOUN "first" => model first : ObjectId := ⟨"fixture.quantifiedFirst"⟩ => { explanation := "First subject category." }
        | CCONJ "or", { explanation := "Alternative categories.", value := .fromSyntax }
        | NOUN "second" .conj => model second : ObjectId := ⟨"fixture.quantifiedSecond"⟩ => { explanation := "Second subject category." }
    | VERB "act" => model act : ObjectId := ⟨"fixture.quantifiedAction"⟩ => { explanation := "Actual action." }

#guard quantifiedGroup.frame.membersAt? .nsubj == some [quantifiedGroup.first, quantifiedGroup.second] &&
  (quantifiedGroup.frame.argumentAt? .nsubj).any (fun argument =>
    argument.nominalFrames.map (·.head) == [quantifiedGroup.first, quantifiedGroup.second] &&
    argument.nominalFrames.all (fun member =>
      (member.meaningBindingAt? member.headBinding.source .det SourceAtomicMeaning.quantifier?).any fun marker =>
        marker.value == .universal && marker.source == ⟨[0,0]⟩ &&
          marker.declaration == ``quantifiedGroup.scope)) &&
  (quantifiedGroup.syntax.subtreeAt ⟨[0,0]⟩).any (fun (node : ClauseTree ReviewTypeBinding) =>
    (ClauseTree.nominalScopeMarker? node).any (fun binding =>
      binding.declaration == ``quantifiedGroup.scope && binding.value.isNone))
-- Same source text but an object-valued determinant is not the typed
-- group scope, and cannot be silently discarded as an unrelated payload.
#guard
  let changed : ClauseTree ReviewTypeBinding := quantifiedGroup.syntax.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if label.cat.fields.contains ``quantifiedGroup.scope then
      ClauseTree.annotate (fun c => { c with payloads := c.payloads.map (fun binding =>
        { binding with identity := some ⟨"fixture.notScope"⟩, meaning := none }) }) node
    else node
  changed.components.map (·.text) == quantifiedGroup.syntax.components.map (·.text) &&
    (changed.predicateFrameFor? ``quantifiedGroup.frame).isNone

-- An actual argument's alternatives can be individual evidence operands.
-- The compiler reads the native grouping, and each observed field must
-- belong to this very predicate and its actual nominal owner.
open CnLaw.Objects in
formalized_article nestedMemberConditionsFixture retained_from .enacted2020 where
  | S fieldWork source 939 "1" model rule
    | NOUN .nsubj condition state
      | NOUN "state" => model state : ObjectId := ⟨"fixture.state"⟩ => { explanation := "Actual normative actor." }
    | VERB
      | ADP .adjunction .obl
        | ADP "for", { explanation := "Target of support.", value := .fromSyntax }
        | NOUN .obl
          | NOUN .nmod
            | VERB .adjunction .acl
              | VERB "engaged" => model engages : ObjectId := ⟨"fixture.engaged"⟩ => { explanation := "Actual activity relation." }
              | NOUN .obj .any
                | NOUN "science" => model science : ObjectId := ⟨"fixture.science"⟩ => { explanation := "Actual alternative field." }
                | CCONJ "or", { explanation := "Alternative scope.", value := .fromSyntax }
                | NOUN "art" .conj => model art : ObjectId := ⟨"fixture.art"⟩ => { explanation := "Actual alternative field." }
            | NOUN "person" => model person : ObjectId := ⟨"fixture.person"⟩ => { explanation := "Actual owner." }
          | NOUN "work" => model work : ObjectId := ⟨"fixture.work"⟩ => { explanation := "Actual support target." }
      | VERB "support" => model duty : NKind := .duty => { explanation := "Actual normative effect." }
      | NOUN .obj
        | NOUN "encourage" => model encourage : ObjectId := ⟨"fixture.encourage"⟩ => { explanation := "Actual measure." }

#guard [`science, `art].all (fun key =>
  (fieldWork.syntax.conditionSource? key).any (fun condition =>
    condition.governed.any (·.value == fieldWork.person) && condition.role == .obj &&
    (match condition.content with
    | .predicate frame => frame.predicate == some fieldWork.engages &&
        (frame.membersAt? .obj).any (·.contains condition.binding.value)
    | _ => false)))
#guard (fieldWork.syntax.conditionSource? `science).any (fun c => c.binding.value == fieldWork.science)
#guard (fieldWork.syntax.conditionSource? `art).any (fun c => c.binding.value == fieldWork.art)



open CnLaw CnLaw.Syntax CnLaw.Objects CnLaw.LegalModel
namespace SharedPredicateRoleFixture
edition_family for registered "shared-predicate-role" titled "Shared predicate roles" where
  enacted ("initial", 20200101)
  amended ("later", 20210101)

formalized_article sharedPredicateRoles retained_from .enactedinitial where
  | S sharedRoles source 995 "1"
      ({ conclusion := "Actual roles.", scopeNote := "Only selected syntax.", value := some frames })
    | NOUN .nsubj
      | NOUN "agency" => model actor : ObjectId := ⟨"fixture.sharedRole.actor"⟩ => { explanation := "Actual subject." }
      | CCONJ "and" retained_from .amendedlater
      | NOUN "board" .conj retained_from .amendedlater => model category : ObjectRef := (.category ⟨"fixture.sharedRole.classes"⟩ ⟨"fixture.sharedRole.board"⟩) => { explanation := "Actual category." }
    | VERB as frames
      | ADV .adjunction .advmod
        | ADV "each" => model scope : RelationalNormEffect := ⟨.procedure, some .universal⟩ => { explanation := "Shared quantifier." }
        , { description := "Each actual predicate.", adjunctDistribution := .distributive }
      | VERB
        | ADP .adjunction .obl
          | ADP "by", { explanation := "Actual oblique." }
          | NOUN "council" .obl => model council : ObjectId := ⟨"fixture.sharedRole.council"⟩ => { explanation := "Actual endpoint." }
        | VERB "created" => model created : ObjectId := ⟨"fixture.sharedRole.created"⟩ => { explanation := "Creation." }
      | CCONJ "and"
      | VERB .conj
        | PRON "it" .obl => model referred := sharedRoles.council => { explanation := "Same actual endpoint reference." }
        | VERB "answer" => model answer : ObjectId := ⟨"fixture.sharedRole.answer"⟩ => { explanation := "Accountability." }

#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (sharedRoles.modelAt edition).any fun m =>
    m.expected.length == 2 &&
    m.expected.map (·.predicate) == [some sharedRoles.created, some sharedRoles.answer] &&
    m.expected.all (fun frame =>
      frame.quantifierAt? .advmod == some .universal &&
      (frame.memberBindingsAt? .nsubj).any (fun members =>
        members.map (fun b => b.referent.orElse (fun _ => b.value.map ObjectRef.object)) ==
          (if edition == .amendedlater then [some (.object sharedRoles.actor), some sharedRoles.category]
           else [some (.object sharedRoles.actor)])) &&
      (frame.quantifierBindingAt? .advmod).any (fun q =>
        q.declaration == ``sharedRoles.scope &&
        q.meaning == some (.relationalEffect .procedure (some .universal)) &&
        q.source.toList == [1,0,0] &&
        (sharedRoles.retainedSyntax edition).join.any (fun tree =>
          (tree.sourceBindingAt? q.source).any (fun origin => origin.declaration == q.declaration)))) &&
    m.expected.all (fun frame => frame.membersAt? .obl == some [sharedRoles.council])

#guard [Edition.enactedinitial, .amendedlater].all fun edition =>
  (sharedRoles.council.queryAt edition).any fun council =>
    (sharedRoles.referred.queryAt edition).any fun pronoun =>
      pronoun.value == council.value && pronoun.referencesExactly council &&
      !pronoun.referencesExactly pronoun

end SharedPredicateRoleFixture


namespace SharedNestedModifierFixture
open CnLaw CnLaw.Objects

-- The same qualified owner is distributed over two distinct directions,
-- which are themselves modifiers of one actual nominal head. Merging the
-- inner source graph must not double-count the owner's local qualification.
formalized_article sharedNestedModifierFixture retained_from .enacted2020 where
  | S qualifiedSharedOwner source 996 "1"
    | NOUN as planFrame
      | NOUN .adjunction .nmod
        | NOUN .adjunction .nmod
          , { description := "The owner governs both directions.", adjunctDistribution := .distributive }
          | ADJ "public" .amod => model publicKind : ObjectId := ⟨"fixture.nestedOwner.public"⟩ => { explanation := "Qualification of the one actual owner." }
          | NOUN "agency" => model agency : ObjectId := ⟨"fixture.nestedOwner.agency"⟩ => { explanation := "Actual owner." }
        | NOUN
          | NOUN "reform" => model reform : ObjectId := ⟨"fixture.nestedOwner.reform"⟩ => { explanation := "First direction." }
          | CCONJ "and"
          | NOUN "training" .conj => model training : ObjectId := ⟨"fixture.nestedOwner.training"⟩ => { explanation := "Second direction." }
      | NOUN "plan" => model plan : ObjectId := ⟨"fixture.nestedOwner.plan"⟩ => { explanation := "Outer nominal head." }
  | S repeatedQualification source 996 "2"
    | NOUN as qualificationFrame
      | ADJ "public" .amod => model first : ObjectId := ⟨"fixture.repeated.public"⟩ => { explanation := "First source occurrence." }
      | ADJ "public" .amod => model second : ObjectId := ⟨"fixture.repeated.anotherPublic"⟩ => { explanation := "A second independent qualification at a distinct occurrence." }
      | NOUN "agency" => model agency : ObjectId := ⟨"fixture.repeated.agency"⟩ => { explanation := "Actual owner." }

open qualifiedSharedOwner in
#guard (qualifiedSharedOwner.syntax.subtreeAt ⟨[0]⟩).any fun (part : ClauseTree ReviewTypeBinding) =>
  part.nominalFrames.any fun frames =>
    match frames with
    | [frame] =>
      frame.head == plan &&
      frame.directQualifications.map (·.modifier.value) == [reform,training] &&
      (frame.qualifications.filter (fun edge => edge.modifier.value == agency)).length == 2 &&
      (frame.qualifications.filter (fun edge => edge.modifier.value == publicKind)).length == 1 &&
      frame.qualifications.any (fun edge => edge.role == .amod && edge.governed.value == agency &&
        edge.governed.source.toList == [0,0,1] && edge.modifier.source.toList == [0,0,0]) &&
      frame.directQualifications.all (fun direction => frame.qualifications.any (fun edge =>
        edge.role == .nmod && edge.governed == direction.modifier &&
        edge.modifier.value == agency && edge.modifier.source.toList == [0,0,1]))
    | _ => false

-- Same referent at genuinely distinct modifier occurrences remains invalid;
-- their equal object identity cannot be used to erase either source edge.
#guard (repeatedQualification.syntax.subtreeAt ⟨[0]⟩).any fun (part : ClauseTree ReviewTypeBinding) =>
  match part.children with
  | [first, _, head] =>
    let malformed : ClauseTree ReviewTypeBinding := RoseTree.node part.value [first,first,head]
    part.nominalFrames.isSome &&
    malformed.components.map (·.text) == part.components.map (·.text) &&
    (malformed.sourceBindingAt? ⟨[0]⟩).any (fun a =>
      (malformed.sourceBindingAt? ⟨[1]⟩).any (fun b => a.value == b.value && a.source != b.source)) &&
    malformed.nominalFrames.isNone
  | _ => false

-- A wrong role is not recovered by the exact-edge union.
#guard (qualifiedSharedOwner.syntax.subtreeAt ⟨[0]⟩).any fun (part : ClauseTree ReviewTypeBinding) =>
  let malformed : ClauseTree ReviewTypeBinding := part.fold fun label children =>
    let node : ClauseTree ReviewTypeBinding := RoseTree.node label children
    if node.components.map (·.text) == ["public"] then node.withDependency .obj else node
  malformed.components.map (·.text) == part.components.map (·.text) &&
    malformed.nominalFrames.isNone

end SharedNestedModifierFixture
