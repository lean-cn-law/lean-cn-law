import CnLaw.Syntax.RuleConditions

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
  (verb [ClauseTree.writtenToken .VERB "acts"]).withConditionSubject `eligible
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
    answer.subject == some (⟨[0,0]⟩, `eligible) &&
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

-- Same words as a predicate pair, but the second action is attached as an object.
/-- error: expected a predicate head or conjunct in the condition -/
#guard_msgs in
#check
  (| S
    | VERB
      | S .conditional condition
        | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => {}
        | VERB "执行" .obj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => {}
      | VERB
        | VERB "逮捕")

/-- error: ambiguous condition predicates require a grouping -/
#guard_msgs in
#check
  (| S
    | VERB
      | S .conditional condition
        | VERB
          | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approval"⟩ => {}
          | VERB "决定" .conj => model authorize : CnLaw.Objects.ObjectId := ⟨"test.decision"⟩ => {}
        | VERB "执行" => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.execution"⟩ => {}
      | VERB
        | VERB "逮捕")

-- An ordinary coordination has no evidence operation. Explicit connectives
-- require separate operands, and mixed readings need different tree levels.
/-- error: expected separate condition operands -/
#guard_msgs in
#check
  (| S
    | VERB
      | VERB "批准"
      | CCONJ "或者" .any
      | VERB "决定" .conj)

/-- error: nest mixed condition groups explicitly -/
#guard_msgs in
#check
  (| S
    | VERB
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => {}
      | CCONJ "或者" .any
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => {}
      | CCONJ "并" .all
      | VERB "执行" .conj => model executeCase : CnLaw.Objects.ObjectId := ⟨"test.executeCase"⟩ => {})

/-- error: misplaced condition coordinator -/
#guard_msgs in
#check
  (| S
    | VERB
      | CCONJ "或者" .any
      | VERB "批准" => model approve : CnLaw.Objects.ObjectId := ⟨"test.approve"⟩ => {}
      | VERB "决定" .conj => model decideCase : CnLaw.Objects.ObjectId := ⟨"test.decideCase"⟩ => {})

/-- error: expected one focal sibling for the clause relation -/
#guard_msgs in
#check
  (| S
    | VERB
      | S .conditional
        | VERB "批准"
      | VERB
        | VERB "执行"
      | VERB
        | VERB "决定")

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
#check
  (| S
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "规定"
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => {}
      | VERB
        | VERB "管理")

/-- error: condition must name a unique operand within this scope -/
#guard_msgs in
#check
  (| S
    | VERB
      | ADP .adjunction condition
        | ADP "依照"
        | NOUN "法律" => model statute : CnLaw.Objects.ObjectId := ⟨"law"⟩ => {}
        | NOUN "规定" => model basis : CnLaw.Objects.ObjectId := ⟨"basis"⟩ => {}
      | ADP .adjunction condition
        | NOUN "途径" => model route : CnLaw.Objects.ObjectId := ⟨"route"⟩ => {}
      | VERB
        | VERB "管理")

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
