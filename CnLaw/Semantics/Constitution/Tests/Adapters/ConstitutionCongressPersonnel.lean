-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Kernel.Source.EnumerationProjection
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
import CnLaw.Kernel.Syntax.Tree.Nominal
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«004-EthnicRelations»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«030-AdministrativeDivisions»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«031-SpecialAdministrativeRegions»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»

/-! Native source review for the twelve actual personnel items. -/

namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel
open CnLaw CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment
open CnLaw.Semantics.Constitution StateInstitution GeneralPrinciple Personnel
open CnLaw.Semantics.Constitution.Compatibility.CongressPersonnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

private def inputs : List Author := registered_articles%

/-! Independent finite comparison inputs preserved verbatim from the old
reviewer; the actual meaning and sources below are ordinary tree queries. -/
private def selectionExpected4 : String × List Power :=
  ("选举中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩])

private def selectionExpected5 : String × List Power :=
  ("根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩,⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩])

private def selectionExpected6 : String × List Power :=
  ("选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选",[⟨npcOrgId,.elect,.militaryChair,none⟩,⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩])

private def selectionExpected7 : String × List Power :=
  ("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩])

private def selectionExpected8 : String × List Power :=
  ("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩])

private def selectionExpected9 : String × List Power :=
  ("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])

private def removalExpected1 : String × List Power :=
  ("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩])

private def removalExpected2 : String × List Power :=
  ("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩])

private def removalExpected3 : String × List Power :=
  ("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩])

private def removalExpected4 : String × List Power :=
  ("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩])

private def removalExpected5 : String × List Power :=
  ("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩])

private def removalExpected6 : String × List Power :=
  ("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])

-- Numbering and the final delimiter belong to the actual source location,
-- not to the normative action text. Internal separators are not removed:
-- one item can have several independent action/nomination clauses.
private def bodyText {db : Registry Edition} {key} {s : Selected db key}
    (item : Cursor s) : Option String := do
  let opening :: rest ← item.children | none
  let closing ← rest.getLast?
  let middle := rest.dropLast
  guard (opening.node.children.isEmpty && closing.node.children.isEmpty &&
    opening.node.row.grammar.category == .lex .PUNCT &&
    closing.node.row.grammar.category == .lex .PUNCT && !middle.isEmpty)
  return String.join (middle.map Cursor.spelling)

private def projectSelection (expected : String × List Power)
    {db : Registry Edition} {key} {s : Selected db key}
    (item : Cursor s) (kind : NKind) : Option Norm := do
  let address ← item.node.row.grammar.address
  let list ← item.parent?
  let power ← (list.powerItem address).toOption
  let actor ← power.subject
  let actual ← selectionForItem power
  let what ← bodyText item
  guard (power.item.id == item.id && power.modality.modality == some kind &&
    what == expected.1 && enumerationAgrees actual expected.2)
  return {kind,who := actor.spelling,what,quote := item.spelling}

private def projectRemoval (expected : String × List Power)
    {db : Registry Edition} {key} {s : Selected db key}
    (item : Cursor s) (kind : NKind) : Option Norm := do
  let actor ← (query s `removals.congress).toOption
  let modality ← (query s `removals.authorityMode).toOption
  let action ← (query s `removals.removeAction).toOption
  let actual ← removalForItem item
  let what ← bodyText item
  guard (modality.cursor.modality == some kind &&
    what == expected.1 && enumerationAgrees actual expected.2)
  return {
    kind := kind
    who := actor.cursor.spelling
    what := action.cursor.spelling ++ what
    quote := item.spelling }

def selectionItem4Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected4)
    (.enumerationAt (.sentence "1" 1 [4])
      (editionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；") .power [])⟩

def selectionItem5Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected5)
    (.enumerationAt (.sentence "1" 1 [5])
      (editionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；") .power [(fun t => t.replace "中华人民共和国主席的提名" "国务院总理的提名")])⟩

def selectionItem6Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected6)
    (.enumerationAt (.sentence "1" 1 [6])
      (editionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；") .power [])⟩

def selectionItem7Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected7)
    (.enumerationAt (.sentence "1" 1 [7])
      (editionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；") .power [])⟩

def selectionItem8Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected8)
    (.enumerationAt (.sentence "1" 1 [8])
      (editionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；") .power [])⟩

def selectionItem9Review : CheckedSentence.Binding Edition :=
  ⟨article62, reviewed2018 inputs article62 `powers [`powers.modality] .power
    (projectSelection selectionExpected9)
    (.enumerationAt (.sentence "1" 1 [9])
      (editionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；") .power [])⟩

def removalItem1Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected1)
    (.enumerationAt (.sentence "1" 1 [1])
      (editionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；") .power [])⟩

def removalItem2Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected2)
    (.enumerationAt (.sentence "1" 1 [2])
      (editionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；") .power [])⟩

def removalItem3Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected3)
    (.enumerationAt (.sentence "1" 1 [3])
      (editionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；") .power [])⟩

def removalItem4Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected4)
    (.enumerationAt (.sentence "1" 1 [4])
      (editionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；") .power [])⟩

def removalItem5Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected5)
    (.enumerationAt (.sentence "1" 1 [5])
      (editionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；") .power [])⟩

def removalItem6Review : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    (projectRemoval removalExpected6)
    (.enumerationAt (.sentence "1" 1 [6])
      (editionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。") .power [])⟩

/-- The independent ordered expected rows are also used by the retained
compatibility proof until the old total office interface is retired. -/
def independentSelectionRows : List (List Power) :=
  [selectionExpected4,selectionExpected5,selectionExpected6,selectionExpected7,
    selectionExpected8,selectionExpected9].map Prod.snd

def independentRemovalEntries : List (String × List Power) :=
  [removalExpected1,removalExpected2,removalExpected3,removalExpected4,
    removalExpected5,removalExpected6]

def selectionReviews : List (CheckedSentence.Binding Edition) :=
  [selectionItem4Review,selectionItem5Review,selectionItem6Review,selectionItem7Review,
    selectionItem8Review,selectionItem9Review]

def removalReviews : List (CheckedSentence.Binding Edition) :=
  [removalItem1Review,removalItem2Review,removalItem3Review,removalItem4Review,
    removalItem5Review,removalItem6Review]

-- Verify the governing introduction from the same selected roster and real
-- source geometry; this is not a seventh personnel item.
private def projectRemovalIntroduction {db : Registry Edition} {key} {s : Selected db key}
    (list : Cursor s) (kind : NKind) : Option Norm := do
  let root ← (query s `removals).toOption
  let actor ← (query s `removals.congress).toOption
  let modality ← (query s `removals.authorityMode).toOption
  let action ← (query s `removals.removeAction).toOption
  let actual ← action.cursor.identity.bind Action.ofObjectId
  let actorId ← actor.cursor.objectId.toOption
  guard (actorId == npcOrgId && modality.cursor.modality == some kind &&
    enumerationAgrees [actual] [.remove])
  let lead ← (enumerationIntroduction root.cursor list).toOption
  let rest ← lead.quotation.dropPrefix? actor.cursor.spelling
  let what ← rest.toString.dropSuffix? "："
  return {
    kind := kind
    who := actor.cursor.spelling
    what := what.toString
    quote := lead.quotation }

def removalIntroductionReview : CheckedSentence.Binding Edition :=
  ⟨article63, reviewed2018 inputs article63 `removals [`removals.authorityMode] .power
    projectRemovalIntroduction
    (.enumerationIntroduction `removals.offices
      (editionFamily.source .amended2018 63 "1" "全国人民代表大会有权罢免下列人员：") .power)⟩

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

/-! Independent extraction decoder. Its inputs are checked against the
native reviewers above, not an extra derived legal model. -/
namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.LegalModel
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

-- Until the retired total lookup is replaced, retain its arbitrary
-- independent-entry theorem. This finite equality uses the already
-- certified literal compatibility rows, not another selected-tree pass.
private theorem selectionItemRowsMatch :
    independentSelectionRows = selectionItemRoutes := by decide +kernel

theorem selectionOfEntry (office : Office) (route : Power)
    (found : independentSelectionRows.flatten.find? (·.office == office) = some route) :
    selectionForOffice office = route := by
  rw [selectionItemRowsMatch, selectionForOffice_find] at found
  exact Option.some.inj found

@[legal_auxiliary "保留独立 Norm 解码所用的原文与职位记录"]
private def selectionEntries : List (String × List Power) :=
  [("中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩]),
      ("国务院总理的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩]),
      ("副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩]),
      ("选举中央军事委员会主席",[⟨npcOrgId,.elect,.militaryChair,none⟩]),
      ("中央军事委员会其他组成人员",[⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩]),
      ("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩]),
      ("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩]),
      ("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])]

-- Exact finite list matching is the previous EnumerationMapping.decode
-- operation; unknown terms still do not guess.
private def decodeEntry (entries : List (String × List Power)) (text : String) : Option (List Power) :=
  (entries.find? (fun e => e.1 == text)).map Prod.snd

private theorem selectionEntriesMatch :
    selectionEntries.flatMap Prod.snd = independentSelectionRows.flatten := by decide

/-- 只识别本条三种明列提名主体；不同提名者形成不同类型值，
未知词项或改写保留待定，不以同机关代替特定职务。 -/
def decodeSelectionNominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

/-- 对实际选择语句拆分动作、提名人和明列职位项。既有术语表仅识别
法定职位；实际语句给出的动作及提名人独立进入对照。 -/
def decodeSelectionClause (text : String) : Option (List Power) := do
  if let some offices := text.dropPrefix? "选举" then
    let powers ← decodeEntry selectionEntries text <|> decodeEntry selectionEntries offices.toString
    return powers.map (fun p => {p with action := .elect,nomination := none})
  let rest ← text.dropPrefix? "根据"
  let [nomination,targets] := rest.toString.splitOn "的提名，决定" | none
  let nominator ← decodeSelectionNominator nomination
  let raw ← targets.dropSuffix? "的人选"
  let raw := raw.toString
  let powers ← decodeEntry selectionEntries targets <|> decodeEntry selectionEntries raw <|> do
    let stripped ← raw.dropPrefix? "国务院"
    decodeEntry selectionEntries stripped.toString
  return powers.map (fun p => {p with action := .decideNominee,nomination := some nominator})

def decodeSelectionRecord (text : String) : Option (List Power) :=
  decodeCoveredClauses "；" decodeSelectionClause text

/-! 罢免术语的解码只处理本条的正式职位记录。 -/

/-- 罢免动作由实际记录提供；候选人名单的提名条件不会迁入罢免。 -/
def decodeRemovalRecord (text : String) : Option (List Power) := do
  let offices ← text.dropPrefix? "罢免"
  decodeEntry independentRemovalEntries offices.toString


end CnLaw.Semantics.Constitution.Personnel
