-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Kernel.Source.EnumerationProjection
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Compiler.StaticRoster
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

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

/-! Retained compatibility comparison helpers. The twelve item reviewers
above use the actual selected tree, not these total tables. The remaining
intro and legacy proof are retained until their actual callers migrate. -/
namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.LegalModel
open CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCongressPersonnel

@[legal_auxiliary "保留同一印刷项下全部独立的权能记录"]
def selectionItemIndependentRows : List (List Power) :=
  independentSelectionRows

@[legal_auxiliary "一次核对所有编号项的短语配对与正式句树"]
private theorem selectionItemRowsMatch : selectionItemIndependentRows = selectionItemRoutes := by
  decide +kernel

/-- 对任何职务，独立短语表中的命中都可直接用于正式查询的证明。 -/
theorem selectionOfEntry (office : Office) (route : Power)
    (found : selectionItemIndependentRows.flatten.find? (·.office == office) = some route) :
    selectionForOffice office = route := by
  rw [selectionItemRowsMatch, selectionForOffice_find] at found
  exact Option.some.inj found

@[legal_auxiliary "查询第六十二条 2018 年版的选择路线"]
private def projectedSelectionRoutes : List Power := selectionItemRoutes.flatten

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

@[legal_auxiliary "以一次内核核验确认独立选举与提名记录完整等于条文树"]
private theorem selectionEntriesMatch :
    selectionEntries.flatMap Prod.snd = selectionItemIndependentRows.flatten := by decide

/-- 保留完整职务、动作与提名人的逐项记录。 -/
@[legal_model] def selectionPowers : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk
    { selectionRouteModelBinding.reading with
      source := editionFamily.source .amended2018 62 "1" "全国人民代表大会行使下列职权："
      supporting := ⟨selectionRouteModelBinding.reading.source,.relatedProvision,"首项选举职务。"⟩ :: selectionRouteModelBinding.reading.supporting }
    projectedSelectionRoutes

@[legal_model] def selectionPowerMapping : CnLaw.LegalModel.EnumerationMapping selectionPowers :=
  EnumerationMapping.ofProjectedEquality selectionPowers.reading selectionItemRoutes List.flatten
    selectionEntries selectionItemRowsMatch selectionEntriesMatch

/-- 只识别本条三种明列提名主体；不同提名者形成不同类型值，
未知词项或改写保留待定，不以同机关代替特定职务。 -/
@[legal_model] def decodeSelectionNominator : String → Option Nominator
  | "中华人民共和国主席" => some .president
  | "国务院总理" => some .premier
  | "中央军事委员会主席" => some .militaryChair
  | _ => none

/-- 对实际选择语句拆分动作、提名人和明列职位项。既有术语表仅识别
法定职位；实际语句给出的动作及提名人独立进入对照。 -/
@[legal_model] def decodeSelectionClause (text : String) : Option (List Power) := do
  if let some offices := text.dropPrefix? "选举" then
    let powers ← selectionPowerMapping.decode text <|> selectionPowerMapping.decode offices.toString
    return powers.map (fun p => {p with action := .elect,nomination := none})
  let rest ← text.dropPrefix? "根据"
  let [nomination,targets] := rest.toString.splitOn "的提名，决定" | none
  let nominator ← decodeSelectionNominator nomination
  let raw ← targets.dropSuffix? "的人选"
  let raw := raw.toString
  let powers ← selectionPowerMapping.decode targets <|> selectionPowerMapping.decode raw <|> do
    let stripped ← raw.dropPrefix? "国务院"
    selectionPowerMapping.decode stripped.toString
  return powers.map (fun p => {p with action := .decideNominee,nomination := some nominator})

@[legal_model] def decodeSelectionRecord (text : String) : Option (List Power) :=
  decodeCoveredClauses "；" decodeSelectionClause text

private def removalEntryGroups : List (List (String × List Power)) :=
  independentRemovalEntries.map (fun row => [row])

private def independentlyReviewedRemovals : List (List Power) :=
  removalEntryGroups.map (·.flatMap Prod.snd)

private theorem removalRowsMatch : independentlyReviewedRemovals = removalItemRoutes := by
  decide +kernel

/-- 第63条总句的罢免行为与各项对象共同作为解释依据，不把提名路线移入罢免。 -/
@[legal_model] def removalPowers : CnLaw.LegalModel (List Power) :=
  ⟨{ removalRouteModelBinding.reading with
      source := (editionFamily.source .amended2018 63 "1" "全国人民代表大会有权罢免下列人员：")
      supporting := ⟨removalRouteModelBinding.reading.source,.relatedProvision,"首项明列职务。"⟩ :: removalRouteModelBinding.reading.supporting },
   removalItemRoutes.flatten⟩

@[legal_model] def removalPowerMapping : CnLaw.LegalModel.EnumerationMapping removalPowers :=
  EnumerationMapping.ofProjectedEquality removalPowers.reading removalItemRoutes List.flatten
    removalEntryGroups.flatten removalRowsMatch (by decide)

/-! 罢免术语的解码只处理本条的正式职位记录。 -/

/-- 罢免动作由实际记录提供；候选人名单的提名条件不会迁入罢免。 -/
@[legal_model] def decodeRemovalRecord (text : String) : Option (List Power) := do
  let offices ← text.dropPrefix? "罢免"
  removalPowerMapping.decode offices.toString


/-- 第63条统领句只确认共同的罢免机关及行为，子项对象各自核验。 -/
@[legal_model] def removalIntroduction : CnLaw.LegalModel (List Action) :=
  ⟨removalPowers.reading,[CongressRemoval.current.expected.2.2.1]⟩

private theorem removalActionMatch :
    Action.remove = CongressRemoval.current.expected.2.2.1 :=
  CongressRemoval.currentAction

@[legal_model] def removalIntroductionMapping : EnumerationMapping removalIntroduction :=
  EnumerationMapping.ofProjectedEquality removalIntroduction.reading
    CongressRemoval.current.expected.2.2.1 (fun action => [action])
    [("全国人民代表大会有权罢免下列人员", [.remove])]
    removalActionMatch (by rfl)

@[norm_projection] def removalIntroductionProjection : EnumerationProjection removalIntroduction :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],
    decode := fun text => removalIntroductionMapping.decode ("全国人民代表大会" ++ text) }

/-! ## 既有解码查询入口 -/

@[legal_model] def removalDecoderBinding :=
  CnLaw.LegalModel.mk removalRouteModelBinding.reading decodeRemovalRecord

end CnLaw.Semantics.Constitution.Personnel
