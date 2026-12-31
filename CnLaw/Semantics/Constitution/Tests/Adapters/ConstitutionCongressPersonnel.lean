-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.Personnel
import CnLaw.Kernel.Source.EnumerationProjection

/-! Independent decoding of the personnel routes in Article 62.
The model and scope checks read the formal tree, with separate Norm inputs. -/

namespace CnLaw.Semantics.Constitution.Personnel
open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority CnLaw.LegalModel

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem4Entries : List (String × List Power) :=
  [("选举中华人民共和国主席、副主席",[⟨npcOrgId,.elect,.president,none⟩,⟨npcOrgId,.elect,.vicePresident,none⟩])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem5Entries : List (String × List Power) :=
  [("根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选",[⟨npcOrgId,.decideNominee,.premier,some .president⟩,⟨npcOrgId,.decideNominee,.vicePremier,some .premier⟩,⟨npcOrgId,.decideNominee,.stateCouncillor,some .premier⟩,⟨npcOrgId,.decideNominee,.minister,some .premier⟩,⟨npcOrgId,.decideNominee,.commissionDirector,some .premier⟩,⟨npcOrgId,.decideNominee,.auditorGeneral,some .premier⟩,⟨npcOrgId,.decideNominee,.secretaryGeneral,some .premier⟩])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem6Entries : List (String × List Power) :=
  [("选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选",[⟨npcOrgId,.elect,.militaryChair,none⟩,⟨npcOrgId,.decideNominee,.militaryMember,some .militaryChair⟩])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem7Entries : List (String × List Power) :=
  [("选举国家监察委员会主任",[⟨npcOrgId,.elect,.supervisionDirector,none⟩])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem8Entries : List (String × List Power) :=
  [("选举最高人民法院院长",[⟨npcOrgId,.elect,.courtPresident,none⟩])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def selectionItem9Entries : List (String × List Power) :=
  [("选举最高人民检察院检察长",[⟨npcOrgId,.elect,.procuratorGeneral,none⟩])]

@[legal_auxiliary "保留同一印刷项下全部独立的权能记录"]
def selectionItemIndependentRows : List (List Power) :=
  [selectionItem4Entries, selectionItem5Entries, selectionItem6Entries, selectionItem7Entries, selectionItem8Entries, selectionItem9Entries].map (·.flatMap Prod.snd)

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

private def selectionItem4Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.4" "（四）选举中华人民共和国主席、副主席；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem4 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem4Reading (selectionItemRoutes[0]?.getD [])

@[norm_projection] def selectionItem4Projection : EnumerationProjection selectionItem4 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

private def selectionItem5Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.5" "（五）根据中华人民共和国主席的提名，决定国务院总理的人选；根据国务院总理的提名，决定国务院副总理、国务委员、各部部长、各委员会主任、审计长、秘书长的人选；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem5 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem5Reading (selectionItemRoutes[1]?.getD [])

@[norm_projection] def selectionItem5Projection : EnumerationProjection selectionItem5 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord
    variants := [(fun t => t.replace "中华人民共和国主席的提名" "国务院总理的提名",some false)] }

private def selectionItem6Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.6" "（六）选举中央军事委员会主席；根据中央军事委员会主席的提名，决定中央军事委员会其他组成人员的人选；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem6 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem6Reading (selectionItemRoutes[2]?.getD [])

@[norm_projection] def selectionItem6Projection : EnumerationProjection selectionItem6 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

private def selectionItem7Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.7" "（七）选举国家监察委员会主任；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem7 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem7Reading (selectionItemRoutes[3]?.getD [])

@[norm_projection] def selectionItem7Projection : EnumerationProjection selectionItem7 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

private def selectionItem8Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.8" "（八）选举最高人民法院院长；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem8 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem8Reading (selectionItemRoutes[4]?.getD [])

@[norm_projection] def selectionItem8Projection : EnumerationProjection selectionItem8 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }

private def selectionItem9Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 62 "1.9" "（九）选举最高人民检察院检察长；"
  methods := [.literal]
  conclusion := "本项列明具体选择行为、职位及明文提名路线。"
  scopeNote := "实际任职资格、提名事实与有效性另查。"

@[legal_model] def selectionItem9 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk selectionItem9Reading (selectionItemRoutes[5]?.getD [])

@[norm_projection] def selectionItem9Projection : EnumerationProjection selectionItem9 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeSelectionRecord }


@[legal_model] def selectionItem4Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem4 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem4Reading selectionItemRoutes (fun rows => rows[0]?.getD [])
    selectionItem4Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem4Entries])

@[legal_model] def selectionItem5Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem5 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem5Reading selectionItemRoutes (fun rows => rows[1]?.getD [])
    selectionItem5Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem5Entries])

@[legal_model] def selectionItem6Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem6 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem6Reading selectionItemRoutes (fun rows => rows[2]?.getD [])
    selectionItem6Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem6Entries])

@[legal_model] def selectionItem7Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem7 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem7Reading selectionItemRoutes (fun rows => rows[3]?.getD [])
    selectionItem7Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem7Entries])

@[legal_model] def selectionItem8Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem8 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem8Reading selectionItemRoutes (fun rows => rows[4]?.getD [])
    selectionItem8Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem8Entries])

@[legal_model] def selectionItem9Mapping : CnLaw.LegalModel.EnumerationMapping selectionItem9 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality selectionItem9Reading selectionItemRoutes (fun rows => rows[5]?.getD [])
    selectionItem9Entries selectionItemRowsMatch (by decide)
    (present := by simp [selectionItem9Entries])

/-! ## 独立核验第六十三条的罢免 -/

private def removalEntries1 : List (String × List Power) :=
  [("中华人民共和国主席、副主席",[⟨npcOrgId,.remove,.president,none⟩,⟨npcOrgId,.remove,.vicePresident,none⟩])]

private def removalEntries2 : List (String × List Power) :=
  [("国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长",[⟨npcOrgId,.remove,.premier,none⟩,⟨npcOrgId,.remove,.vicePremier,none⟩,⟨npcOrgId,.remove,.stateCouncillor,none⟩,⟨npcOrgId,.remove,.minister,none⟩,⟨npcOrgId,.remove,.commissionDirector,none⟩,⟨npcOrgId,.remove,.auditorGeneral,none⟩,⟨npcOrgId,.remove,.secretaryGeneral,none⟩])]

private def removalEntries3 : List (String × List Power) :=
  [("中央军事委员会主席和中央军事委员会其他组成人员",[⟨npcOrgId,.remove,.militaryChair,none⟩,⟨npcOrgId,.remove,.militaryMember,none⟩])]

private def removalEntries4 : List (String × List Power) :=
  [("国家监察委员会主任",[⟨npcOrgId,.remove,.supervisionDirector,none⟩])]

private def removalEntries5 : List (String × List Power) :=
  [("最高人民法院院长",[⟨npcOrgId,.remove,.courtPresident,none⟩])]

private def removalEntries6 : List (String × List Power) :=
  [("最高人民检察院检察长",[⟨npcOrgId,.remove,.procuratorGeneral,none⟩])]

private def removalEntryGroups : List (List (String × List Power)) :=
  [removalEntries1, removalEntries2, removalEntries3, removalEntries4, removalEntries5, removalEntries6]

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


private def removalReading1 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.1" "（一）中华人民共和国主席、副主席；"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem1 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading1 (removalItemRoutes[0]?.getD [])

@[legal_model] def removalItem1Mapping : EnumerationMapping removalItem1 :=
  EnumerationMapping.ofProjectedEquality removalReading1 removalItemRoutes (fun rows => rows[0]?.getD [])
    removalEntries1 removalRowsMatch (by decide) (present := by simp [removalEntries1])

@[norm_projection] def removalItem1Projection : EnumerationProjection removalItem1 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


private def removalReading2 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.2" "（二）国务院总理、副总理、国务委员、各部部长、各委员会主任、审计长、秘书长；"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem2 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading2 (removalItemRoutes[1]?.getD [])

@[legal_model] def removalItem2Mapping : EnumerationMapping removalItem2 :=
  EnumerationMapping.ofProjectedEquality removalReading2 removalItemRoutes (fun rows => rows[1]?.getD [])
    removalEntries2 removalRowsMatch (by decide) (present := by simp [removalEntries2])

@[norm_projection] def removalItem2Projection : EnumerationProjection removalItem2 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


private def removalReading3 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.3" "（三）中央军事委员会主席和中央军事委员会其他组成人员；"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem3 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading3 (removalItemRoutes[2]?.getD [])

@[legal_model] def removalItem3Mapping : EnumerationMapping removalItem3 :=
  EnumerationMapping.ofProjectedEquality removalReading3 removalItemRoutes (fun rows => rows[2]?.getD [])
    removalEntries3 removalRowsMatch (by decide) (present := by simp [removalEntries3])

@[norm_projection] def removalItem3Projection : EnumerationProjection removalItem3 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


private def removalReading4 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.4" "（四）国家监察委员会主任；"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem4 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading4 (removalItemRoutes[3]?.getD [])

@[legal_model] def removalItem4Mapping : EnumerationMapping removalItem4 :=
  EnumerationMapping.ofProjectedEquality removalReading4 removalItemRoutes (fun rows => rows[3]?.getD [])
    removalEntries4 removalRowsMatch (by decide) (present := by simp [removalEntries4])

@[norm_projection] def removalItem4Projection : EnumerationProjection removalItem4 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


private def removalReading5 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.5" "（五）最高人民法院院长；"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem5 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading5 (removalItemRoutes[4]?.getD [])

@[legal_model] def removalItem5Mapping : EnumerationMapping removalItem5 :=
  EnumerationMapping.ofProjectedEquality removalReading5 removalItemRoutes (fun rows => rows[4]?.getD [])
    removalEntries5 removalRowsMatch (by decide) (present := by simp [removalEntries5])

@[norm_projection] def removalItem5Projection : EnumerationProjection removalItem5 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


private def removalReading6 : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := editionFamily.source .amended2018 63 "1.6" "（六）最高人民检察院检察长。"
  methods := [.literal]
  conclusion := "本项明列全国人大有权罢免的职务。"
  scopeNote := "本条未规定提名条件；个案程序另依法核验。"
  supporting := [⟨removalPowers.reading.source,.relatedProvision,"本条统领句明确罢免主体及动作。"⟩]

@[legal_model] def removalItem6 : CnLaw.LegalModel (List Power) :=
  CnLaw.LegalModel.mk removalReading6 (removalItemRoutes[5]?.getD [])

@[legal_model] def removalItem6Mapping : EnumerationMapping removalItem6 :=
  EnumerationMapping.ofProjectedEquality removalReading6 removalItemRoutes (fun rows => rows[5]?.getD [])
    removalEntries6 removalRowsMatch (by decide) (present := by simp [removalEntries6])

@[norm_projection] def removalItem6Projection : EnumerationProjection removalItem6 :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := [],auditModelOmissions := true
    decode := decodeRemovalRecord }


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
