-- @audit-support
import CnLaw.Semantics.Constitution.StateInstitutions.NationalPeopleCongress.ListedPowers
import CnLaw.Kernel.Source.EnumerationProjection
import CnLaw.Semantics.Shared.ActionVocabulary

/-! Independent typed checks for the numbered powers in Article 62.
Each expected route comes from the formal article tree. The decoder reads the
independent Norm fields and is tested separately from the confirmed route. -/

namespace CnLaw.Semantics.Constitution.ListedPowers

open CnLaw.Organization CnLaw.Semantics.OrganizationAuthority

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem10Entries : List (String × List (Action × Subject)) :=
  [("审查和批准国民经济和社会发展计划和计划执行情况的报告",[(.examine,.developmentPlan),(.approve,.developmentPlan),(.examine,.planExecutionReport),(.approve,.planExecutionReport)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem11Entries : List (String × List (Action × Subject)) :=
  [("审查和批准国家的预算和预算执行情况的报告",[(.examine,.stateBudget),(.approve,.stateBudget),(.examine,.budgetExecutionReport),(.approve,.budgetExecutionReport)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem12Entries : List (String × List (Action × Subject)) :=
  [("改变或者撤销全国人民代表大会常务委员会不适当的决定",[(.change,.standingCommitteeDecision),(.revoke,.standingCommitteeDecision)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem13Entries : List (String × List (Action × Subject)) :=
  [("批准省、自治区和直辖市的建置",[(.approve,.provinceEstablishment),(.approve,.autonomousRegionEstablishment),(.approve,.municipalityEstablishment)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem14Entries : List (String × List (Action × Subject)) :=
  [("决定特别行政区的设立及其制度",[(.decide,.sarEstablishment),(.decide,.sarSystem)])]

@[legal_auxiliary "核对既有的逐项短语和法定配对"]
private def listedPairsItem15Entries : List (String × List (Action × Subject)) :=
  [("决定战争和和平的问题",[(.decide,.warAndPeace)])]

@[legal_auxiliary "保留同一印刷项下全部独立的权能记录"]
private def listedPairsItemIndependentRows : List (List (Action × Subject)) :=
  [listedPairsItem10Entries, listedPairsItem11Entries, listedPairsItem12Entries, listedPairsItem13Entries, listedPairsItem14Entries, listedPairsItem15Entries].map (·.flatMap Prod.snd)

/-- The finite compatibility audit reads the original independent expectations,
not the indexed proof/model types of the six review mappings. Those same rows
are independently compared with the native source by listedPairsItemRowsMatch. -/
@[legal_auxiliary "Finite audit input from the independently reviewed source pairs"]
def independentListedPairs : List (Action × Subject) :=
  listedPairsItemIndependentRows.flatten

@[legal_auxiliary "从正式条文树读取按印刷项分组的权能"]
private def listedPairsItemRoutes : List (List (Action × Subject)) :=
  (listedItemRoutesFor .amended2018).getD []

@[legal_auxiliary "Independently checked open-scope basis"]
private def residualIndependentBases : List ResidualPowerBasis := [.highestStatePowerOrganMatter]

@[legal_auxiliary "Project the open basis from the same selected authority"]
private def residualActualBases : List ResidualPowerBasis :=
  ((residualScope .amended2018).map Prod.snd).toList

-- Eliminate the pair while the components are variables. The result
-- contains no projection on a pair of closed archive queries.
private theorem pairComponents {α β : Type} (x x' : α) (y y' : β)
    (same : (x, y) = (x', y')) : x = x' ∧ y = y' :=
  ⟨congrArg Prod.fst same, congrArg Prod.snd same⟩

-- Both projections reduce the same selected item source in a single
-- kernel check, while either lookup can still fail independently.
private theorem numberedAndOpen :
    (listedPairsItemIndependentRows, residualIndependentBases) =
      (listedPairsItemRoutes, residualActualBases) := by
  decide +kernel

private theorem checkedComponents :
    listedPairsItemIndependentRows = listedPairsItemRoutes ∧
    residualIndependentBases = residualActualBases :=
  pairComponents listedPairsItemIndependentRows listedPairsItemRoutes
    residualIndependentBases residualActualBases numberedAndOpen

@[legal_auxiliary "一次核对所有编号项的短语配对与正式句树"]
private theorem listedPairsItemRowsMatch : listedPairsItemIndependentRows = listedPairsItemRoutes :=
  checkedComponents.1

@[legal_auxiliary "Verify the open scope independently of the closed enumeration"]
private theorem residualBasesMatch : residualIndependentBases = residualActualBases :=
  checkedComponents.2

private def listedPairsItem10Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := listedFunctionsModelBinding.reading.source
  methods := [.literal]
  conclusion := "第10项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem10 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem10Reading (listedPairsItemRoutes[0]?.getD [])

private def listedPairsItem11Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (editionFamily.source .amended2018 62 "1.11" "（十一）审查和批准国家的预算和预算执行情况的报告；")
  methods := [.literal]
  conclusion := "第11项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem11 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem11Reading (listedPairsItemRoutes[1]?.getD [])

private def listedPairsItem12Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (editionFamily.source .amended2018 62 "1.12" "（十二）改变或者撤销全国人民代表大会常务委员会不适当的决定；")
  methods := [.literal]
  conclusion := "第12项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem12 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem12Reading (listedPairsItemRoutes[2]?.getD [])

private def listedPairsItem13Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (editionFamily.source .amended2018 62 "1.13" "（十三）批准省、自治区和直辖市的建置；")
  methods := [.literal]
  conclusion := "第13项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem13 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem13Reading (listedPairsItemRoutes[3]?.getD [])

private def listedPairsItem14Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (editionFamily.source .amended2018 62 "1.14" "（十四）决定特别行政区的设立及其制度；")
  methods := [.literal]
  conclusion := "第14项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem14 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem14Reading (listedPairsItemRoutes[4]?.getD [])

private def listedPairsItem15Reading : CnLaw.Interpretation.Reading CnLaw.LawSource.SourceText where
  source := (editionFamily.source .amended2018 62 "1.15" "（十五）决定战争和和平的问题；")
  methods := [.literal]
  conclusion := "第15项行为和对象的法定配对。"
  scopeNote := "仅明列范围；本项外部事实仍应单独核验。"

@[legal_model] def listedPairsItem15 : CnLaw.LegalModel (List (Action × Subject)) :=
  CnLaw.LegalModel.mk listedPairsItem15Reading (listedPairsItemRoutes[5]?.getD [])

@[legal_model] def listedSubjectTerms : CnLaw.LegalModel (List Subject) :=
  CnLaw.LegalModel.mk listedFunctionsModelBinding.reading
    [.developmentPlan,.planExecutionReport,.stateBudget,.budgetExecutionReport,.standingCommitteeDecision,
     .provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment,.sarEstablishment,.sarSystem,.warAndPeace]

@[legal_model] def listedSubjectMapping : CnLaw.LegalModel.EnumerationMapping listedSubjectTerms :=
  { entries := [("国民经济和社会发展计划和计划执行情况的报告",[.developmentPlan,.planExecutionReport]),
      ("国家的预算和预算执行情况的报告",[.stateBudget,.budgetExecutionReport]),
      ("全国人民代表大会常务委员会不适当的决定",[.standingCommitteeDecision]),
      ("省、自治区和直辖市的建置",[.provinceEstablishment,.autonomousRegionEstablishment,.municipalityEstablishment]),
      ("特别行政区的设立及其制度",[.sarEstablishment,.sarSystem]), ("战争和和平的问题",[.warAndPeace])] }

/-- 本条明确核对的动作组合。分词通用，许可范围仍由 listed 决定。 -/
@[legal_model] def listedSentencePairs (text : String) : Option (List (Action × Subject)) := do
  let (words, rest) ← CnLaw.Semantics.Shared.ActionVocabulary.leadingWords
    [("审查和批准",["审查","批准"]), ("改变或者撤销",["改变","撤销"]),
     ("审查",["审查"]), ("批准",["批准"]), ("改变",["改变"]), ("撤销",["撤销"]), ("决定",["决定"])] text
  let actions ← words.mapM fun
    | "审查" => some Action.examine
    | "批准" => some .approve
    | "改变" => some .change
    | "撤销" => some .revoke
    | "决定" => some .decide
    | _ => none
  let subjects ← listedSubjectMapping.decode rest
  return subjects.flatMap (fun subject => actions.map (fun action => (action,subject)))

@[norm_projection] def listedItem10Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem10 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "国民经济和社会发展计划和计划执行情况的报告" "国家的预算和预算执行情况的报告", some false)] }

@[norm_projection] def listedItem11Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem11 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem12Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem12 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem13Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem13 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

@[norm_projection] def listedItem14Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem14 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs
    variants := [(fun s => s.replace "决定" "批准", some false)] }

@[norm_projection] def listedItem15Projection : CnLaw.LegalModel.EnumerationProjection listedPairsItem15 :=
  { relation := .authority, actor := "全国人民代表大会"
    prerequisites := [], decode := listedSentencePairs }

/-- This test-only independent reference is checked against the native open
scope by residualBasesMatch. Its text decoder must not re-evaluate the entire
article to prove the same equality a second time. -/
@[legal_model] def residualPowerScope : CnLaw.LegalModel (List ResidualPowerBasis) :=
  ⟨residualPowerModelBinding.reading,residualIndependentBases⟩

@[legal_model] def residualPowerScopeMapping : CnLaw.LegalModel.EnumerationMapping residualPowerScope :=
  { entries := [("应当由最高国家权力机关行使的其他职权",[.highestStatePowerOrganMatter])] }

@[norm_projection] def residualPowerScopeProjection : CnLaw.LegalModel.EnumerationProjection residualPowerScope :=
  { relation := .authority,actor := "全国人民代表大会",prerequisites := []
    decode := residualPowerScopeMapping.decode }

@[legal_model] def listedPairsItem10Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem10 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem10Reading listedPairsItemRoutes (fun rows => rows[0]?.getD [])
    listedPairsItem10Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem10Entries])

@[legal_model] def listedPairsItem11Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem11 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem11Reading listedPairsItemRoutes (fun rows => rows[1]?.getD [])
    listedPairsItem11Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem11Entries])

@[legal_model] def listedPairsItem12Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem12 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem12Reading listedPairsItemRoutes (fun rows => rows[2]?.getD [])
    listedPairsItem12Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem12Entries])

@[legal_model] def listedPairsItem13Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem13 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem13Reading listedPairsItemRoutes (fun rows => rows[3]?.getD [])
    listedPairsItem13Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem13Entries])

@[legal_model] def listedPairsItem14Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem14 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem14Reading listedPairsItemRoutes (fun rows => rows[4]?.getD [])
    listedPairsItem14Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem14Entries])

@[legal_model] def listedPairsItem15Mapping : CnLaw.LegalModel.EnumerationMapping listedPairsItem15 :=
  CnLaw.LegalModel.EnumerationMapping.ofProjectedEquality listedPairsItem15Reading listedPairsItemRoutes (fun rows => rows[5]?.getD [])
    listedPairsItem15Entries listedPairsItemRowsMatch (by decide)
    (present := by simp [listedPairsItem15Entries])

-- The dependent mappings remain genuine, checked projections. Keep their
-- finite entry roster equal to the independent input without transporting
-- their large dependent model types into every downstream finite audit.
#guard ([listedPairsItem10Mapping.entries, listedPairsItem11Mapping.entries,
   listedPairsItem12Mapping.entries, listedPairsItem13Mapping.entries,
   listedPairsItem14Mapping.entries, listedPairsItem15Mapping.entries]
    |>.flatten |>.flatMap Prod.snd) == independentListedPairs

/-! ## 既有解码查询入口 -/

end CnLaw.Semantics.Constitution.ListedPowers
