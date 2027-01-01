-- @audit-support
import CnLaw.Semantics.Constitution.Tests.Adapters.Reviewed
import CnLaw.Kernel.Syntax.Tree.Enumeration
import CnLaw.Semantics.Constitution.«0-Preamble».«013-ConstitutionalStatusAndDuty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«002-PopularSovereignty»
import CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«005-RuleOfLaw»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«057-CongressStatus»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«062-CongressPowers»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«085-StateCouncilIdentity»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«086-StateCouncilOrganization»
import CnLaw.Semantics.Constitution.«3-StateInstitutions».«089-StateCouncilPowers»

/-! Independent expected source exercises for the twelve historically
enumerated Council functions. No second authority or version model. -/
namespace CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCouncilFunctions
open CnLaw CnLaw.Objects CnLaw.Syntax.Static CnLawNormVerify CnLawNormVerify.ArticleAlignment
open CnLaw.Semantics.Constitution StateCouncilPowers

private def inputs : List Author :=
  [Preamble.Paragraph13.preamble,GeneralPrinciple.article2,RuleOfLaw.article5,
    CongressStatus.article57,StateInstitution.article62,
    StateCouncilIdentity.article85,article89,StateCouncilOrganization.article86]

private abbrev ExerciseRow := ObjectId × List String × List String
private abbrev Anchor := Lean.Name × ObjectId

/-- Independently expected action identity, exact bound argument quotation
and lexical qualifier; separate typed source anchors prevent a bare equal
word from replacing an object/reference. -/
private def projectItem (phrase : String) (expected : List ExerciseRow) (anchors : List Anchor)
    {db : Registry Edition} {key : ProvisionId} {s : Selected db key}
    (item : Cursor s) (kind : NKind) : Option Norm := do
  let address ← item.node.row.grammar.address
  let list ← item.parent?
  let power ← (list.powerItem address).toOption
  let actor ← power.subject
  let actorId ← actor.objectId.toOption
  -- Test-side coverage of the declared action vocabulary, not a legal classifier.
  -- Do not filter out unexpected action ids merely because they are absent from expected.
  let exercises ← (power.exercisesMatching (fun id => if id.key.startsWith "cn.action." then some id else none)).toOption
  let rows : List ExerciseRow := exercises.map fun (id,exercise) =>
    (id,exercise.arguments.map Cursor.spelling,exercise.qualifications.map Cursor.spelling)
  guard (power.item.id == item.id && power.modality.modality == some kind &&
    actorId == ⟨"cn-state-council"⟩ && enumerationAgrees rows expected &&
    exercises.all (fun (_,x) => x.conditions.isEmpty && x.prohibitions.isEmpty))
  for (name,identity) in anchors do
    let hit ← (query s name).toOption
    guard (hit.cursor.objectId.toOption == some identity &&
      exercises.any (fun (_,x) => x.arguments.any (fun arg =>
        arg.node.start ≤ hit.id && hit.id ≤ arg.id)))
  let parts ← item.children
  let opening ← parts.head?
  let closing ← parts.getLast?
  let body := String.join (((parts.drop 1).take (parts.length-2)).map Cursor.spelling)
  guard (opening.node.row.grammar.category == .lex .PUNCT &&
    closing.node.row.grammar.category == .lex .PUNCT && body == phrase)
  return {kind,who := actor.spelling,what := body,quote := item.spelling}

private def expected1 : List ExerciseRow := [
  (⟨"cn.action.prescribe"⟩,["根据宪法和法律","行政措施"],[]),
  (⟨"cn.action.enact"⟩,["根据宪法和法律","行政法规"],[]),
  (⟨"cn.action.issue"⟩,["根据宪法和法律","决定和命令"],[])]
private def anchors1 : List Anchor :=
  [(`powers.constitution2,⟨"cn.constitution"⟩),(`powers.statute4,⟨"cn.legal.nationalLaw"⟩),(`powers.administrativeMeasureBinding6,⟨"cn.qualifier.administrativeMeasure"⟩),(`powers.administrativeRegulationBinding8,⟨"cn.qualifier.administrativeRegulation"⟩),(`powers.decisionBinding10,⟨"cn.qualifier.decision"⟩),(`powers.orderBinding12,⟨"cn.qualifier.order"⟩)]
def item1 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令" expected1 anchors1)
    (.enumerationAt (.sentence "1" 1 [1])
      (editionFamily.source .amended2018 89 "1.1" "（一）根据宪法和法律，规定行政措施，制定行政法规，发布决定和命令；") .power
      [(fun s => s.replace "根据宪法和法律，" "")])⟩

private def expected2 : List ExerciseRow := [
  (⟨"cn.action.submit"⟩,["向全国人民代表大会或者全国人民代表大会常务委员会","议案"],[])]
private def anchors2 : List Anchor :=
  [(`powers.npc14,⟨"cn-npc"⟩),(`powers.npcsc16,⟨"cn-npcsc"⟩),(`powers.billBinding18,⟨"cn.qualifier.bill"⟩)]
def item2 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "向全国人民代表大会或者全国人民代表大会常务委员会提出议案" expected2 anchors2)
    (.enumerationAt (.sentence "1" 1 [2])
      (editionFamily.source .amended2018 89 "1.2" "（二）向全国人民代表大会或者全国人民代表大会常务委员会提出议案；") .power
      [(fun s => s.replace "全国人民代表大会常务委员会" "国务院"),(fun _ => "最终制定法律")])⟩

private def expected3 : List ExerciseRow := [
  (⟨"cn.action.prescribe"⟩,["各部和各委员会的任务和职责"],[]),
  (⟨"cn.action.lead"⟩,["各部和各委员会的工作"],["统一"]),
  (⟨"cn.action.lead"⟩,["不属于各部和各委员会的全国性的行政工作"],[])]
private def anchors3 : List Anchor :=
  [(`powers.taskBinding24,⟨"cn.qualifier.task"⟩),(`powers.dutyBinding26,⟨"cn.qualifier.duty"⟩),(`powers.workBinding33,⟨"cn.qualifier.work"⟩),(`powers.notWithinBinding36,⟨"cn.qualifier.notWithin"⟩),(`powers.administrativeWorkBinding43,⟨"cn.qualifier.administrativeWork"⟩)]
def item3 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作" expected3 anchors3)
    (.enumerationAt (.sentence "1" 1 [3])
      (editionFamily.source .amended2018 89 "1.3" "（三）规定各部和各委员会的任务和职责，统一领导各部和各委员会的工作，并且领导不属于各部和各委员会的全国性的行政工作；") .power
      [])⟩

private def expected4 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["全国地方各级国家行政机关的工作"],["统一"]),
  (⟨"cn.action.prescribe"⟩,["中央和省、自治区、直辖市的国家行政机关的职权的具体划分"],[])]
private def anchors4 : List Anchor :=
  [(`powers.allLocalLevelsBinding46,⟨"cn.qualifier.allLocalLevels"⟩),(`powers.localAdministrativeOrganBinding47,⟨"cn.qualifier.localAdministrativeOrgan"⟩),(`powers.centralBinding51,⟨"cn.qualifier.central"⟩),(`powers.provinceBinding53,⟨"cn.qualifier.province"⟩),(`powers.autonomousRegionBinding54,⟨"cn.qualifier.autonomousRegion"⟩),(`powers.municipalityBinding55,⟨"cn.qualifier.municipality"⟩),(`powers.competenceBinding59,⟨"cn.qualifier.competence"⟩),(`powers.allocationBinding62,⟨"cn.qualifier.allocation"⟩)]
def item4 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分" expected4 anchors4)
    (.enumerationAt (.sentence "1" 1 [4])
      (editionFamily.source .amended2018 89 "1.4" "（四）统一领导全国地方各级国家行政机关的工作，规定中央和省、自治区、直辖市的国家行政机关的职权的具体划分；") .power
      [(fun _ => "统一领导全国地方各级国家行政机关的工作")])⟩

private def expected5 : List ExerciseRow := [
  (⟨"cn.action.prepare"⟩,["国民经济和社会发展计划和国家预算"],[]),
  (⟨"cn.action.implement"⟩,["国民经济和社会发展计划和国家预算"],[])]
private def anchors5 : List Anchor :=
  [(`powers.developmentPlanBinding69,⟨"cn.qualifier.developmentPlan"⟩),(`powers.stateBudgetBinding71,⟨"cn.qualifier.stateBudget"⟩)]
def item5 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "编制和执行国民经济和社会发展计划和国家预算" expected5 anchors5)
    (.enumerationAt (.sentence "1" 1 [5])
      (editionFamily.source .amended2018 89 "1.5" "（五）编制和执行国民经济和社会发展计划和国家预算；") .power
      [])⟩

private def expected6 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["经济工作和城乡建设、生态文明建设"],[]),
  (⟨"cn.action.manage"⟩,["经济工作和城乡建设、生态文明建设"],[])]
private def anchors6 : List Anchor :=
  [(`powers.economicWorkBinding75,⟨"cn.qualifier.economicWork"⟩),(`powers.urbanRuralDevelopmentBinding77,⟨"cn.qualifier.urbanRuralDevelopment"⟩),(`powers.ecologicalCivilizationBinding78,⟨"cn.qualifier.ecologicalCivilization"⟩)]
def item6 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "领导和管理经济工作和城乡建设、生态文明建设" expected6 anchors6)
    (.enumerationAt (.sentence "1" 1 [6])
      (editionFamily.source .amended2018 89 "1.6" "（六）领导和管理经济工作和城乡建设、生态文明建设；") .power
      [(fun s => s.replace "、生态文明建设" "")])⟩

private def expected7 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["教育、科学、文化、卫生、体育和计划生育工作"],[]),
  (⟨"cn.action.manage"⟩,["教育、科学、文化、卫生、体育和计划生育工作"],[])]
private def anchors7 : List Anchor :=
  [(`powers.educationBinding82,⟨"cn.qualifier.education"⟩),(`powers.scienceBinding83,⟨"cn.qualifier.science"⟩),(`powers.cultureBinding84,⟨"cn.qualifier.culture"⟩),(`powers.healthBinding85,⟨"cn.qualifier.health"⟩),(`powers.sportsBinding86,⟨"cn.qualifier.sports"⟩),(`powers.familyPlanningBinding88,⟨"cn.qualifier.familyPlanning"⟩)]
def item7 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "领导和管理教育、科学、文化、卫生、体育和计划生育工作" expected7 anchors7)
    (.enumerationAt (.sentence "1" 1 [7])
      (editionFamily.source .amended2018 89 "1.7" "（七）领导和管理教育、科学、文化、卫生、体育和计划生育工作；") .power
      [])⟩

private def expected8 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["民政、公安、司法行政等工作"],[]),
  (⟨"cn.action.manage"⟩,["民政、公安、司法行政等工作"],[])]
private def anchors8 : List Anchor :=
  [(`powers.civilAffairsBinding93,⟨"cn.qualifier.civilAffairs"⟩),(`powers.publicSecurityBinding94,⟨"cn.qualifier.publicSecurity"⟩),(`powers.judicialAdministrationBinding95,⟨"cn.qualifier.judicialAdministration"⟩)]
def item8 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "领导和管理民政、公安、司法行政等工作" expected8 anchors8)
    (.enumerationAt (.sentence "1" 1 [8])
      (editionFamily.source .amended2018 89 "1.8" "（八）领导和管理民政、公安、司法行政等工作；") .power
      [(fun s => s.replace "司法行政等" "司法行政和监察等")])⟩

private def expected9 : List ExerciseRow := [
  (⟨"cn.action.manage"⟩,["对外事务"],[]),
  (⟨"cn.action.conclude"⟩,["同外国","条约和协定"],[])]
private def anchors9 : List Anchor :=
  [(`powers.foreignAffairsBinding101,⟨"cn.qualifier.foreignAffairs"⟩),(`powers.foreignStateBinding103,⟨"cn.qualifier.foreignState"⟩),(`powers.treatyBinding105,⟨"cn.qualifier.treaty"⟩),(`powers.agreementBinding107,⟨"cn.qualifier.agreement"⟩)]
def item9 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "管理对外事务，同外国缔结条约和协定" expected9 anchors9)
    (.enumerationAt (.sentence "1" 1 [9])
      (editionFamily.source .amended2018 89 "1.9" "（九）管理对外事务，同外国缔结条约和协定；") .power
      [(fun _ => "管理对外事务，批准同外国缔结的条约和重要协定")])⟩

private def expected10 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["国防建设事业"],[]),
  (⟨"cn.action.manage"⟩,["国防建设事业"],[])]
private def anchors10 : List Anchor :=
  [(`powers.defenseDevelopmentBinding111,⟨"cn.qualifier.defenseDevelopment"⟩)]
def item10 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "领导和管理国防建设事业" expected10 anchors10)
    (.enumerationAt (.sentence "1" 1 [10])
      (editionFamily.source .amended2018 89 "1.10" "（十）领导和管理国防建设事业；") .power
      [(fun _ => "领导全国武装力量")])⟩

private def expected11 : List ExerciseRow := [
  (⟨"cn.action.lead"⟩,["民族事务"],[]),
  (⟨"cn.action.manage"⟩,["民族事务"],[]),
  (⟨"cn.action.safeguard"⟩,["少数民族的平等权利和民族自治地方的自治权利"],[])]
private def anchors11 : List Anchor :=
  [(`powers.ethnicAffairsBinding115,⟨"cn.qualifier.ethnicAffairs"⟩),(`powers.ethnicMinoritiesBinding117,⟨"cn.qualifier.ethnicMinorities"⟩),(`powers.equalRightsBinding119,⟨"cn.qualifier.equalRights"⟩),(`powers.ethnicAutonomousAreasBinding121,⟨"cn.qualifier.ethnicAutonomousAreas"⟩),(`powers.autonomyRightsBinding123,⟨"cn.qualifier.autonomyRights"⟩)]
def item11 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利" expected11 anchors11)
    (.enumerationAt (.sentence "1" 1 [11])
      (editionFamily.source .amended2018 89 "1.11" "（十一）领导和管理民族事务，保障少数民族的平等权利和民族自治地方的自治权利；") .power
      [])⟩

private def expected12 : List ExerciseRow := [
  (⟨"cn.action.protect"⟩,["华侨的正当的权利和利益"],[]),
  (⟨"cn.action.protect"⟩,["归侨和侨眷的合法的权利和利益"],[])]
private def anchors12 : List Anchor :=
  [(`powers.overseasChineseBinding125,⟨"cn.qualifier.overseasChinese"⟩),(`powers.returnedOverseasChineseBinding133,⟨"cn.qualifier.returnedOverseasChinese"⟩),(`powers.relativesOfOverseasChineseBinding135,⟨"cn.qualifier.relativesOfOverseasChinese"⟩),(`powers.rightBinding129,⟨"cn.qualifier.right"⟩),(`powers.interestBinding131,⟨"cn.qualifier.interest"⟩),(`powers.rightBinding139,⟨"cn.qualifier.right"⟩),(`powers.interestBinding141,⟨"cn.qualifier.interest"⟩)]
def item12 : CheckedSentence.Binding Edition :=
  ⟨article89, reviewed2018 inputs article89 `powers [`powers.modality] .power
    (projectItem "保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益" expected12 anchors12)
    (.enumerationAt (.sentence "1" 1 [12])
      (editionFamily.source .amended2018 89 "1.12" "（十二）保护华侨的正当的权利和利益，保护归侨和侨眷的合法的权利和利益；") .power
      [(fun s => s.replace "归侨和侨眷" "归侨")])⟩

#guard item1.describe.isSome
#guard item2.describe.isSome
#guard item3.describe.isSome
#guard item4.describe.isSome
#guard item5.describe.isSome
#guard item6.describe.isSome
#guard item7.describe.isSome
#guard item8.describe.isSome
#guard item9.describe.isSome
#guard item10.describe.isSome
#guard item11.describe.isSome
#guard item12.describe.isSome

end CnLaw.Semantics.Constitution.Tests.Adapters.ConstitutionCouncilFunctions
