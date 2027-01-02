import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.GovernmentAccountability
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousRepresentation
import CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousLegislation
import CnLaw.Kernel.LegalModel.Builders
import CnLaw.Semantics.Procedural.StatutoryPeriods.Institutions

/-!
# 《中华人民共和国民族区域自治法》自治地方的设立、人员与条例
2001-02-28 修正施行。https://xzfy.moj.gov.cn/c/2021-01-06/487588.shtml

第14至19条选段。按同一地方、同一事项、同一核验时点取证。
三值表示所问条件已证实、已否定或未定。矛盾证据先归为未定。
第20条收报后的时限和授权见 StatutoryPeriods.Autonomy。
-/

namespace CnLaw.Semantics.EthnicRegionalAutonomy.Organs

open CnLaw CnLaw.Organization CnLaw.Semantics.OrganizationAuthority
open CnLaw.Semantics.Constitution.LocalOrgans
open AutonomousRepresentation AutonomousLegislation

/-! ## 第14条　初次拟定与既定界线的变动 -/

/-- 初次方案的事项类别。 -/
@[legal_model, legal_non_action] inductive Subject where
  | establishment | boundary | name
  deriving DecidableEq, Repr

@[legal_model] def subjects : LegalModel (List Subject) :=
  ⟨{ source := .inEdition ⟨"cn_02_009", "2001-02-28"⟩ 14 "1"
       "民族自治地方的建立、区域界线的划分、名称的组成"
     methods := [.literal]
     conclusion := "三类事项适用同一拟定程序。"
     scopeNote := "界线确定后的变动另查第二款。" },
   [.establishment, .boundary, .name]⟩

@[legal_model] def subjectTerms : LegalModel.EnumerationMapping subjects :=
  { entries := [("民族自治地方的建立", [.establishment]), ("区域界线的划分", [.boundary]),
                ("名称的组成", [.name])] }

/-- 末项按事项核实依法报请批准，顺序另核，均不表示已经获准。 -/
@[legal_model] def initial :
    LegalModel (Subject → FactStatus → FactStatus → FactStatus → (Subject → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 14 "1"
       "民族自治地方的建立、区域界线的划分、名称的组成，由上级国家机关会同有关地方的国家机关，和有关民族的代表充分协商拟定，按照法律规定的程序报请批准。"
     methods := [.literal]
     conclusion := "会同有关地方国家机关，和有关民族代表充分协商拟定在先，依法报请批准在后。"
     scopeNote := "只核本款所列步骤，不认定审批结果。"
     externalFacts := ["上级国家机关会同情况、与代表充分协商拟定、先后顺序、各事项依法报请。"] },
   fun matter joint consultation ordered submitted =>
     if subjects.expected.contains matter then
       (joint.and consultation).and (ordered.and (submitted matter))
     else .undetermined⟩

/-- 建立、划界和命名均须会同、充分协商、遵循顺序并就该事项报批。 -/
theorem initial_status (m : Subject) (joint consulted ordered : FactStatus) (filed : Subject → FactStatus) :
    initial.expected m joint consulted ordered filed =
      .all [joint, consulted, ordered, filed m] := by
  have assoc (a b c : FactStatus) : (a.and b).and c = a.and (b.and c) := by
    cases a <;> cases b <;> cases c <;> decide
  cases m <;> simp [initial, subjects, FactStatus.all, FactStatus.and_established, assoc]

theorem initial_steps (s : Subject) (j c o : FactStatus) (r : Subject → FactStatus) :
    initial.expected s j c o r = .established ↔
      (j = .established ∧ c = .established) ∧ (o = .established ∧ r s = .established) := by
  have h : subjects.expected.contains s = true := by cases s <;> decide
  simp only [initial, h, ↓reduceIte]
  cases j <;> cases c <;> cases o <;> cases r s <;> decide

/-- 对拟变动的界线，分别问禁止是否触发、确需变动时的拟报步骤是否齐备。 -/
@[legal_model] def boundaryChange :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 14 "2"
       "民族自治地方的区域界线一经确定，未经法定程序，不得变动；确实需要撤销、合并或者变动的，由上级国家机关的有关部门和民族自治地方的自治机关充分协商拟定，按照法定程序报请批准。"
     methods := [.literal]
     conclusion := "既定界线未经法定程序不得变动。确有需要也须双方充分协商拟定后依法报请。"
     scopeNote := "只查界线变动。程序全貌与本款列明的拟报步骤分开，步骤齐备不推出已获批准。程序已履行与必要步骤欠缺相矛盾时，禁止判断未定。"
     externalFacts := ["界线已定、法定程序已履行、确需变动、两方充分协商拟定、随后依法报请。"] },
   fun fixed procedure need agreed thenReported =>
     if fixed == .established then
       let steps := if need == .established then agreed.and thenReported else .undetermined
       let barred := if procedure == .established && steps == .negated then
                       FactStatus.undetermined else procedure.not
       (barred, steps)
     else (.undetermined, .undetermined)⟩

/-- 界线确定后分别核程序禁止和确需变动时的协商报批，程序记录矛盾时禁止结论待核。 -/
theorem boundary_change_status (fixed procedure need agreed reported : FactStatus) :
    boundaryChange.expected fixed procedure need agreed reported =
      let steps := if fixed = .established ∧ need = .established then agreed.and reported
        else .undetermined
      (if fixed ≠ .established then .undetermined
       else if procedure = .negated then .established
       else if procedure = .established ∧ steps ≠ .negated then .negated else .undetermined,
       steps) := by
  cases fixed <;> cases procedure <;> simp [boundaryChange, FactStatus.not] <;> grind

theorem need_no_waiver (c r : FactStatus) :
    boundaryChange.expected .established .negated .established c r =
      (.established, c.and r) := by rfl

theorem consultation_missing (p r : FactStatus) :
    (boundaryChange.expected .established p .established .negated r).2 = .negated := by rfl

theorem inconsistent_procedure (r : FactStatus) :
    boundaryChange.expected .established .established .established .negated r =
      (.undetermined, .negated) := by rfl

example : boundaryChange.expected .established .established .established .established .established =
    (.negated, .established) := by decide

/-! ## 第15条　政府负责并报告工作的对象 -/

open GovernmentAccountability (Recipient)

@[legal_model] def regularRecipients : LegalModel (List Recipient) :=
  ⟨{ source := subjects.reading.source.atPosition 15 "2" "本级人民代表大会和上一级国家行政机关"
     methods := [.literal]
     conclusion := "本级人大和上一级行政机关是两项并列的责任对象。"
     scopeNote := "上一级按行政关系核实，不预设某一具名机关。" },
   [.sameLevelCongress, .upperAdministration]⟩

@[legal_model] def regularTerms : LegalModel.EnumerationMapping regularRecipients :=
  { entries := [("本级人民代表大会", [.sameLevelCongress]), ("上一级国家行政机关", [.upperAdministration])] }

@[legal_model, legal_organization_use] def regularRefs :
    OrganizationReferences regularTerms :=
  ⟨fun | .sameLevelCongress => some (.organizationType localCongressType)
       | _ => none⟩

example : regularRefs.referent .sameLevelCongress = some (.organizationType localCongressType) := by decide

/-- 每一对象的输入合指已对其负责并报告工作。闭会期间另查常委会。 -/
@[legal_model] def accountability :
    LegalModel (FactStatus → (Recipient → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 15 "2"
       "民族自治地方的人民政府对本级人民代表大会和上一级国家行政机关负责并报告工作，在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作。"
     methods := [.literal]
     conclusion := "一般责任对象并列，闭会期间增加本级人大常委会。"
     scopeNote := "限已核明的自治地方政府在所查期间的责任关系，不要求同日作三份报告。"
     externalFacts := ["是否闭会及对本级人大、上一级国家行政机关、本级人大常委会履责情况。"] },
   fun recess duties =>
     let regular := regularRecipients.expected.foldr (fun target acc => (duties target).and acc) .established
     regular.and (recess.not.or (duties .sameLevelStandingCommittee))⟩

/-- 本级人大和上一级行政机关的两项责任始终保留，闭会期间另核本级常委会。 -/
theorem accountability_status (recess : FactStatus) (d : Recipient → FactStatus) :
    accountability.expected recess d =
      ((d .sameLevelCongress).and (d .upperAdministration)).and
        (recess.not.or (d .sameLevelStandingCommittee)) := by
  simp [accountability, regularRecipients, FactStatus.and_established]

theorem recess_requirements (d : Recipient → FactStatus) :
    accountability.expected .established d = .established ↔
      (d .sameLevelCongress = .established ∧ d .upperAdministration = .established) ∧
        d .sameLevelStandingCommittee = .established := by
  simp only [accountability, regularRecipients, List.foldr]
  cases d .sameLevelCongress <;> cases d .upperAdministration <;>
    cases d .sameLevelStandingCommittee <;> decide

theorem recess_matters (d : Recipient → FactStatus)
    (a : d .sameLevelCongress = .established) (b : d .upperAdministration = .established)
    (c : d .sameLevelStandingCommittee = .negated) :
    accountability.expected .negated d = .established ∧
    accountability.expected .undetermined d = .undetermined := by
  simp only [accountability, regularRecipients, List.foldr, a, b, c]
  decide

/-! ## 第16、17条　常委会的择一要求与行政首长本人的资格 -/

@[legal_model] def offices : LegalModel (List StandingOffice) :=
  ⟨{ source := subjects.reading.source.atPosition 16 "3" "主任或者副主任"
     methods := [.literal]
     conclusion := "两类职务均计入核验范围。"
     scopeNote := "只查本级人大常委会。" },
   [.director, .deputyDirector]⟩

@[legal_model] def officeTerms : LegalModel.EnumerationMapping offices :=
  { entries := [("主任", [.director]), ("副主任", [.deputyDirector])] }

/-- 各类职务是否至少有一名实行区域自治的民族的公民。名册不全且尚无肯定证据时未定。 -/
@[legal_model] def standing :
    LegalModel (Constitution.LocalOrgans.Unit → (StandingOffice → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 16 "3"
       "民族自治地方的人民代表大会常务委员会中应当有实行区域自治的民族的公民担任主任或者副主任。"
     methods := [.literal, .systematic]
     conclusion := "应当有约束整体，或者允许任一职务类别满足，也允许两类均满足。"
     scopeNote := "不要求每一副主任均具该身份。"
     supporting := [⟨standingOfficeRequirement.reading.source, .relatedProvision, "宪法第113条第二款同列两类职务。"⟩]
     externalFacts := ["本级常委会名册及公民身份、民族归属。"] },
   fun area evidence =>
     if ethnicAutonomousAreas.contains area then
       offices.expected.foldr (fun role acc => (evidence role).or acc) .negated
     else .undetermined⟩

/-- 民族自治地方人大常委会主任或副主任任一满足民族身份要求即可，范围外待核。 -/
theorem standing_status (area : Constitution.LocalOrgans.Unit) (e : StandingOffice → FactStatus) :
    standing.expected area e =
      if ethnicAutonomousAreas.contains area then (e .director).or (e .deputyDirector)
      else .undetermined := by
  simp [standing, offices, FactStatus.or_negated]

theorem standing_iff (area : Constitution.LocalOrgans.Unit) (e : StandingOffice → FactStatus) :
    standing.expected area e = .established ↔
      ethnicAutonomousAreas.contains area = true ∧
        (e .director = .established ∨ e .deputyDirector = .established) := by
  simp only [standing, offices, List.foldr]
  split <;> simp_all
  cases e .director <;> cases e .deputyDirector <;> decide

@[legal_model] def heads : LegalModel (List Constitution.LocalOrgans.Unit) :=
  ⟨{ source := subjects.reading.source.atPosition 17 "1" "自治区主席、自治州州长、自治县县长"
     methods := [.literal]
     conclusion := "按辖区索引本级政府正职。"
     scopeNote := "每一层级只对应原文指定的正职。" },
   [.autonomousRegion, .autonomousPrefecture, .autonomousCounty]⟩

@[legal_model] def headTerms : LegalModel.EnumerationMapping heads :=
  { entries := [("自治区主席", [.autonomousRegion]), ("自治州州长", [.autonomousPrefecture]),
                ("自治县县长", [.autonomousCounty])] }

/-- 只核所查人员本人。非相应正职或职务未核，均不能用本句判断其任职。 -/
@[legal_model] def chief : LegalModel (Constitution.LocalOrgans.Unit → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 17 "1"
       "自治区主席、自治州州长、自治县县长由实行区域自治的民族的公民担任。"
     methods := [.literal, .systematic]
     conclusion := "职务逐一对应，身份要求落在该正职本人。"
     scopeNote := "不判断其他任职条件。"
     supporting := [⟨executiveEligibilityBinding.reading.source, .relatedProvision, "宪法第114条同列三职。"⟩]
     externalFacts := ["地方类别、本人是否担任对应正职、是否为实行区域自治的民族的公民。"] },
   fun area incumbent identity =>
     if heads.expected.contains area && incumbent == .established then identity else .undetermined⟩

theorem chief_iff (area : Constitution.LocalOrgans.Unit) (i e : FactStatus) :
    chief.expected area i e = .established ↔
      (area = .autonomousRegion ∨ area = .autonomousPrefecture ∨ area = .autonomousCounty) ∧
        i = .established ∧ e = .established := by
  cases area <;> cases i <;> cases e <;> decide

theorem wrong_office (area : Constitution.LocalOrgans.Unit) (e : FactStatus) :
    chief.expected area .negated e = .undetermined := by cases area <;> rfl

/-- 副主任符合即足以满足常委会组成要求，不能补足政府正职本人的身份。 -/
theorem deputy_only (area : Constitution.LocalOrgans.Unit) (h : area ∈ heads.expected) (director : FactStatus) :
    standing.expected area (fun | .director => director | .deputyDirector => .established) =
      .established ∧ chief.expected area .established .negated = .negated := by
  simp [heads] at h
  rcases h with rfl | rfl | rfl <;> cases director <;> decide

example : standing.expected .autonomousCounty
    (fun | .director => .negated | .deputyDirector => .undetermined) = .undetermined := by decide

/-! ## 第17、18条　两类人员分别核定合理配备 -/

/-- 配备评价的对象，限本地方。 -/
@[legal_model, legal_non_action] inductive Group where
  | exercisingAutonomy | otherMinorities
  deriving DecidableEq, Repr

@[legal_model] def governmentGroups : LegalModel (List Group) :=
  ⟨{ source := subjects.reading.source.atPosition 17 "1" "实行区域自治的民族和其他少数民族"
     methods := [.literal]
     conclusion := "政府其他组成人员的合理性评价涵盖两类人员。"
     scopeNote := "不包括政府正职的个人身份判断。" },
   [.exercisingAutonomy, .otherMinorities]⟩

@[legal_model] def governmentTerms : LegalModel.EnumerationMapping governmentGroups :=
  { entries := [("实行区域自治的民族", [.exercisingAutonomy]), ("其他少数民族", [.otherMinorities])] }

@[legal_model] def departmentGroups : LegalModel (List Group) :=
  ⟨{ source := subjects.reading.source.atPosition 18 "1" "实行区域自治的民族和其他少数民族"
     methods := [.literal]
     conclusion := "所属工作部门干部配备也须评价两类人员。"
     scopeNote := "不借用其他人员的评价结果。" },
   [.exercisingAutonomy, .otherMinorities]⟩

@[legal_model] def departmentTerms : LegalModel.EnumerationMapping departmentGroups :=
  { entries := [("实行区域自治的民族", [.exercisingAutonomy]), ("其他少数民族", [.otherMinorities])] }

/-- 分别核实岗位范围、评价是否覆盖指定群体、整体配备是否合理。缺少一类评价不能推知整体。 -/
@[legal_model] structure Staffing where
  inScope : FactStatus
  assessed : Group → FactStatus
  reasonable : FactStatus

@[legal_model] def members : LegalModel (Staffing → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 17 "1"
       "自治区、自治州、自治县的人民政府的其他组成人员，应当合理配备实行区域自治的民族和其他少数民族的人员。"
     methods := [.literal]
     conclusion := "政府其他组成人员整体适用合理配备要求，与首长本人身份分查。"
     scopeNote := "不设固定比例。"
     externalFacts := ["是否属于本句人员范围、两类民族人员配备是否合理。"] },
   fun s => if s.inScope == .established &&
         governmentGroups.expected.all (fun group => s.assessed group == .established) then
       s.reasonable else .undetermined⟩

/-- 政府其他组成人员范围和两类民族配备评估均已核实时才采用合理性判断。 -/
theorem members_status (s : Staffing) :
    members.expected s =
      if s.inScope = .established ∧ s.assessed .exercisingAutonomy = .established ∧
          s.assessed .otherMinorities = .established then s.reasonable else .undetermined := by
  simp [members, governmentGroups]

/-- 第一项查所属工作部门，第二项联核政府其他组成人员与部门干部两项要求。 -/
@[legal_model] def departments : LegalModel (Staffing → Staffing → FactStatus × FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 18 "1"
       "民族自治地方的自治机关所属工作部门的干部中，应当合理配备实行区域自治的民族和其他少数民族的人员。"
     methods := [.literal, .systematic]
     conclusion := "所属工作部门干部另负配备要求。两项均满足才可肯定两项全部符合。"
     scopeNote := "仅联核两个群体，不能用一个群体的配备替代另一个。"
     supporting := [⟨members.reading.source, .relatedProvision, "政府其他组成人员另查第17条第一款。"⟩]
     externalFacts := ["两组人员范围、各自对实行区域自治的民族和其他少数民族人员的合理配备评价。"] },
   fun staff govt =>
     let result := if staff.inScope == .established &&
         departmentGroups.expected.all (fun group => staff.assessed group == .established) then
       staff.reasonable else .undetermined
     (result, result.and (members.expected govt))⟩

theorem both_staffs (d g : Staffing) :
    (departments.expected d g).2 = .established ↔
      (d.inScope = .established ∧ d.assessed .exercisingAutonomy = .established ∧
        d.assessed .otherMinorities = .established ∧ d.reasonable = .established) ∧
      (g.inScope = .established ∧ g.assessed .exercisingAutonomy = .established ∧
        g.assessed .otherMinorities = .established ∧ g.reasonable = .established) := by
  have conj (a b : FactStatus) : a.and b = .established ↔ a = .established ∧ b = .established := by
    cases a <;> cases b <;> decide
  simp [departments, members, departmentGroups, governmentGroups, conj, apply_ite (fun x => x = FactStatus.established), and_assoc]

theorem department_unassessed (d g : Staffing) (h : d.assessed .otherMinorities ≠ .established) :
    (departments.expected d g).1 = .undetermined := by
  simp [departments, departmentGroups, h]

example : departments.expected ⟨.established, fun _ => .established, .established⟩
    ⟨.established, fun _ => .established, .negated⟩ = (.established, .negated) := by decide

/-! ## 第19条　制定、批准和双重备案 -/

@[legal_model] def instruments : LegalModel (List Ordinance) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1" "制定自治条例和单行条例"
     methods := [.literal]
     conclusion := "两类条例共用本条的分级报批规则。"
     scopeNote := "不含一般地方性法规。" },
   [.autonomousOrdinance, .separateOrdinance]⟩

@[legal_model] def instrumentTerms : LegalModel.EnumerationMapping instruments :=
  { entries := [("制定自治条例", [.autonomousOrdinance]), ("单行条例", [.separateOrdinance])] }

/-- 由外部核实是该地方的人大，并已依当地民族特点制定所查条例。 -/
@[legal_model] def enactment :
    LegalModel (OrgType → Ordinance → FactStatus → (Ordinance → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1"
       "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。"
     methods := [.literal]
     conclusion := "按本级人大身份和具体条例分别查明制定事实。"
     scopeNote := "只对核实为本级人大的主体作判断，有权制定不推定必须制定。"
     externalFacts := ["机关类别、是否本级人大、是否依当地民族的政治经济文化特点制定该条例。"] },
   fun actor kind localBody made =>
     if actor == localCongressType && localBody == .established &&
         instruments.expected.contains kind then made kind else .undetermined⟩

theorem government_not_congress (kind : Ordinance) (localBody : FactStatus)
    (made : Ordinance → FactStatus) :
    enactment.expected localGovernmentType kind localBody made = .undetermined := by
  rfl

@[legal_model] def regional :
    LegalModel (FactStatus → (OrgId → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1"
       "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。"
     methods := [.literal]
     conclusion := "制定已核实后核查全国人大常委会批准。"
     scopeNote := "仅问生效所需批准，不推定具体施行日或其他程序完成。"
     externalFacts := ["制定核验结果、同一条例报各机关并获有效批准的事实。"] },
   fun made approvals => if made == .established then approvals npcscOrgId else .undetermined⟩

/-- 自治区条例制定已确认时取全国人大常委会批准状态，否则未定。 -/
theorem regional_status (made : FactStatus) (a : OrgId → FactStatus) :
    regional.expected made a =
      match made with
      | .established => a npcscOrgId
      | .negated | .undetermined => .undetermined := by
  cases made <;> rfl

@[legal_model] def parents : LegalModel (List Constitution.LocalOrgans.Unit) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1" "省、自治区、直辖市"
     methods := [.literal]
     conclusion := "批准机关的地域层级包括直辖市。"
     scopeNote := "只列地域类别，不认定现实隶属关系。" },
   [.province, .autonomousRegion, .municipality]⟩

@[legal_model] def parentTerms : LegalModel.EnumerationMapping parents :=
  { entries := [("省", [.province]), ("自治区", [.autonomousRegion]), ("直辖市", [.municipality])] }

@[legal_model] def recipients : LegalModel (List OrgId) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1" "全国人民代表大会常务委员会和国务院"
     methods := [.literal]
     conclusion := "备案对象包括两个机关。"
     scopeNote := "限自治州、自治县的两类条例。" },
   [npcscOrgId, stateCouncilOrgId]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("全国人民代表大会常务委员会", [npcscOrgId]), ("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def recipientRefs :
    OrganizationReferences recipientTerms := ⟨fun id => some (.organization id)⟩

/-- 限自治州、自治县。第一项为批准条件，第二项为两处备案事实。
同一条例的备案可单独核实，无从反推批准或合法性。 -/
@[legal_model] def lower :
    LegalModel (FactStatus → Constitution.LocalOrgans.Unit → FactStatus →
      (OrgId → FactStatus) → FactStatus × FactStatus) :=
  ⟨{ source := subjects.reading.source.atPosition 19 "1"
       "自治州、自治县的自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会和国务院备案。"
     methods := [.literal]
     conclusion := "批准后生效与并报备案分查。备案须覆盖两个对象，不作为本句的生效条件。"
     scopeNote := "制定未核实则不判后续效果。具体公布、施行时间和备案报送人另查。"
     externalFacts := ["制定核验结果、所属省级区划类别、已报所属该级人大常委会并获有效批准、逐机关备案事实。"] },
   fun made parent approval filed =>
     if made == .established then
       (if parents.expected.contains parent then approval else .undetermined,
        recipients.expected.foldr (fun id acc => (filed id).and acc) .established)
     else (.undetermined, .undetermined)⟩

/-- 自治州县条例制定确认后分查省级批准和两处备案，备案不替代批准。 -/
theorem lower_status (made : FactStatus) (parent : Constitution.LocalOrgans.Unit)
    (approval : FactStatus) (filed : OrgId → FactStatus) :
    lower.expected made parent approval filed =
      (if made = .established ∧
          (parent = .province ∨ parent = .autonomousRegion ∨ parent = .municipality)
       then approval else .undetermined,
       if made = .established then (filed npcscOrgId).and (filed stateCouncilOrgId)
       else .undetermined) := by
  cases made <;> simp [lower, parents, recipients, FactStatus.and_established]

theorem regional_requires_national (m : FactStatus) (a : OrgId → FactStatus) :
    regional.expected m a = .established ↔
      m = .established ∧ a npcscOrgId = .established := by
  cases m <;> simp [regional]

theorem lower_approval (p : Constitution.LocalOrgans.Unit) (a : FactStatus) (f : OrgId → FactStatus) :
    (lower.expected .established p a f).1 = .established ↔
      (p = .province ∨ p = .autonomousRegion ∨ p = .municipality) ∧ a = .established := by
  simp only [lower, ↓reduceIte, beq_self_eq_true]
  cases p <;> cases a <;> decide

theorem two_filings (p : Constitution.LocalOrgans.Unit) (a : FactStatus) (f : OrgId → FactStatus) :
    (lower.expected .established p a f).2 = .established ↔
      f npcscOrgId = .established ∧ f stateCouncilOrgId = .established := by
  simp only [lower, recipients, List.foldr, ↓reduceIte, beq_self_eq_true]
  cases f npcscOrgId <;> cases f stateCouncilOrgId <;> decide

theorem municipal_separation (a : FactStatus) :
    lower.expected .established .municipality a
      (fun id => FactStatus.ofBool (id == npcscOrgId)) = (a, .negated) := by
  cases a <;> decide

example : lower.expected .established .province .negated (fun _ => .established) =
    (.negated, .established) := by decide

/-- 宪法第116条的备案明列项没有国务院。只比较文字列举，不推出禁止另行备案。 -/
theorem filing_lists_differ (a : FactStatus) :
    (.organization stateCouncilOrgId, .file) ∉ lowerProcedure.expected ∧
    (lower.expected .established .province a
      (fun id => FactStatus.ofBool (id == npcscOrgId))).2 = .negated := by
  cases a <;> decide

example : recipientRefs.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) ∧
    recipientRefs.referent npcscOrgId = some (.organization npcscOrgId) := by decide

example : enactment.expected localCongressType .separateOrdinance .established
    (fun | .autonomousOrdinance => .negated | .separateOrdinance => .established) =
      .established := by decide

-- 对照同一条内的范围、规则和款号，防止改动法源定位而运算结果不变。
example :
    [subjects.reading.source, initial.reading.source, boundaryChange.reading.source,
     regularRecipients.reading.source, accountability.reading.source, offices.reading.source, standing.reading.source,
     heads.reading.source, chief.reading.source, governmentGroups.reading.source,
     departmentGroups.reading.source, members.reading.source, departments.reading.source,
     instruments.reading.source, enactment.reading.source, regional.reading.source,
     parents.reading.source, recipients.reading.source, lower.reading.source].map
       (fun x => (x.provision.article, x.provision.paragraph)) =
    [(14,"1"), (14,"1"), (14,"2"), (15,"2"), (15,"2"), (16,"3"), (16,"3"),
     (17,"1"), (17,"1"), (17,"1"), (18,"1"), (17,"1"), (18,"1"),
     (19,"1"), (19,"1"), (19,"1"), (19,"1"), (19,"1"), (19,"1")] := by decide


/-! ## 第20条：上级国家机关文件变通或停止执行报批及六十日答复期限 -/

@[legal_model] structure Art20AdaptOrStopFacts where
  unsuitableForLocalConditions : FactStatus
  reportedToSuperior : FactStatus
  superiorApproved : FactStatus
  replyDays : Option Nat
  deriving DecidableEq, Repr

/-- 第20条：依次核验自治机关可否变通或停止执行，以及上级国家机关收到报告后是否在六十日内答复。 -/
@[legal_model] def art20AdaptOrStopModel :
    LegalModel (Art20AdaptOrStopFacts → FactStatus × FactStatus) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 20) "1"
    "上级国家机关的决议、决定、命令和指示，如有不适合民族自治地方实际情况的，自治机关可以报经该上级国家机关批准，变通执行或者停止执行；该上级国家机关应当在收到报告之日起六十日内给予答复。").literalModel
    "变通或停止执行上级国家机关文件须同时满足不适合本地实际、已报请且获该上级国家机关批准；该上级国家机关收到报告后须在六十日内答复。"
    "与 `CnLaw.Semantics.StatutoryPeriods.Autonomy` 的日期差模型互补，三态缺证保持 `.undetermined`。"
    (fun f =>
      let mayAdaptOrStop :=
        f.unsuitableForLocalConditions.and (f.reportedToSuperior.and f.superiorApproved)
      let timelyReply := match f.reportedToSuperior, f.replyDays with
        | .established, some d => FactStatus.ofBool (decide (d ≤ 60))
        | _, _ => .undetermined
      (mayAdaptOrStop, timelyReply))

theorem art20_adapt_or_stop_iff (f : Art20AdaptOrStopFacts) :
    ((art20AdaptOrStopModel.expected f).1 = .established ↔
      f.unsuitableForLocalConditions = .established ∧
      f.reportedToSuperior = .established ∧
      f.superiorApproved = .established) ∧
    ((art20AdaptOrStopModel.expected f).2 = .established ↔
      f.reportedToSuperior = .established ∧ ∃ d, f.replyDays = some d ∧ d ≤ 60) := by
  rcases f with ⟨u, r, a, days⟩
  constructor
  · simp only [art20AdaptOrStopModel, LawSource.SourceText.literalModel, LegalModel.literal,
      FactStatus.and_eq_established_iff]
  · cases r with
    | established =>
      cases days with
      | none =>
        simp [art20AdaptOrStopModel, LawSource.SourceText.literalModel, LegalModel.literal]
      | some d =>
        simp only [art20AdaptOrStopModel, LawSource.SourceText.literalModel, LegalModel.literal,
          Option.some.injEq, exists_eq_left']
        cases h : decide (d ≤ 60)
        · simp [FactStatus.ofBool, decide_eq_false_iff_not.mp h]
        · simp [FactStatus.ofBool, decide_eq_true_eq.mp h]
    | negated =>
      simp [art20AdaptOrStopModel, LawSource.SourceText.literalModel, LegalModel.literal]
    | undetermined =>
      simp [art20AdaptOrStopModel, LawSource.SourceText.literalModel, LegalModel.literal]

/-! ## 逐条机器核验投影（第14–20条） -/

@[legal_model, legal_non_action] inductive OrgansNormClause where
  | art14p1Clause
  | art14p2r0EstablishClause
  | art14p2r0BoundaryClause
  | art14p2r1Clause
  | art15p1Clause
  | art15p2r0Clause
  | art15p2r1Clause
  | art15p3Clause
  | art16p2Prefix
  | art16p1Clause
  | art16p2Clause
  | art16p3Clause
  | art17p1r0Clause
  | art17p1r1Clause
  | art17p2r0Clause
  | art17p2r1Clause
  | art18p1Clause
  | art19p1r0Clause
  | art19p1r1Clause
  | art20p1r0Clause
  | art20p1r1Clause
  deriving DecidableEq, Repr

@[legal_model] def art14p1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 14) "1"
    "民族自治地方的建立、区域界线的划分、名称的组成，由上级国家机关会同有关地方的国家机关，和有关民族的代表充分协商拟定，按照法律规定的程序报请批准。").literalModel
    "核验第14条第1款规范条款。" "仅核对第14条第1款。" [.art14p1Clause]

@[legal_model] def art14p1NormMapping : LegalModel.EnumerationMapping art14p1NormModel :=
  art14p1NormModel.mapSingleExplicit "民族自治地方的建立、区域界线的划分、名称的组成，由上级国家机关会同有关地方的国家机关，和有关民族的代表充分协商拟定，按照法律规定的程序报请批准" [.art14p1Clause]

@[norm_projection] def art14p1NormProjection : LegalModel.EnumerationProjection art14p1NormModel :=
  art14p1NormMapping.statement .procedure "上级国家机关会同有关地方的国家机关，和有关民族的代表"
    (decode := art14p1NormMapping.decodeExact "充分协商拟定民族自治地方的建立、区域界线的划分、名称的组成，并按照法律规定的程序报请批准" "民族自治地方的建立、区域界线的划分、名称的组成，由上级国家机关会同有关地方的国家机关，和有关民族的代表充分协商拟定，按照法律规定的程序报请批准")

@[legal_model] def art14p2r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 14) "2"
    "民族自治地方一经建立，未经法定程序，不得撤销或者合并；民族自治地方的区域界线一经确定，未经法定程序，不得变动").literalModel
    "核验第14条第2款规范条款。" "仅核对第14条第2款。" [.art14p2r0EstablishClause, .art14p2r0BoundaryClause]

@[legal_model] def art14p2r0NormMapping : LegalModel.EnumerationMapping art14p2r0NormModel :=
  art14p2r0NormModel.mapAtoms
    [("民族自治地方一经建立，未经法定程序，不得撤销或者合并", .art14p2r0EstablishClause),
     ("民族自治地方的区域界线一经确定，未经法定程序，不得变动", .art14p2r0BoundaryClause)]

@[norm_projection] def art14p2r0NormProjection : LegalModel.EnumerationProjection art14p2r0NormModel :=
  art14p2r0NormMapping.statement .prohibition "任何机关"
    (decode := fun text => do
      guard (text == "未经法定程序撤销或者合并民族自治地方、变动民族自治地方的区域界线")
      let a ← art14p2r0NormMapping.decode "民族自治地方一经建立，未经法定程序，不得撤销或者合并"
      let b ← art14p2r0NormMapping.decode "民族自治地方的区域界线一经确定，未经法定程序，不得变动"
      pure (a ++ b))

@[legal_model] def art14p2BoundaryClauseModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 14) "2"
    "民族自治地方的区域界线一经确定，未经法定程序，不得变动").literalModel
    "逐字映射第14条第2款界线变动禁止分句（对应 `boundaryChange` 前半句引文）。"
    "仅绑定第14条第2款界线变动禁止分句。" [.art14p2r0BoundaryClause]

@[legal_model] def art14p2BoundaryClauseMapping : LegalModel.EnumerationMapping art14p2BoundaryClauseModel :=
  art14p2BoundaryClauseModel.mapSingleExplicit
    "民族自治地方的区域界线一经确定，未经法定程序，不得变动" [.art14p2r0BoundaryClause]

@[legal_model] def art14p2r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 14) "2"
    "确实需要撤销、合并或者变动的，由上级国家机关的有关部门和民族自治地方的自治机关充分协商拟定，按照法定程序报请批准。").literalModel
    "核验第14条第2款规范条款。" "仅核对第14条第2款。" [.art14p2r1Clause]

@[legal_model] def art14p2r1NormMapping : LegalModel.EnumerationMapping art14p2r1NormModel :=
  art14p2r1NormModel.mapSingleExplicit "确实需要撤销、合并或者变动的，由上级国家机关的有关部门和民族自治地方的自治机关充分协商拟定，按照法定程序报请批准" [.art14p2r1Clause]

@[norm_projection] def art14p2r1NormProjection : LegalModel.EnumerationProjection art14p2r1NormModel :=
  art14p2r1NormMapping.statement .procedure "上级国家机关的有关部门和民族自治地方的自治机关"
    (decode := art14p2r1NormMapping.decodeExact "充分协商拟定撤销、合并或者变动方案，并按照法定程序报请批准" "确实需要撤销、合并或者变动的，由上级国家机关的有关部门和民族自治地方的自治机关充分协商拟定，按照法定程序报请批准")
    (prerequisites := ["确实需要撤销、合并或者变动"])

@[legal_model] def art15p1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 15) "1"
    "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府。").literalModel
    "核验第15条第1款规范条款。" "仅核对第15条第1款。" [.art15p1Clause]

@[legal_model] def art15p1NormMapping : LegalModel.EnumerationMapping art15p1NormModel :=
  art15p1NormModel.mapSingleExplicit "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府" [.art15p1Clause]

@[norm_projection] def art15p1NormProjection : LegalModel.EnumerationProjection art15p1NormModel :=
  art15p1NormMapping.statement .composition "民族自治地方的自治机关"
    (decode := art15p1NormMapping.decodeExact "是自治区、自治州、自治县的人民代表大会和人民政府" "民族自治地方的自治机关是自治区、自治州、自治县的人民代表大会和人民政府")

@[legal_model] def art15p2r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 15) "2"
    "民族自治地方的人民政府对本级人民代表大会和上一级国家行政机关负责并报告工作，在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作。").literalModel
    "核验第15条第2款规范条款。" "仅核对第15条第2款。" [.art15p2r0Clause]

@[legal_model] def art15p2r0NormMapping : LegalModel.EnumerationMapping art15p2r0NormModel :=
  art15p2r0NormModel.mapSingleExplicit "民族自治地方的人民政府对本级人民代表大会和上一级国家行政机关负责并报告工作，在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作" [.art15p2r0Clause]

@[norm_projection] def art15p2r0NormProjection : LegalModel.EnumerationProjection art15p2r0NormModel :=
  art15p2r0NormMapping.statement .duty "民族自治地方的人民政府"
    (decode := art15p2r0NormMapping.decodeExact "对本级人民代表大会和上一级国家行政机关负责并报告工作；在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作" "民族自治地方的人民政府对本级人民代表大会和上一级国家行政机关负责并报告工作，在本级人民代表大会闭会期间，对本级人民代表大会常务委员会负责并报告工作")
    (proceduralTiming := some "本级人民代表大会闭会期间")

@[legal_model] def art15p2r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 15) "2"
    "各民族自治地方的人民政府都是国务院统一领导下的国家行政机关，都服从国务院。").literalModel
    "核验第15条第2款规范条款。" "仅核对第15条第2款。" [.art15p2r1Clause]

@[legal_model] def art15p2r1NormMapping : LegalModel.EnumerationMapping art15p2r1NormModel :=
  art15p2r1NormModel.mapSingleExplicit "各民族自治地方的人民政府都是国务院统一领导下的国家行政机关，都服从国务院" [.art15p2r1Clause]

@[norm_projection] def art15p2r1NormProjection : LegalModel.EnumerationProjection art15p2r1NormModel :=
  art15p2r1NormMapping.statement .duty "各民族自治地方的人民政府"
    (decode := art15p2r1NormMapping.decodeExact "作为国务院统一领导下的国家行政机关，服从国务院" "各民族自治地方的人民政府都是国务院统一领导下的国家行政机关，都服从国务院")

@[legal_model] def art15p3NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 15) "3"
    "民族自治地方的自治机关的组织和工作，根据宪法和法律，由民族自治地方的自治条例或者单行条例规定。").literalModel
    "核验第15条第3款规范条款。" "仅核对第15条第3款。" [.art15p3Clause]

@[legal_model] def art15p3NormMapping : LegalModel.EnumerationMapping art15p3NormModel :=
  art15p3NormModel.mapSingleExplicit "民族自治地方的自治机关的组织和工作，根据宪法和法律，由民族自治地方的自治条例或者单行条例规定" [.art15p3Clause]

@[norm_projection] def art15p3NormProjection : LegalModel.EnumerationProjection art15p3NormModel :=
  art15p3NormMapping.statement .procedure "民族自治地方的自治机关"
    (decode := art15p3NormMapping.decodeExact "组织和工作根据宪法和法律，由民族自治地方的自治条例或者单行条例规定" "民族自治地方的自治机关的组织和工作，根据宪法和法律，由民族自治地方的自治条例或者单行条例规定")

/-- 第16条第2款首段“民族自治地方的人民代表大会中，”未收入上游 `S009.i_32.quote`，保留逐字原文映射。 -/
@[legal_model] def art16p2PrefixModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 16) "2"
    "民族自治地方的人民代表大会中，").literalModel
    "逐字映射第16条第2款首句限定短语（上游 `S009.i_32.quote` 略去该短语）。"
    "仅绑定第16条第2款首句限定短语。" [.art16p2Prefix]

@[legal_model] def art16p2PrefixMapping : LegalModel.EnumerationMapping art16p2PrefixModel :=
  art16p2PrefixModel.mapSingleExplicit "民族自治地方的人民代表大会中" [.art16p2Prefix]

@[legal_model] def art16p1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 16) "1"
    "民族自治地方的人民代表大会中，除实行区域自治的民族的代表外，其他居住在本行政区域内的民族也应当有适当名额的代表。").literalModel
    "核验第16条第1款规范条款。" "仅核对第16条第1款。" [.art16p1Clause]

@[legal_model] def art16p1NormMapping : LegalModel.EnumerationMapping art16p1NormModel :=
  art16p1NormModel.mapSingleExplicit "民族自治地方的人民代表大会中，除实行区域自治的民族的代表外，其他居住在本行政区域内的民族也应当有适当名额的代表" [.art16p1Clause]

@[norm_projection] def art16p1NormProjection : LegalModel.EnumerationProjection art16p1NormModel :=
  art16p1NormMapping.statement .duty "民族自治地方的人民代表大会"
    (decode := art16p1NormMapping.decodeExact "除实行区域自治的民族的代表外，其他居住在本行政区域内的民族也应当有适当名额的代表" "民族自治地方的人民代表大会中，除实行区域自治的民族的代表外，其他居住在本行政区域内的民族也应当有适当名额的代表")

@[legal_model] def art16p2NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 16) "2"
    "实行区域自治的民族和其他少数民族代表的名额和比例，根据法律规定的原则，由省、自治区、直辖市的人民代表大会常务委员会决定，并报全国人民代表大会常务委员会备案。").literalModel
    "核验第16条第2款规范条款。" "仅核对第16条第2款。" [.art16p2Clause]

@[legal_model] def art16p2NormMapping : LegalModel.EnumerationMapping art16p2NormModel :=
  art16p2NormModel.mapSingleExplicit "实行区域自治的民族和其他少数民族代表的名额和比例，根据法律规定的原则，由省、自治区、直辖市的人民代表大会常务委员会决定，并报全国人民代表大会常务委员会备案" [.art16p2Clause]

@[norm_projection] def art16p2NormProjection : LegalModel.EnumerationProjection art16p2NormModel :=
  art16p2NormMapping.statement .procedure "省、自治区、直辖市的人民代表大会常务委员会"
    (decode := art16p2NormMapping.decodeExact "根据法律规定的原则，决定实行区域自治的民族和其他少数民族代表的名额和比例，并报全国人民代表大会常务委员会备案" "实行区域自治的民族和其他少数民族代表的名额和比例，根据法律规定的原则，由省、自治区、直辖市的人民代表大会常务委员会决定，并报全国人民代表大会常务委员会备案")

@[legal_model] def art16p3NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 16) "3"
    "民族自治地方的人民代表大会常务委员会中应当有实行区域自治的民族的公民担任主任或者副主任。").literalModel
    "核验第16条第3款规范条款。" "仅核对第16条第3款。" [.art16p3Clause]

@[legal_model] def art16p3NormMapping : LegalModel.EnumerationMapping art16p3NormModel :=
  art16p3NormModel.mapSingleExplicit "民族自治地方的人民代表大会常务委员会中应当有实行区域自治的民族的公民担任主任或者副主任" [.art16p3Clause]

@[norm_projection] def art16p3NormProjection : LegalModel.EnumerationProjection art16p3NormModel :=
  art16p3NormMapping.statement .duty "民族自治地方的人民代表大会常务委员会"
    (decode := art16p3NormMapping.decodeExact "应当有实行区域自治的民族的公民担任主任或者副主任" "民族自治地方的人民代表大会常务委员会中应当有实行区域自治的民族的公民担任主任或者副主任")

@[legal_model] def art17p1r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 17) "1"
    "自治区主席、自治州州长、自治县县长由实行区域自治的民族的公民担任。").literalModel
    "核验第17条第1款规范条款。" "仅核对第17条第1款。" [.art17p1r0Clause]

@[legal_model] def art17p1r0NormMapping : LegalModel.EnumerationMapping art17p1r0NormModel :=
  art17p1r0NormModel.mapSingleExplicit "自治区主席、自治州州长、自治县县长由实行区域自治的民族的公民担任" [.art17p1r0Clause]

@[norm_projection] def art17p1r0NormProjection : LegalModel.EnumerationProjection art17p1r0NormModel :=
  art17p1r0NormMapping.statement .duty "自治区主席、自治州州长、自治县县长"
    (decode := art17p1r0NormMapping.decodeExact "由实行区域自治的民族的公民担任" "自治区主席、自治州州长、自治县县长由实行区域自治的民族的公民担任")

@[legal_model] def art17p1r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 17) "1"
    "自治区、自治州、自治县的人民政府的其他组成人员，应当合理配备实行区域自治的民族和其他少数民族的人员。").literalModel
    "核验第17条第1款规范条款。" "仅核对第17条第1款。" [.art17p1r1Clause]

@[legal_model] def art17p1r1NormMapping : LegalModel.EnumerationMapping art17p1r1NormModel :=
  art17p1r1NormModel.mapSingleExplicit "自治区、自治州、自治县的人民政府的其他组成人员，应当合理配备实行区域自治的民族和其他少数民族的人员" [.art17p1r1Clause]

@[norm_projection] def art17p1r1NormProjection : LegalModel.EnumerationProjection art17p1r1NormModel :=
  art17p1r1NormMapping.statement .duty "自治区、自治州、自治县的人民政府的其他组成人员"
    (decode := art17p1r1NormMapping.decodeExact "应当合理配备实行区域自治的民族和其他少数民族的人员" "自治区、自治州、自治县的人民政府的其他组成人员，应当合理配备实行区域自治的民族和其他少数民族的人员")

@[legal_model] def art17p2r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 17) "2"
    "民族自治地方的人民政府实行自治区主席、自治州州长、自治县县长负责制。").literalModel
    "核验第17条第2款规范条款。" "仅核对第17条第2款。" [.art17p2r0Clause]

@[legal_model] def art17p2r0NormMapping : LegalModel.EnumerationMapping art17p2r0NormModel :=
  art17p2r0NormModel.mapSingleExplicit "民族自治地方的人民政府实行自治区主席、自治州州长、自治县县长负责制" [.art17p2r0Clause]

@[norm_projection] def art17p2r0NormProjection : LegalModel.EnumerationProjection art17p2r0NormModel :=
  art17p2r0NormMapping.statement .composition "民族自治地方的人民政府"
    (decode := art17p2r0NormMapping.decodeExact "实行自治区主席、自治州州长、自治县县长负责制" "民族自治地方的人民政府实行自治区主席、自治州州长、自治县县长负责制")

@[legal_model] def art17p2r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 17) "2"
    "自治区主席、自治州州长、自治县县长，分别主持本级人民政府工作。").literalModel
    "核验第17条第2款规范条款。" "仅核对第17条第2款。" [.art17p2r1Clause]

@[legal_model] def art17p2r1NormMapping : LegalModel.EnumerationMapping art17p2r1NormModel :=
  art17p2r1NormModel.mapSingleExplicit "自治区主席、自治州州长、自治县县长，分别主持本级人民政府工作" [.art17p2r1Clause]

@[norm_projection] def art17p2r1NormProjection : LegalModel.EnumerationProjection art17p2r1NormModel :=
  art17p2r1NormMapping.statement .authority "自治区主席、自治州州长、自治县县长"
    (decode := art17p2r1NormMapping.decodeExact "分别主持本级人民政府工作" "自治区主席、自治州州长、自治县县长，分别主持本级人民政府工作")

@[legal_model] def art18p1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 18) "1"
    "民族自治地方的自治机关所属工作部门的干部中，应当合理配备实行区域自治的民族和其他少数民族的人员。").literalModel
    "核验第18条第1款规范条款。" "仅核对第18条第1款。" [.art18p1Clause]

@[legal_model] def art18p1NormMapping : LegalModel.EnumerationMapping art18p1NormModel :=
  art18p1NormModel.mapSingleExplicit "民族自治地方的自治机关所属工作部门的干部中，应当合理配备实行区域自治的民族和其他少数民族的人员" [.art18p1Clause]

@[norm_projection] def art18p1NormProjection : LegalModel.EnumerationProjection art18p1NormModel :=
  art18p1NormMapping.statement .duty "民族自治地方的自治机关所属工作部门"
    (decode := art18p1NormMapping.decodeExact "干部中应当合理配备实行区域自治的民族和其他少数民族的人员" "民族自治地方的自治机关所属工作部门的干部中，应当合理配备实行区域自治的民族和其他少数民族的人员")

@[legal_model] def art19p1r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 19) "1"
    "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例。").literalModel
    "核验第19条第1款规范条款。" "仅核对第19条第1款。" [.art19p1r0Clause]

@[legal_model] def art19p1r0NormMapping : LegalModel.EnumerationMapping art19p1r0NormModel :=
  art19p1r0NormModel.mapSingleExplicit "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例" [.art19p1r0Clause]

@[norm_projection] def art19p1r0NormProjection : LegalModel.EnumerationProjection art19p1r0NormModel :=
  art19p1r0NormMapping.statement .authority "民族自治地方的人民代表大会"
    (decode := art19p1r0NormMapping.decodeExact "依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例" "民族自治地方的人民代表大会有权依照当地民族的政治、经济和文化的特点，制定自治条例和单行条例")

@[legal_model] def art19p1r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 19) "1"
    "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会和国务院备案。").literalModel
    "核验第19条第1款规范条款。" "仅核对第19条第1款。" [.art19p1r1Clause]

@[legal_model] def art19p1r1NormMapping : LegalModel.EnumerationMapping art19p1r1NormModel :=
  art19p1r1NormModel.mapSingleExplicit "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会和国务院备案" [.art19p1r1Clause]

@[norm_projection] def art19p1r1NormProjection : LegalModel.EnumerationProjection art19p1r1NormModel :=
  art19p1r1NormMapping.statement .procedure "民族自治地方的人民代表大会"
    (decode := art19p1r1NormMapping.decodeExact "自治区的自治条例和单行条例报全国人民代表大会常务委员会批准后生效；自治州、自治县的自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会和国务院备案" "自治区的自治条例和单行条例，报全国人民代表大会常务委员会批准后生效。自治州、自治县的自治条例和单行条例报省、自治区、直辖市的人民代表大会常务委员会批准后生效，并报全国人民代表大会常务委员会和国务院备案")

@[legal_model] def art20p1r0NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 20) "1"
    "上级国家机关的决议、决定、命令和指示，如有不适合民族自治地方实际情况的，自治机关可以报经该上级国家机关批准，变通执行或者停止执行").literalModel
    "核验第20条第1款规范条款。" "仅核对第20条第1款。" [.art20p1r0Clause]

@[legal_model] def art20p1r0NormMapping : LegalModel.EnumerationMapping art20p1r0NormModel :=
  art20p1r0NormModel.mapSingleExplicit "上级国家机关的决议、决定、命令和指示，如有不适合民族自治地方实际情况的，自治机关可以报经该上级国家机关批准，变通执行或者停止执行" [.art20p1r0Clause]

@[norm_projection] def art20p1r0NormProjection : LegalModel.EnumerationProjection art20p1r0NormModel :=
  art20p1r0NormMapping.statement .permission "民族自治地方的自治机关"
    (decode := art20p1r0NormMapping.decodeExact "报经该上级国家机关批准，变通执行或者停止执行上级国家机关的决议、决定、命令和指示" "上级国家机关的决议、决定、命令和指示，如有不适合民族自治地方实际情况的，自治机关可以报经该上级国家机关批准，变通执行或者停止执行")
    (prerequisites := ["上级国家机关的决议、决定、命令和指示不适合民族自治地方实际情况"])

@[legal_model] def art20p1r1NormModel : LegalModel (List OrgansNormClause) :=
  (LawSource.SourceText.inEdition ⟨"cn_02_009", "2001-02-28"⟩ (.ordinary 20) "1"
    "该上级国家机关应当在收到报告之日起六十日内给予答复。").literalModel
    "核验第20条第1款规范条款。" "仅核对第20条第1款。" [.art20p1r1Clause]

@[legal_model] def art20p1r1NormMapping : LegalModel.EnumerationMapping art20p1r1NormModel :=
  art20p1r1NormModel.mapSingleExplicit "该上级国家机关应当在收到报告之日起六十日内给予答复" [.art20p1r1Clause]

@[norm_projection] def art20p1r1NormProjection : LegalModel.EnumerationProjection art20p1r1NormModel :=
  art20p1r1NormMapping.statement .duty "上级国家机关"
    (decode := art20p1r1NormMapping.decodeExact "在收到报告之日起六十日内给予答复" "该上级国家机关应当在收到报告之日起六十日内给予答复")
    (proceduralTiming := some "收到报告之日起六十日内")
    (quantityConstraint := some "六十日")

end CnLaw.Semantics.EthnicRegionalAutonomy.Organs
