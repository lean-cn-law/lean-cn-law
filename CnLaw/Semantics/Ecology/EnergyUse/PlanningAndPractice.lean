import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Semantics.Constitution.StateInstitutions.Organizations

/-!
# 《中华人民共和国节约能源法》用能单位管理与工业节能
2018-10-26 第二次修正并施行。第24至26条逐项核履行或奖励条件，
第28条区分两项禁止行为，第30条核技术政策制定，第33条核机组新建禁令。
https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html

每次核同一主体、事项与考察期。单一事实证据冲突或未核定均输入未定。
主体未确认适格时不评价其履行或违规。下文不推断处罚或全法合规。
-/

namespace CnLaw.Semantics.EnergyUse.PlanningAndPractice
open CnLaw CnLaw.Organization
open CnLaw.Semantics.OrganizationAuthority (stateCouncilOrgId)

/-- 第24条要求制定并实施的两类对象。 -/
@[legal_model, legal_non_action] inductive Instrument where
  | plan | technicalMeasures
  deriving DecidableEq

@[legal_model] def instruments : LegalModel (List Instrument) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 24 "1"
       "制定并实施节能计划和节能技术措施"
     methods := [.literal]
     conclusion := "计划和技术措施均受两个动词支配。"
     scopeNote := "只列制定和实施的对象。" },
   [.plan, .technicalMeasures]⟩

@[legal_model] def instrumentTerms : LegalModel.EnumerationMapping instruments :=
  { entries := [("节能计划", [.plan]), ("节能技术措施", [.technicalMeasures])] }

/-- 两个证据函数按同一对象取值。未制定却称已实施同一文件或措施，交回核实。 -/
@[legal_model] def execution : LegalModel
    (FactStatus → (Instrument → FactStatus) → (Instrument → FactStatus) → Instrument → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 24 "1"
       "用能单位应当按照合理用能的原则，加强节能管理，制定并实施节能计划和节能技术措施，降低能源消耗。"
     methods := [.literal]
     conclusion := "逐项判断制定与实施是否齐备，单有制定不够。"
     scopeNote := "不以能耗变化替代履行，也不判断合理用能和实际降耗。"
     assumptions := ["同一对象的制定被否定而实施被肯定时暂不下结论。"]
     externalFacts := ["用能单位身份、各项制定和实施事实。"] },
   fun user made carried i =>
     if user = .established ∧ i ∈ instruments.expected then
       if made i = .negated ∧ carried i = .established then .undetermined
       else (made i).and (carried i)
     else .undetermined⟩

/-- 三态全表。缺制定且实施未明时仍可否定两者齐备。 -/
theorem energy_program_status (u : FactStatus) (m c : Instrument → FactStatus) (i : Instrument) :
    execution.expected u m c i =
      if u ≠ .established then .undetermined
      else if m i = .established then c i
      else if c i = .negated ∨ (m i = .negated ∧ c i = .undetermined) then .negated
      else .undetermined := by
  have hi : i ∈ instruments.expected := by cases i <;> decide
  change (if u = .established ∧ i ∈ instruments.expected then
    if m i = .negated ∧ c i = .established then FactStatus.undetermined
    else (m i).and (c i) else .undetermined) = _
  simp only [hi, and_true]
  cases u <;> cases m i <;> cases c i <;> decide

theorem energy_program_both (u : FactStatus) (m c : Instrument → FactStatus) :
    (∀ i, execution.expected u m c i = .established) ↔
      u = .established ∧ m .plan = .established ∧ c .plan = .established ∧
      m .technicalMeasures = .established ∧ c .technicalMeasures = .established := by
  have one (i : Instrument) : execution.expected u m c i = .established ↔
      u = .established ∧ m i = .established ∧ c i = .established := by
    rw [energy_program_status]
    cases u <;> cases m i <;> cases c i <;> decide
  simp only [one]
  constructor
  · intro h
    exact ⟨(h .plan).1, (h .plan).2.1, (h .plan).2.2, (h .technicalMeasures).2⟩
  · rintro ⟨h,a,b,d,e⟩ i
    cases i
    · exact ⟨h,a,b⟩
    · exact ⟨h,d,e⟩

/-- 第25条逐个核查的受奖对象。 -/
@[legal_model, legal_non_action] inductive Recipient where
  | collective | individual
  deriving DecidableEq

@[legal_model] def recipients : LegalModel (List Recipient) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 25 "1"
       "对节能工作取得成绩的集体、个人给予奖励。"
     methods := [.literal]
     conclusion := "两类对象各自以取得成绩为条件。"
     scopeNote := "不设量化成绩线。" },
   [.collective, .individual]⟩

@[legal_model] def recipientTerms : LegalModel.EnumerationMapping recipients :=
  { entries := [("集体", [.collective]), ("个人", [.individual])] }

/-- 第一项为建制履行，第二项为指定对象的奖励义务触发。 -/
@[legal_model] def incentives : LegalModel
    (FactStatus → FactStatus → (Recipient → FactStatus) → Recipient → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 25 "1"
       "用能单位应当建立节能目标责任制，对节能工作取得成绩的集体、个人给予奖励。"
     methods := [.literal]
     conclusion := "未建立目标责任制不消除对有成绩者的奖励义务。"
     scopeNote := "对每类各选一个对象，不判断是否已经发奖。"
     externalFacts := ["用能单位身份、建制、对应集体和个人的成绩。"] },
   fun user system merit who =>
     if user = .established then
       (system, if who ∈ recipients.expected then merit who else .undetermined)
     else (.undetermined, .undetermined)⟩

theorem energy_reward_independent (u s : FactStatus) (m : Recipient → FactStatus) (r : Recipient) :
    incentives.expected u s m r =
      if u ≠ .established then (.undetermined, .undetermined) else (s, m r) := by
  cases u <;> cases r <;> rfl

theorem energy_reward_without_system (m : Recipient → FactStatus)
    (h : m .individual = .established) :
    incentives.expected .established .negated m .individual = (.negated, .established) ∧
    incentives.expected .established .negated m .collective = (.negated, m .collective) := by
  rw [energy_reward_independent, energy_reward_independent, h]
  exact ⟨rfl, rfl⟩

/-- 第26条的教育内容类别，分别核实是否定期开展。 -/
@[legal_model, legal_non_action] inductive Instruction where
  | generalEducation | jobTraining
  deriving DecidableEq

@[legal_model] def subjects : LegalModel (List Instruction) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 26 "1"
       "用能单位应当定期开展节能教育和岗位节能培训。"
     methods := [.literal]
     conclusion := "定期同时修饰两类内容。"
     scopeNote := "不要求必须分两场举行。" },
   [.generalEducation, .jobTraining]⟩

@[legal_model] def subjectTerms : LegalModel.EnumerationMapping subjects :=
  { entries := [("节能教育", [.generalEducation]), ("岗位节能培训", [.jobTraining])] }

@[legal_model] def regularInstruction : LegalModel
    (FactStatus → (Instruction → FactStatus) → FactStatus) :=
  ⟨{ source := subjects.reading.source
     methods := [.literal]
     conclusion := "两类都定期开展才齐备，明确缺任一类即不齐备。"
     scopeNote := "不自行设定周期。"
     externalFacts := ["用能单位身份、各类是否定期开展。"] },
   fun user regular =>
     if user = .established then FactStatus.all (subjects.expected.map regular)
     else .undetermined⟩

theorem energy_training_complete (u : FactStatus) (r : Instruction → FactStatus) :
    regularInstruction.expected u r =
      if u ≠ .established then .undetermined
      else if r .generalEducation = .negated ∨ r .jobTraining = .negated then .negated
      else if r .generalEducation = .established ∧ r .jobTraining = .established then .established
      else .undetermined := by
  change (if u = .established then FactStatus.all [r .generalEducation, r .jobTraining]
    else .undetermined) = _
  cases u <;> cases r .generalEducation <;> cases r .jobTraining <;> decide

example : regularInstruction.expected .established
    (fun i => if i = .generalEducation then .established else .undetermined) = .undetermined := rfl

/-- 第28条第一句的行为要件，尚未判断提供者身份。无偿提供含实际提供能源。 -/
@[legal_model] def freeSupply : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 28 "1"
       "能源生产经营单位不得向本单位职工无偿提供能源。"
     methods := [.literal]
     conclusion := "必须同时是本单位职工和无偿供能。"
     scopeNote := "只核行为，不据此认定提供者是能源生产经营单位。"
     externalFacts := ["受供人与提供者的职工关系、无偿供能事实。"] },
   fun own free => own.and free⟩

/-- 第一项核能源生产经营单位的无偿供能，第二项核任何单位的能源消费包费制。 -/
@[legal_model] def prohibitedPractices : LegalModel
    (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 28 "1"
       "任何单位不得对能源消费实行包费制。"
     supporting := [⟨freeSupply.reading.source, .relatedProvision, "分别核对前句的较窄主体与受供人。"⟩]
     methods := [.literal, .systematic]
     conclusion := "包费制禁令不要求生产经营能源或向本单位职工供能。"
     scopeNote := "分别判断是否命中禁令。单位身份未确立时两项均未决，不能据此免责。"
     externalFacts := ["单位身份、能源生产经营单位身份、本单位职工、无偿供能、能源消费包费制。"] },
   fun entity supplier own free flat =>
     if entity = .established then
       (if supplier = .established then freeSupply.expected own free else .undetermined, flat)
     else (.undetermined, .undetermined)⟩

theorem energy_supply_elements (o f : FactStatus) :
    freeSupply.expected o f =
      if o = .negated ∨ f = .negated then .negated
      else if o = .established ∧ f = .established then .established else .undetermined := by
  cases o <;> cases f <;> decide

theorem energy_supply_two_bans (e s o f p : FactStatus) :
    prohibitedPractices.expected e s o f p =
      (if e = .established ∧ s = .established then freeSupply.expected o f else .undetermined,
       if e = .established then p else .undetermined) := by
  cases e <;> cases s <;> rfl

theorem energy_flat_fee_alone (s o f : FactStatus) (h : s ≠ .established) :
    prohibitedPractices.expected .established s o f .established =
      (.undetermined, .established) := by
  cases s <;> first | contradiction | rfl

example : prohibitedPractices.expected .negated .established .established .established
    .established = (.undetermined, .undetermined) := rfl

/-- 第30条点名的主要耗能行业。未匹配明列名称时另查行业性质。 -/
@[legal_model, legal_non_action] inductive Industry where
  | power | steel | nonferrous | materials | petroleumProcessing | chemicals | coal
  deriving DecidableEq

@[legal_model] def industries : LegalModel (List Industry) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 30 "1"
       "电力、钢铁、有色金属、建材、石油加工、化工、煤炭等主要耗能行业"
     methods := [.literal]
     conclusion := "等字前七类明列，不穷尽主要耗能行业。"
     scopeNote := "不自行划定其他行业的能耗门槛。" },
   [.power, .steel, .nonferrous, .materials, .petroleumProcessing, .chemicals, .coal]⟩

@[legal_model] def industryTerms : LegalModel.EnumerationMapping industries :=
  { entries := [("电力", [.power]), ("钢铁", [.steel]), ("有色金属", [.nonferrous]),
                ("建材", [.materials]), ("石油加工", [.petroleumProcessing]),
                ("化工", [.chemicals]), ("煤炭", [.coal])] }

@[legal_model] def policyParent : LegalModel (List OrgId) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 30 "1"
       "国务院管理节能工作的部门会同国务院有关部门制定电力、钢铁、有色金属、建材、石油加工、化工、煤炭等主要耗能行业的节能技术政策"
     methods := [.literal]
     conclusion := "牵头与会同部门均隶属国务院。"
     scopeNote := "不把制定主体改成国务院本身。" },
   [stateCouncilOrgId]⟩

@[legal_model] def policyParentTerm : LegalModel.EnumerationMapping policyParent :=
  { entries := [("国务院", [stateCouncilOrgId])] }

@[legal_model, legal_organization_use] def policyParentRef : OrganizationReferences policyParentTerm :=
  ⟨fun o => some (.organization o)⟩

/-- 名称匹配与独立行业认定分开。无匹配不代表已核定在范围外。 -/
@[legal_model] def industryScope : LegalModel (Option Industry → FactStatus → FactStatus) :=
  ⟨{ source := industries.reading.source
     methods := [.literal]
     conclusion := "明列本身可确立范围。无明列匹配时依据主要耗能行业认定。"
     assumptions := ["明列与独立认定相矛盾时要求复核。"]
     scopeNote := "仅查技术政策的行业范围。"
     externalFacts := ["已核实的明列匹配，未匹配或不明用空值。另查是否属主要耗能行业。"] },
   fun named major => match named with
     | none => major
     | some i => if i ∈ industries.expected then
         if major = .negated then .undetermined else .established
       else major⟩

/-- 在已确认的权限和行业范围内查制定程序。 -/
@[legal_model] def technologyPolicy : LegalModel
    (OrgId → FactStatus → Option Industry → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := policyParent.reading.source
     methods := [.literal]
     conclusion := "国务院管理节能工作的部门须会同国务院有关部门制定相关行业节能技术政策。"
     scopeNote := "会同指共同参与制定过程，不推定已完成。未核推动企业技术改造的工作。"
     externalFacts := ["所属机关、节能管理职责、行业匹配与认定、该政策已制定、会同国务院有关部门。"] },
   fun parent lead named major made joint =>
     if parent ∈ policyParent.expected ∧ lead = .established ∧
         industryScope.expected named major = .established
     then made.and joint else .undetermined⟩

theorem energy_industry_named (i : Industry) (m : FactStatus) :
    industryScope.expected (some i) m =
      if m = .negated then .undetermined else .established := by
  cases i <;> cases m <;> decide

theorem energy_industry_open (m a j : FactStatus) :
    industryScope.expected none m = m ∧
    technologyPolicy.expected stateCouncilOrgId .established none m a j =
      if m = .established then a.and j else .undetermined := by
  cases m <;> exact ⟨rfl, rfl⟩

theorem energy_policy_procedure (p : OrgId) (l : FactStatus) (i : Option Industry)
    (m a j : FactStatus) :
    technologyPolicy.expected p l i m a j =
      if p ≠ stateCouncilOrgId ∨ l ≠ .established ∨ industryScope.expected i m ≠ .established
      then .undetermined
      else if a = .negated ∨ j = .negated then .negated
      else if a = .established ∧ j = .established then .established else .undetermined := by
  have hp : p ∈ policyParent.expected ↔ p = stateCouncilOrgId := List.mem_singleton
  simp only [technologyPolicy, hp]
  by_cases h : p = stateCouncilOrgId
  · subst p
    cases l <;> cases industryScope.expected i m <;> cases a <;> cases j <;> decide
  · simp [h]

theorem energy_policy_joint_required (i : Industry) (j : FactStatus) :
    technologyPolicy.expected stateCouncilOrgId .established (some i) .undetermined .established j =
      j := by
  cases i <;> cases j <;> rfl

/-- 第33条的机组种类。不要求事实分类互斥。 -/
@[legal_model, legal_non_action] inductive GeneratorKind where
  | coalPower | oilPower | coalCogeneration
  deriving DecidableEq

@[legal_model] def generators : LegalModel (List GeneratorKind) :=
  ⟨{ source := .inEdition ⟨"cn_07_011", "2018-10-26"⟩ 33 "1"
       "禁止新建不符合国家规定的燃煤发电机组、燃油发电机组和燃煤热电机组。"
     methods := [.literal]
     conclusion := "三类均受新建及不符合国家规定的限定。"
     scopeNote := "只列本条明示对象。" },
   [.coalPower, .oilPower, .coalCogeneration]⟩

@[legal_model] def generatorTerms : LegalModel.EnumerationMapping generators :=
  { entries := [("燃煤发电机组", [.coalPower]), ("燃油发电机组", [.oilPower]),
                ("燃煤热电机组", [.coalCogeneration])] }

/-- 同一台机组命中任一类即足够，另两类可未知。 -/
@[legal_model] def listedGenerator : LegalModel ((GeneratorKind → FactStatus) → FactStatus) :=
  ⟨{ source := generators.reading.source
     methods := [.literal]
     conclusion := "列举各自足以满足机组种类要件。"
     scopeNote := "尚未判断建设性质或合规性。"
     externalFacts := ["同一机组的三项分类事实。"] },
   fun kinds => generators.expected.foldr (fun k acc => (kinds k).or acc) .negated⟩

@[legal_model] def newUnitBan : LegalModel
    ((GeneratorKind → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := generators.reading.source
     methods := [.literal]
     conclusion := "新建、属于明列机组、不符合国家规定三者齐备才命中禁令。"
     scopeNote := "未命中不构成建设许可。"
     externalFacts := ["机组分类、是否新建、是否符合国家规定。"] },
   fun kinds newBuild compliant => (listedGenerator.expected kinds).and (newBuild.and compliant.not)⟩

theorem energy_generator_scope (k : GeneratorKind → FactStatus) :
    listedGenerator.expected k =
      if k .coalPower = .established ∨ k .oilPower = .established ∨
          k .coalCogeneration = .established then .established
      else if k .coalPower = .negated ∧ k .oilPower = .negated ∧
          k .coalCogeneration = .negated then .negated else .undetermined := by
  change (k .coalPower).or ((k .oilPower).or ((k .coalCogeneration).or .negated)) = _
  cases k .coalPower <;> cases k .oilPower <;> cases k .coalCogeneration <;> decide

theorem energy_generator_ban (k : GeneratorKind → FactStatus) (n c : FactStatus) :
    newUnitBan.expected k n c =
      if listedGenerator.expected k = .negated ∨ n = .negated ∨ c = .established then .negated
      else if listedGenerator.expected k = .established ∧ n = .established ∧ c = .negated
        then .established else .undetermined := by
  change (listedGenerator.expected k).and (n.and c.not) = _
  cases listedGenerator.expected k <;> cases n <;> cases c <;> decide

theorem energy_generator_oil (k : GeneratorKind → FactStatus) (h : k .oilPower = .established)
    (c : FactStatus) :
    newUnitBan.expected k .established c = c.not ∧
    newUnitBan.expected k .negated c = .negated := by
  rw [energy_generator_ban, energy_generator_ban, energy_generator_scope, h]
  cases c <;> simp <;> rfl

example : policyParentRef.referent stateCouncilOrgId = some (.organization stateCouncilOrgId) := rfl

-- 按条文顺序固定主引和每条辅引。
example :
    let positions := fun (r : Interpretation.Reading LawSource.SourceText) =>
      (r.source :: r.supporting.map (·.source)).map fun s =>
        (s.provision.article, s.provision.paragraph)
    [instruments.reading, execution.reading, recipients.reading, incentives.reading,
     subjects.reading, regularInstruction.reading, freeSupply.reading, prohibitedPractices.reading,
     industries.reading, policyParent.reading, industryScope.reading, technologyPolicy.reading,
     generators.reading, listedGenerator.reading, newUnitBan.reading].map positions =
      [[(24,"1")], [(24,"1")], [(25,"1")], [(25,"1")], [(26,"1")], [(26,"1")],
       [(28,"1")], [(28,"1"),(28,"1")], [(30,"1")], [(30,"1")], [(30,"1")], [(30,"1")],
       [(33,"1")], [(33,"1")], [(33,"1")]] := rfl

end CnLaw.Semantics.EnergyUse.PlanningAndPractice
