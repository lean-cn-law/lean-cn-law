import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》干旱半干旱地区原生荒漠保护

《中华人民共和国生态环境法典》（`cn_07_001`，2026-08-15 施行）第754–758条。
原文核对来源：全国法律骨架与 `lexifina/china-law@8cfb75cfc5` 镜像逐条文本。

## 建模范围

- **第754条**：干旱、半干旱地区自然形成的沙漠、砾漠、岩漠等原生荒漠及其生物群落的保护范围；
  “等原生荒漠”为开放列举，其他类型保留外部核定。
- **第755条**：国务院林业草原主管部门、国务院其他有关部门和有关地方人民政府的职责分配，
  其他部门以各自职责范围为限，地方人民政府以本行政区域为限。
- **第756条**：县级以上人民政府及其有关部门编制生态保护相关规划时，规划荒漠生态系统保护利用
  结构和布局的义务触发条件；“科学规划”“实际需要”保留外部核定。
- **第757条**：地方人民政府及其有关部门预防和控制人为活动对原生植被、土壤、水、野生动物及其
  栖息地的扰动，加强地表结皮保育，及时制止导致土地荒漠化的行为并治理的职责。
  人为扰动与“导致土地荒漠化”分开判断；本条不直接为私人主体设定禁止或处罚。
- **第758条**：国家对生态区位重要的原生荒漠实施封禁保护、促进荒漠植被自然修复并综合采用
  生物措施和工程措施的义务触发条件；“封禁保护”的具体范围和措施内容保留外部核定，
  不从本条直接推定私人活动违法或绝对禁止。

各项事实区分肯定、否定与待核；事实或条文不足时保持 `undetermined`，不推定义务成立，
也不推定违法。本模块不重复防沙治沙专题，不对已废止单行法作形式化。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.DesertEcosystemProtection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取真值表，供条件证明复用"]
private theorem either (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-! ## 第754条：原生荒漠保护范围 -/

@[legal_source] def art754 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 754, "1"⟩
  quotation := "国家加强干旱、半干旱地区自然形成的沙漠、砾漠、岩漠等原生荒漠及其生物群落的保护，坚持保护优先、统一规划、因地制宜，建立荒漠生态系统保护制度，发挥荒漠生态系统防风固沙、调节气候、调控水文、保育土壤、维护生物多样性等多种功能。"

/-- 第754条明列的沙漠、砾漠、岩漠三类原生荒漠。 -/
@[legal_model, legal_non_action] inductive NativeDesertType where
  | desert | gravel | rock
  deriving DecidableEq, Repr

@[legal_model] def nativeDesertTypes : LegalModel (List NativeDesertType) :=
  ⟨{ source := art754
     methods := [.literal]
     conclusion := "第754条明列沙漠、砾漠、岩漠三类原生荒漠。"
     scopeNote := "“等原生荒漠”为开放列举，未列入类型须外部核定，不自动排除。" },
   [.desert, .gravel, .rock]⟩

@[legal_model] def nativeDesertTypeTerms : LegalModel.EnumerationMapping nativeDesertTypes :=
  { entries := [("沙漠", [.desert]), ("砾漠", [.gravel]), ("岩漠", [.rock])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 判断保护对象是否落入第754条原生荒漠范围。`other` 表达“等原生荒漠”中未列明的类型。 -/
@[legal_model] def art754Scope :
    LegalModel (FactStatus → FactStatus → (NativeDesertType → FactStatus) → FactStatus →
      FactStatus) :=
  ⟨{ source := art754
     methods := [.literal]
     conclusion := "保护对象须位于干旱或半干旱地区、自然形成，并属于所列沙漠、砾漠、岩漠或经核定的其他原生荒漠。"
     scopeNote := "“等原生荒漠”为开放列举，其他类型保留外部核定；不把人工形成的沙化土地纳入本条范围。"
     externalFacts := ["所在地区是否干旱或半干旱、是否自然形成、各类型及其他原生荒漠类型是否成立。"] },
   fun arid natural types other =>
     arid.and (natural.and
       (((nativeDesertTypes.expected.map types).foldr FactStatus.or .negated).or other))⟩

theorem art754_scope_iff (arid natural : FactStatus)
    (types : NativeDesertType → FactStatus) (other : FactStatus) :
    art754Scope.expected arid natural types other = .established ↔
      arid = .established ∧ natural = .established ∧
        ((types .desert = .established ∨ types .gravel = .established ∨
          types .rock = .established) ∨ other = .established) := by
  simp [art754Scope, nativeDesertTypes, FactStatus.and_eq_established_iff, either]

/-- 三类明列原生荒漠均不成立时，范围状态与开放类型“等”的核定状态一致。 -/
theorem art754_open_extension (other : FactStatus) :
    art754Scope.expected .established .established (fun _ => .negated) other = other := by
  cases other <;> rfl

/-! ## 第755条：荒漠生态系统保护职责分配 -/

@[legal_source] def art755p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 755, "1"⟩
  quotation := "国务院林业草原主管部门负责荒漠生态系统保护工作。"

@[legal_source] def art755p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 755, "2"⟩
  quotation := "国务院自然资源、生态环境、水行政、农业农村、气象等有关部门在各自职责范围内共同做好荒漠生态系统保护工作。"

@[legal_source] def art755p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 755, "3"⟩
  quotation := "有关地方人民政府组织林业草原和其他有关部门共同做好本行政区域荒漠生态系统保护工作。"

/-- 第755条区分的三类保护职责主体。 -/
@[legal_model, legal_non_action] inductive DesertProtectionBody where
  | nationalForestry
  | otherStateCouncilDepartment
  | localGovernment
  deriving DecidableEq, Repr

@[legal_model] def desertProtectionBodies : LegalModel (List DesertProtectionBody) :=
  ⟨{ source := art755p1
     supporting :=
       [⟨art755p2, .relatedProvision, "国务院其他有关部门在各自职责范围内共同做好保护工作。"⟩,
        ⟨art755p3, .relatedProvision, "有关地方人民政府组织林业草原和其他有关部门共同做好本行政区域保护工作。"⟩]
     methods := [.literal, .systematic]
     conclusion := "第755条区分国务院林业草原主管部门、国务院其他有关部门与有关地方人民政府三类主体。"
     scopeNote := "国务院其他有关部门的“等”为开放列举，具体部门及职责由外部核定；地方人民政府组织林业草原和其他有关部门。" },
   [.nationalForestry, .otherStateCouncilDepartment, .localGovernment]⟩

@[legal_model] def desertProtectionBodyTerms :
    LegalModel.EnumerationMapping desertProtectionBodies :=
  { entries :=
      [("国务院林业草原主管部门", [.nationalForestry]),
       ("国务院自然资源、生态环境、水行政、农业农村、气象等有关部门", [.otherStateCouncilDepartment]),
       ("有关地方人民政府", [.localGovernment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按主体类型和事项范围判断荒漠生态系统保护职责是否成立。 -/
@[legal_model] def art755Responsibility :
    LegalModel (DesertProtectionBody → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art755p1
     supporting :=
       [⟨art755p2, .relatedProvision, "国务院其他有关部门以各自职责范围为限共同做好保护工作。"⟩,
        ⟨art755p3, .relatedProvision, "有关地方人民政府以本行政区域为限组织有关部门共同做好保护工作。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国务院林业草原主管部门对荒漠生态系统保护负主责；其他国务院有关部门以各自职责范围为限；有关地方人民政府以本行政区域为限组织有关部门。"
     scopeNote := "仅分配荒漠生态系统保护职责，不把职责分配当作对私人主体的直接禁止或处罚授权；机关具体职责和区域范围须外部核定。"
     externalFacts := ["事项是否属于荒漠生态系统保护、有关部门法定职责范围、地方人民政府行政区域范围。"] },
   fun body matter ownDuties region =>
     match body with
     | .nationalForestry => matter
     | .otherStateCouncilDepartment => matter.and ownDuties
     | .localGovernment => matter.and region⟩

theorem art755_responsibility_iff (matter ownDuties region : FactStatus) :
    (art755Responsibility.expected .nationalForestry matter ownDuties region = .established ↔
      matter = .established) ∧
    (art755Responsibility.expected .otherStateCouncilDepartment matter ownDuties region = .established ↔
      matter = .established ∧ ownDuties = .established) ∧
    (art755Responsibility.expected .localGovernment matter ownDuties region = .established ↔
      matter = .established ∧ region = .established) := by
  simp [art755Responsibility, FactStatus.and_eq_established_iff]

/-! ## 第756条：生态保护相关规划中的荒漠保护要求 -/

/-- 判断规划义务是否触发：编制主体为县级以上人民政府或其有关部门，且正在编制生态保护相关规划。 -/
@[legal_model] def art756PlanningDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 756, "1"⟩,
        "县级以上人民政府及其有关部门根据实际需要编制生态保护相关规划时，应当科学规划荒漠生态系统保护利用的结构和布局，稳固和提升荒漠生态系统的功能。"⟩
     methods := [.literal]
     conclusion := "县级以上人民政府及其有关部门编制生态保护相关规划时，应当科学规划荒漠生态系统保护利用的结构和布局并稳固提升功能。"
     scopeNote := "仅判断本条规划义务是否触发；“科学规划”“实际需要”与功能提升程度保留外部核定，不把私人主体纳入本条义务主体。"
     externalFacts := ["编制主体是否属于县级以上人民政府或其有关部门、是否正在编制生态保护相关规划、实际需要及规划内容是否科学。"] },
   fun qualifying preparing => qualifying.and preparing⟩

theorem art756_planning_duty_iff (qualifying preparing : FactStatus) :
    art756PlanningDuty.expected qualifying preparing = .established ↔
      qualifying = .established ∧ preparing = .established :=
  FactStatus.and_eq_established_iff qualifying preparing

/-! ## 第757条：原生荒漠保护制度与地方人民政府及其有关部门职责 -/

@[legal_source] def art757 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 757, "1"⟩
  quotation := "国家建立健全原生荒漠保护制度。地方人民政府及其有关部门应当采取措施，预防和控制人为活动对原生荒漠中原生植被、土壤、水、野生动物及其栖息地的扰动，加强地表结皮的保育，及时制止导致土地荒漠化的行为，并采取有效措施进行治理。"

/-- 第757条明列的五类受人为扰动对象。地表结皮保育另列。 -/
@[legal_model, legal_non_action] inductive DisturbanceObject where
  | nativeVegetation | soil | water | wildlife | habitat
  deriving DecidableEq, Repr

@[legal_model] def disturbanceObjects : LegalModel (List DisturbanceObject) :=
  ⟨{ source := art757
     methods := [.literal]
     conclusion := "第757条明列原生植被、土壤、水、野生动物及其栖息地五类受扰动对象。"
     scopeNote := "仅限本条明列对象；地表结皮保育另列，不并入五类扰动对象。" },
   [.nativeVegetation, .soil, .water, .wildlife, .habitat]⟩

@[legal_model] def disturbanceObjectTerms : LegalModel.EnumerationMapping disturbanceObjects :=
  { entries :=
      [("原生植被", [.nativeVegetation]), ("土壤", [.soil]), ("水", [.water]),
       ("野生动物", [.wildlife]), ("栖息地", [.habitat])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 依次输出预防和控制人为扰动、地表结皮保育、及时制止导致土地荒漠化行为、治理四项职责。 -/
@[legal_model] def art757Duties :
    LegalModel (FactStatus → FactStatus → (DisturbanceObject → FactStatus) → FactStatus →
      FactStatus × FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art757
     supporting := [⟨art754, .relatedProvision, "原生荒漠及其生物群落的范围依第754条核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "地方人民政府及其有关部门对原生荒漠负预防和控制人为扰动、加强地表结皮保育、及时制止导致土地荒漠化行为并治理的职责；预防和控制不要求实际损害已经发生。"
     scopeNote := "仅核第757条地方政府及其有关部门职责，不直接对私人主体设定禁止或处罚；扰动与“导致土地荒漠化”分开判断，后者须外部核定。"
     externalFacts := ["主体是否地方人民政府或其有关部门、原生荒漠范围、人为活动对各对象的扰动或风险、行为是否导致土地荒漠化、地表结皮状况。"] },
   fun responsible native exposure desertification =>
     let base := responsible.and native
     let anyExposure := (disturbanceObjects.expected.map exposure).foldr FactStatus.or .negated
     (base.and anyExposure, base, base.and desertification, base.and desertification)⟩

theorem art757_duties_iff (responsible native : FactStatus)
    (exposure : DisturbanceObject → FactStatus) (desertification : FactStatus) :
    ((art757Duties.expected responsible native exposure desertification).1 = .established ↔
      responsible = .established ∧ native = .established ∧
        (exposure .nativeVegetation = .established ∨ exposure .soil = .established ∨
          exposure .water = .established ∨ exposure .wildlife = .established ∨
          exposure .habitat = .established)) ∧
    ((art757Duties.expected responsible native exposure desertification).2.1 = .established ↔
      responsible = .established ∧ native = .established) ∧
    ((art757Duties.expected responsible native exposure desertification).2.2.1 = .established ↔
      responsible = .established ∧ native = .established ∧ desertification = .established) ∧
    ((art757Duties.expected responsible native exposure desertification).2.2.2 = .established ↔
      responsible = .established ∧ native = .established ∧ desertification = .established) := by
  simp [art757Duties, disturbanceObjects, FactStatus.and_eq_established_iff, either, and_assoc]

/-- 只有人为扰动或扰动风险、尚未确认导致土地荒漠化时，预防控制和结皮保育职责可成立，
但制止和治理职责不成立。 -/
theorem art757_disturbance_without_desertification
    (exposure : DisturbanceObject → FactStatus) :
    (art757Duties.expected .established .established exposure .negated).2.2.1 = .negated ∧
    (art757Duties.expected .established .established exposure .negated).2.2.2 = .negated ∧
    ((exposure .nativeVegetation = .established ∨ exposure .soil = .established ∨
      exposure .water = .established ∨ exposure .wildlife = .established ∨
      exposure .habitat = .established) →
      (art757Duties.expected .established .established exposure .negated).1 = .established) := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  rw [(art757_duties_iff .established .established exposure .negated).1]
  exact ⟨rfl, rfl, h⟩

/-- 主体不属于地方人民政府或其有关部门时，第757条四项职责均不成立；
本条不直接对私人主体产生禁止或职责。 -/
theorem art757_nonlocal_not_bound (native : FactStatus)
    (exposure : DisturbanceObject → FactStatus) (desertification : FactStatus) :
    art757Duties.expected .negated native exposure desertification =
      (.negated, .negated, .negated, .negated) := by
  rfl

/-! ## 第758条：生态区位重要原生荒漠的封禁保护 -/

/-- 依次输出封禁保护、促进荒漠植被自然修复、综合采用生物和工程措施提高稳定性三项国家职责。 -/
@[legal_model] def art758Duties :
    LegalModel (FactStatus → FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 758, "1"⟩,
        "国家对生态区位重要的原生荒漠实施封禁保护，促进荒漠植被自然修复，综合采用生物措施和工程措施提高荒漠生态系统稳定性。"⟩
     supporting := [⟨art754, .relatedProvision, "原生荒漠范围依第754条核定。"⟩]
     methods := [.literal, .systematic]
     conclusion := "国家对生态区位重要的原生荒漠实施封禁保护、促进荒漠植被自然修复，并综合采用生物措施和工程措施提高荒漠生态系统稳定性；三项职责均以原生荒漠且生态区位重要为前提。"
     scopeNote := "仅判断国家对特定原生荒漠的封禁保护及修复措施职责是否触发；“生态区位重要”“封禁保护”具体范围和措施内容保留外部核定，不凭本条直接推定私人活动违法或绝对禁止。"
     externalFacts := ["是否属于原生荒漠、是否生态区位重要、封禁保护具体范围与措施、生物和工程措施实施情况。"] },
   fun native important =>
     let trigger := native.and important
     (trigger, trigger, trigger)⟩

theorem art758_duties_iff (native important : FactStatus) :
    ((art758Duties.expected native important).1 = .established ↔
      native = .established ∧ important = .established) ∧
    ((art758Duties.expected native important).2.1 = .established ↔
      native = .established ∧ important = .established) ∧
    ((art758Duties.expected native important).2.2 = .established ↔
      native = .established ∧ important = .established) ∧
    (important = .undetermined →
      (art758Duties.expected .established important).1 = .undetermined) ∧
    (native = .negated →
      art758Duties.expected native .established = (.negated, .negated, .negated)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [art758Duties, FactStatus.and_eq_established_iff]
  · simp [art758Duties, FactStatus.and_eq_established_iff]
  · simp [art758Duties, FactStatus.and_eq_established_iff]
  · intro h
    rw [h]
    rfl
  · intro h
    rw [h]
    rfl

-- 对照分片登记，防止相邻条款误引。顺序为范围、职责、规划、扰动对象、职责组合、封禁保护。
example :
    [art754Scope.reading.source, art755Responsibility.reading.source,
     art756PlanningDuty.reading.source, disturbanceObjects.reading.source,
     art757Duties.reading.source, art758Duties.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(754, "1"), (755, "1"), (756, "1"), (757, "1"), (757, "1"), (758, "1")] := by
  decide

-- 锁定第755条三个款的独立引文位置，防止支持法源条号漂移。
example :
    [art754, art755p1, art755p2, art755p3, art757].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(754, "1"), (755, "1"), (755, "2"), (755, "3"), (757, "1")] := by
  decide

example : art754Scope.expected .established .established
    (fun t => if t = .gravel then .established else .negated) .undetermined =
    (.established) := by decide

example : art757Duties.expected .established .established
    (fun o => if o = .soil then .established else .negated) .negated =
    (.established, .established, .negated, .negated) := by decide

example : art758Duties.expected .established .undetermined =
    (.undetermined, .undetermined, .undetermined) := by decide

end CnLaw.Semantics.Ecology.EcologicalCode.DesertEcosystemProtection
