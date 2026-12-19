import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 生态环境监测核心规则（第76–79条）

## 法源与版本
- 官方法名：《中华人民共和国生态环境法典》，法律编号 `cn_07_001`，2026-08-15 施行版本。
- 原文核对：全部引文逐字取自本地固定镜像 `_verify_new/src/0076.md` 至 `0079.md`
  （上溯 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`），并与
  全国骨架 `CnLawNational/N/Ecology/S001/Part001.lean` 的条、款、项记录交叉核对。
- 本模块不处理第80条的数据弄虚作假、设施干扰禁令，也不处理第102、106、107条。

## 阅读导航与已建模条款
1. **第76条第1款（国家监测制度）**：国家建立健全生态环境监测制度，属于国家公共制度建设
   职责。模型只判断国家主体与制度建设状态，不将本款转换为对私人主体的禁止或义务。
2. **第76条第2款（国务院生态环境主管部门监测职责）**：国务院生态环境主管部门会同有关
   部门制定监测规范、构建监测网络、统一规划国家生态环境质量监测站点的设置、推进综合
   监测、协同监测和常态化监测、建立健全监测数据共享机制并加强对监测工作的管理。模型
   以主管部门为公权力主体，将其余任务逐项取证；“会同有关部门”作为本款任务之一核验。
3. **第76条第3款（有关部门职责）**：生态环境等有关部门在各自职责范围内做好生态环境监测
   相关工作。模型要求主体属于有关部门且处于其法定职责范围内，职责范围外或非有关部门
   不触发本款职责；“等有关部门”保持开放，不作封闭列举。
4. **第77条第1款（监测站点设置合规）**：各类生态环境监测站点的设置应当符合法律法规规定
   和有关监测规范的要求。模型只核设置行为存在时的合规要求，不将所有站点设置本身规定为
   禁止，也不预先限定设置主体是公权力机关还是其他主体。
5. **第77条第2款（监测活动使用合规设施、设备并遵守规范）**：生态环境监测应当使用符合
   法律、行政法规规定和国家标准的监测设施、设备，遵守有关监测规范。模型将设施设备合规
   与遵守监测规范分别取证。
6. **第77条第3款（不合规监测设施、设备禁令）**：禁止生产、进口、销售或者使用不符合
   法律、行政法规规定和国家标准的监测设施、设备。模型覆盖四类行为，并证明合规设备与
   非监测设施、设备不落入本款禁止；本款同时是私人主体行为禁令的直接法源。
7. **第78条第1款（监测数据质量管理制度）**：生态环境监测机构、实行排污许可管理和其他
   负有法定监测义务的企业事业单位应当依法建立健全监测数据质量管理制度。模型区分三类
   主体范围，并证明三类之外的一般企业事业单位不因本款承担该项义务。
8. **第78条第2款（监测机构、企业事业单位及其负责人的数据质量责任）**：前款规定的监测
   机构和企业事业单位及其负责人应当对监测数据的真实性、准确性和完整性负责。模型将
   单位责任与负责人责任分别判断，负责人责任以所在单位属于前款主体范围为条件。
9. **第79条（监测机构能力条件与备案）**：生态环境监测机构应当具备相应的设施、设备、
   技术人员、技术能力和管理能力，并依法报有关部门备案。模型分别核验五项能力条件与备案
   义务，非生态环境监测机构不因本条承担该项义务。

## 共用计算口径与边界
- 事实判断统一使用三值 `FactStatus`：`.established` 已查明成立、`.negated` 已查明不成立、
  `.undetermined` 未核定。未知事实既不推定为成立，也不推定为不成立。
- 义务违反与禁止违反模型的 `.established` 表示违反成立或禁止条件被触发，不表示行为合法；
  公共职责模型的 `.established` 表示公共职责未履行状态，不直接转换为私人义务。
- 私人法无禁止皆可为：本模块仅在制定法明确禁止或设定义务的范围内认定违反，不对合规
  设备的生产、进口、销售、使用，或以不落入前款主体范围的一般企业、非监测机构主体，
  创设额外义务；同时明确国家监测制度建设与部门监测职责属于公权力职责。
- 开放概念与转致内容由外部核定，包括“陆海统筹、天地一体、上下协同、信息共享”“综合
  监测、协同监测、常态化监测”“相应的”“依法”“有关部门”“等有关部门”“建立健全”以及
  各技术标准、监测规范的具体内容；模型不自行设定数值阈值或名单。
- 第77条第2、3款“不符合法律、行政法规规定和国家标准”的语法管界存在两种合法读法：
  任一要求不符合即构成不符合，或须同时不符合两项要求。本模块在现行工作规则中按“任一
  不符合”读法表达，同时将两种读法作为 `unverified` 候选并列并证明分歧，不认定已有权威
  解释或立法缺陷，最终适用读法留待法学复核。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.EnvMonitoring

open CnLaw CnLaw.Organization

/-! ## 三值逻辑证明化简引理（不设定法律要件） -/

@[legal_auxiliary "三值逻辑析取成立的等价式，与具体法条及事实内容无关"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定为成立的等价式，与具体法条及事实内容无关"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取为否定的等价式，与具体法条及事实内容无关"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑右合取项为否定时合取为否定，与具体法条及事实内容无关"]
private theorem and_negated_right (a : FactStatus) :
    a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑左合取项为否定时合取为否定，与具体法条及事实内容无关"]
private theorem negated_and (a : FactStatus) :
    FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值强 Kleene 列表合取为否定当且仅当存在否定项，仅为证明化简"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated
  | [] => by simp [FactStatus.all]
  | x :: xs => by
      simp only [FactStatus.all, and_eq_negated_iff]
      constructor
      · intro h
        rcases h with hx | hxs
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨y, hy, hyneg⟩ := (all_eq_negated_iff xs).mp hxs
          exact ⟨y, by simp [hy], hyneg⟩
      · rintro ⟨y, hy, hyneg⟩
        rcases (List.mem_cons.mp hy) with rfl | hmem
        · exact Or.inl hyneg
        · exact Or.inr ((all_eq_negated_iff xs).mpr ⟨y, hmem, hyneg⟩)

@[legal_auxiliary "三值强 Kleene 三项列表合取的否定展开为三项析取，仅为证明化简"]
private theorem three_negated_iff (a b c : FactStatus) :
    (∃ x, x ∈ [a, b, c] ∧ x = .negated) ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  constructor
  · rintro ⟨x, hx, hneg⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr hneg)
  · rintro (h | h | h)
    · exact ⟨a, by simp, h⟩
    · exact ⟨b, by simp, h⟩
    · exact ⟨c, by simp, h⟩

/-! ## 一、第76条：国家监测制度与公权力监测职责 -/

/-- 第76条第1款事实。`stateSubject` 仅表示国家公共主体是否成立，不代表任何私人主体。 -/
@[legal_model] structure StateMonitoringSystemFacts where
  stateSubject : FactStatus
  systemEstablished : FactStatus
  deriving DecidableEq, Repr

/-- 第76条第1款：国家建立健全生态环境监测制度。输出 `.established` 表示国家主体成立
且制度建设确定未做到；非国家主体不因本款承担职责，本款不构成私人禁止。 -/
@[legal_model] def art76p1MonitoringSystem :
    LegalModel (StateMonitoringSystemFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 76 "1"
        "国家建立健全生态环境监测制度。"
     methods := [.literal, .systematic]
     conclusion := "国家建立健全生态环境监测制度属于国家公共制度建设职责；国家主体成立而未建立健全监测制度时，本款职责未履行成立。"
     scopeNote := "仅核国家层面的生态环境监测制度建设职责；不将本款转换为对生产经营者、监测机构或个人的禁止或义务，不判断制度具体内容、进度或形式。"
     assumptions := ["“国家”作为公共职责主体以外部主体事实状态呈现；非国家主体不因本款承担职责。"]
     externalFacts := ["主体是否为国家；生态环境监测制度是否已建立健全。"] },
   fun f => f.stateSubject.and f.systemEstablished.not⟩

theorem art76p1_breach_iff (f : StateMonitoringSystemFacts) :
    art76p1MonitoringSystem.expected f = .established ↔
      f.stateSubject = .established ∧ f.systemEstablished = .negated := by
  simp [art76p1MonitoringSystem, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 非国家主体不因第76条第1款承担建立健全监测制度的职责，也不因此被设定私人禁止。 -/
theorem art76p1_non_state_no_duty (f : StateMonitoringSystemFacts)
    (h : f.stateSubject = .negated) :
    art76p1MonitoringSystem.expected f = .negated := by
  simp [art76p1MonitoringSystem, h, FactStatus.and]

/-- 第76条第2款事实。主体为国务院生态环境主管部门；“会同有关部门”与制定规范、构建
网络、规划国家生态环境质量监测站点、推进三类监测、建立数据共享机制、加强管理并列
作为本款职责履行要件，具体工作方式由外部核定。 -/
@[legal_model] structure MonitoringNetworkFacts where
  competentDepartment : FactStatus
  jointlyWithRelevantDepartments : FactStatus
  formulatedMonitoringNorms : FactStatus
  builtMonitoringNetwork : FactStatus
  plannedNationalQualitySiteSetting : FactStatus
  advancedComprehensiveMonitoring : FactStatus
  advancedCollaborativeMonitoring : FactStatus
  advancedRoutineMonitoring : FactStatus
  establishedDataSharingMechanism : FactStatus
  strengthenedMonitoringManagement : FactStatus
  deriving DecidableEq, Repr

/-- 第76条第2款：国务院生态环境主管部门的监测规范、网络、站点规划、监测推进、数据共享
与管理职责。主管部门成立且任一职责要件确定未履行时，本款职责违反成立。 -/
@[legal_model] def art76p2MonitoringNetwork :
    LegalModel (MonitoringNetworkFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 76 "2"
        "国务院生态环境主管部门会同有关部门制定生态环境监测规范，构建陆海统筹、天地一体、上下协同、信息共享的生态环境监测网络，统一规划国家生态环境质量监测站点的设置，推进综合监测、协同监测和常态化监测，建立健全监测数据共享机制，加强对生态环境监测的管理。"
     methods := [.literal, .systematic]
     conclusion := "国务院生态环境主管部门应当会同有关部门完成第76条第2款所列监测规范制定、监测网络构建、国家生态环境质量监测站点设置统一规划、综合监测协同监测常态化监测推进、监测数据共享机制建立健全以及监测管理加强等职责；主管部门成立且任一职责要件确定未履行时违反成立。"
     scopeNote := "仅核国务院生态环境主管部门的公权力监测职责；不将本款职责转写为监测机构、企业事业单位或个人的私人义务，不判断监测网络具体技术架构、站点名单、数据共享平台或管理措施。"
     assumptions := ["将“会同有关部门”作为本款职责履行要件之一核验，其具体协同方式、参与部门范围由外部核定。", "“构建陆海统筹、天地一体、上下协同、信息共享的生态环境监测网络”整体作为一项网络建设职责，四项特征的具体标准由外部核定。", "“推进综合监测、协同监测和常态化监测”按三项并列职责分别取证。"]
     externalFacts := ["主体是否为国务院生态环境主管部门；是否会同有关部门开展工作；是否制定生态环境监测规范；是否构建所要求的监测网络；是否统一规划国家生态环境质量监测站点的设置；是否推进综合监测、协同监测和常态化监测；是否建立健全监测数据共享机制；是否加强对生态环境监测的管理。"] },
   fun f =>
     f.competentDepartment.and
       (FactStatus.all [
         f.jointlyWithRelevantDepartments,
         f.formulatedMonitoringNorms,
         f.builtMonitoringNetwork,
         f.plannedNationalQualitySiteSetting,
         f.advancedComprehensiveMonitoring,
         f.advancedCollaborativeMonitoring,
         f.advancedRoutineMonitoring,
         f.establishedDataSharingMechanism,
         f.strengthenedMonitoringManagement]).not⟩

theorem art76p2_breach_iff (f : MonitoringNetworkFacts) :
    art76p2MonitoringNetwork.expected f = .established ↔
      f.competentDepartment = .established ∧
        (f.jointlyWithRelevantDepartments = .negated ∨
         f.formulatedMonitoringNorms = .negated ∨
         f.builtMonitoringNetwork = .negated ∨
         f.plannedNationalQualitySiteSetting = .negated ∨
         f.advancedComprehensiveMonitoring = .negated ∨
         f.advancedCollaborativeMonitoring = .negated ∨
         f.advancedRoutineMonitoring = .negated ∨
         f.establishedDataSharingMechanism = .negated ∨
         f.strengthenedMonitoringManagement = .negated) := by
  simp only [art76p2MonitoringNetwork, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff]
  constructor
  · rintro ⟨hd, x, hx, hneg⟩
    refine ⟨hd, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr (Or.inl hneg))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hneg)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg)))))))
  · rintro ⟨hd, h | h | h | h | h | h | h | h | h⟩
    · exact ⟨hd, f.jointlyWithRelevantDepartments, by simp, h⟩
    · exact ⟨hd, f.formulatedMonitoringNorms, by simp, h⟩
    · exact ⟨hd, f.builtMonitoringNetwork, by simp, h⟩
    · exact ⟨hd, f.plannedNationalQualitySiteSetting, by simp, h⟩
    · exact ⟨hd, f.advancedComprehensiveMonitoring, by simp, h⟩
    · exact ⟨hd, f.advancedCollaborativeMonitoring, by simp, h⟩
    · exact ⟨hd, f.advancedRoutineMonitoring, by simp, h⟩
    · exact ⟨hd, f.establishedDataSharingMechanism, by simp, h⟩
    · exact ⟨hd, f.strengthenedMonitoringManagement, by simp, h⟩

/-- 非国务院生态环境主管部门不因第76条第2款承担该监测职责。 -/
theorem art76p2_non_department_no_duty (f : MonitoringNetworkFacts)
    (h : f.competentDepartment = .negated) :
    art76p2MonitoringNetwork.expected f = .negated := by
  simp [art76p2MonitoringNetwork, h, FactStatus.and]

/-- 第76条第3款事实。有关部门与职责范围分别取证；“等有关部门”保持开放，不将名单
封闭为仅限明文列举的部门。 -/
@[legal_model] structure DepartmentMonitoringFacts where
  relevantDepartment : FactStatus
  withinStatutoryDuties : FactStatus
  performedRelatedWork : FactStatus
  deriving DecidableEq, Repr

/-- 第76条第3款：有关部门在各自职责范围内做好生态环境监测相关工作。主体属于有关
部门、事项处于其法定职责范围且相关工作确定未做时，本款职责违反成立。 -/
@[legal_model] def art76p3DepartmentMonitoring :
    LegalModel (DepartmentMonitoringFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 76 "3"
        "生态环境、自然资源、住房城乡建设、交通运输、水行政、农业农村、气象、林业草原、疾病预防控制等有关部门，在各自职责范围内做好生态环境监测相关工作。"
     methods := [.literal, .systematic]
     conclusion := "生态环境、自然资源、住房城乡建设、交通运输、水行政、农业农村、气象、林业草原、疾病预防控制等有关部门在各自职责范围内做好生态环境监测相关工作；主体属于有关部门且事项处于法定职责范围，而相关工作确定未做时，职责违反成立。"
     scopeNote := "仅核有关行政部门在各自职责范围内的生态环境监测相关公共职责；不将本款转换为私人义务，不在职责范围外扩张部门职责，也不把“等有关部门”封闭为仅限列举部门。"
     assumptions := ["“等有关部门”为开放列举，具体纳入部门及其职责范围由外部核定。", "“各自职责范围内”作为本款职责触发条件，职责范围外不触发本款职责。"]
     externalFacts := ["主体是否属于第76条第3款所列或“等”所指有关部门；事项是否属于该部门法定职责范围；是否做好相应生态环境监测相关工作。"] },
   fun f =>
     f.relevantDepartment.and
       (f.withinStatutoryDuties.and f.performedRelatedWork.not)⟩

theorem art76p3_breach_iff (f : DepartmentMonitoringFacts) :
    art76p3DepartmentMonitoring.expected f = .established ↔
      f.relevantDepartment = .established ∧
        f.withinStatutoryDuties = .established ∧
        f.performedRelatedWork = .negated := by
  simp [art76p3DepartmentMonitoring, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 非有关部门或超出法定职责范围的事项，不因第76条第3款触发本款职责。 -/
theorem art76p3_out_of_scope_no_duty (f : DepartmentMonitoringFacts)
    (h : f.relevantDepartment = .negated ∨
      f.withinStatutoryDuties = .negated) :
    art76p3DepartmentMonitoring.expected f = .negated := by
  rcases h with h | h
  · simp [art76p3DepartmentMonitoring, h, negated_and]
  · simp [art76p3DepartmentMonitoring, h, negated_and, and_negated_right]

/-! ## 二、第77条：监测站点设置、监测活动设施设备与禁令 -/

/-- 第77条第1款事实。设置行为存在时才核验合规；设置主体类别不预先限定。 -/
@[legal_model] structure SiteSettingFacts where
  siteSetting : FactStatus
  compliesLawsAndRegulations : FactStatus
  compliesMonitoringNorms : FactStatus
  deriving DecidableEq, Repr

/-- 第77条第1款：各类生态环境监测站点的设置应当符合法律法规规定和有关监测规范。
设置行为存在且任一合规要求确定未满足时，义务违反成立；不设置站点本身不触发本款。 -/
@[legal_model] def art77p1SiteSetting :
    LegalModel (SiteSettingFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "1"
        "各类生态环境监测站点的设置应当符合法律法规规定和有关监测规范的要求。"
     methods := [.literal, .systematic]
     conclusion := "各类生态环境监测站点的设置应当符合法律法规规定和有关监测规范的要求；站点设置行为存在且任一项要求确定未满足时，设置合规义务违反成立。"
     scopeNote := "仅核监测站点设置行为的合规义务；不将站点设置本身规定为禁止，不判断站点建设审批、设置主体资格或具体技术标准内容，也不排除公权力机关或其他主体依法设置监测站点。"
     assumptions := ["设置主体未限定为特定公权力机关或私人主体，凡实施本款站点设置行为者均纳入合规判断。", "“各类生态环境监测站点”的具体类型、站点设置是否已实际发生由外部核定。"]
     externalFacts := ["是否存在生态环境监测站点的设置行为；站点设置是否符合法律法规规定；是否符合有关监测规范的要求。"] },
   fun f =>
     f.siteSetting.and
       (FactStatus.all [
         f.compliesLawsAndRegulations,
         f.compliesMonitoringNorms]).not⟩

theorem art77p1_site_breach_iff (f : SiteSettingFacts) :
    art77p1SiteSetting.expected f = .established ↔
      f.siteSetting = .established ∧
        (f.compliesLawsAndRegulations = .negated ∨
         f.compliesMonitoringNorms = .negated) := by
  simp only [art77p1SiteSetting, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff]
  constructor
  · rintro ⟨hs, x, hx, hneg⟩
    refine ⟨hs, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr hneg
  · rintro ⟨hs, h | h⟩
    · exact ⟨hs, f.compliesLawsAndRegulations, by simp, h⟩
    · exact ⟨hs, f.compliesMonitoringNorms, by simp, h⟩

/-- 未实施监测站点设置行为的，不因第77条第1款触发设置合规义务违反。 -/
theorem art77p1_no_site_setting_no_breach (f : SiteSettingFacts)
    (h : f.siteSetting = .negated) :
    art77p1SiteSetting.expected f = .negated := by
  simp [art77p1SiteSetting, h, FactStatus.and]

/-- 第77条第2、3款“法律、行政法规规定和国家标准”合规状态。两项分别取证，供语法
管界候选读法及主模型共用；仅表示合规状态，不包含违法结论。 -/
@[legal_model] structure EquipmentComplianceFacts where
  compliesLawsAndAdministrativeRegulations : FactStatus
  compliesNationalStandards : FactStatus
  deriving DecidableEq, Repr

/-- 第77条第2款事实。`monitoringActivity` 表示存在生态环境监测活动；设施设备合规状态
以 `equipment` 两项分别记录；是否遵守有关监测规范单独取证。 -/
@[legal_model] structure MonitoringConductFacts where
  monitoringActivity : FactStatus
  equipment : EquipmentComplianceFacts
  observesMonitoringNorms : FactStatus
  deriving DecidableEq, Repr

/-- 第77条第2款：生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、
设备，遵守有关监测规范。监测活动存在且任一合规要求确定未满足时，义务违反成立。
现行工作规则按“任一要求不符合即不符合”读法表达；另一读法作为未核候选并列。 -/
@[legal_model] def art77p2MonitoringConduct :
    LegalModel (MonitoringConductFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "2"
        "生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、设备，遵守有关监测规范。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "3"
          "禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的监测设施、设备。",
          .relatedProvision, "第3款就不符合法律、行政法规规定和国家标准的监测设施、设备设置生产、进口、销售、使用禁令，与第2款使用合规设施、设备义务相互衔接。"⟩]
     conclusion := "生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、设备，并遵守有关监测规范；监测活动存在且任一要求确定未满足时，义务违反成立。"
     scopeNote := "仅核第77条第2款监测活动使用设施、设备与遵守监测规范义务；不判断设施设备具体技术参数、监测规范内容、监测数据真实性或行政责任，也不把这些要求扩展为对未从事监测活动主体的私人禁止。"
     assumptions := ["将“符合法律、行政法规规定和国家标准”按“任一要求不符合即构成不符合”的读法表达；另一种“须同时不符合两项要求”的读法作为未核候选并列，见 equipmentStandardReadings。", "监测规范遵守与设施设备合规分别取证，任一确定未满足即构成违反。"]
     externalFacts := ["是否实施生态环境监测活动；监测设施、设备是否符合法律、行政法规规定；是否符合国家标准；是否遵守有关监测规范。"] },
   fun f =>
     f.monitoringActivity.and
       (FactStatus.all [
         f.equipment.compliesLawsAndAdministrativeRegulations,
         f.equipment.compliesNationalStandards,
         f.observesMonitoringNorms]).not⟩

theorem art77p2_monitoring_breach_iff (f : MonitoringConductFacts) :
    art77p2MonitoringConduct.expected f = .established ↔
      f.monitoringActivity = .established ∧
        (f.equipment.compliesLawsAndAdministrativeRegulations = .negated ∨
         f.equipment.compliesNationalStandards = .negated ∨
         f.observesMonitoringNorms = .negated) := by
  simp only [art77p2MonitoringConduct, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff]
  constructor
  · rintro ⟨hm, x, hx, hneg⟩
    refine ⟨hm, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr hneg)
  · rintro ⟨hm, h1 | h2 | h3⟩
    · exact ⟨hm, f.equipment.compliesLawsAndAdministrativeRegulations, by simp, h1⟩
    · exact ⟨hm, f.equipment.compliesNationalStandards, by simp, h2⟩
    · exact ⟨hm, f.observesMonitoringNorms, by simp, h3⟩

/-- 未实施生态环境监测活动的，不因第77条第2款触发监测活动合规义务违反。 -/
theorem art77p2_no_monitoring_no_breach (f : MonitoringConductFacts)
    (h : f.monitoringActivity = .negated) :
    art77p2MonitoringConduct.expected f = .negated := by
  simp [art77p2MonitoringConduct, h, FactStatus.and]

/-- 第77条“不符合法律、行政法规规定和国家标准”两种语法管界候选读法的共同适用域。 -/
@[legal_auxiliary "第77条第2、3款设施设备合规表述两种管界读法的共同适用域，仅指两项合规状态，不含违法结论"]
def EquipmentStandardScope (_ : EquipmentComplianceFacts) : Prop := True

/-- 第77条第2、3款“不符合法律、行政法规规定和国家标准”的两种语法管界候选读法。
二者均标为未核，不主张已有权威解释或立法缺陷。 -/
@[legal_model] def equipmentStandardReadings :
    LegalModel (Interpretation.Candidate EquipmentComplianceFacts ×
      Interpretation.Candidate EquipmentComplianceFacts) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "3"
        "禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的监测设施、设备。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "2"
          "生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、设备，遵守有关监测规范。",
          .relatedProvision, "第2款就监测活动使用设施、设备使用同一合规表述，可与第3款禁令合并观察语法管界。"⟩]
     conclusion := "并列两种未核读法：其一，不符合法律、行政法规规定或国家标准任一即构成不符合；其二，须同时不符合法律、行政法规规定和国家标准才构成不符合。二者仅在仅一项不满足而另一项满足时产生分歧。"
     scopeNote := "仅展示候选读法及其分歧，不采纳为现行规则，不据此认定违法或立法缺陷；适用读法待法学复核。"
     assumptions := ["两项候选状态均为 unverified，均不进入现行规则集。"]
     externalFacts := ["监测设施、设备是否符合法律、行政法规规定；是否符合国家标准。"] },
   ({ id := "equipment-standards-either"
      provisionId := "cn_07_001:77:3"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第77条第3款"
                 scopeNote := "文义上“不符合法律、行政法规规定和国家标准”可理解为不满足任一要求即不符合。" }
      status := .unverified
      applies := EquipmentStandardScope
      holds := fun f =>
        (f.compliesLawsAndAdministrativeRegulations.and
          f.compliesNationalStandards).not = .established },
    { id := "equipment-standards-both"
      provisionId := "cn_07_001:77:3"
      methods := [.literal]
      basis := { kind := .statutoryText, sourceTitle := "生态环境法典第77条第3款"
                 scopeNote := "将“和”理解为须同时不符合法律、行政法规规定与国家标准的设备才落入禁止。" }
      status := .unverified
      applies := EquipmentStandardScope
      holds := fun f =>
        (f.compliesLawsAndAdministrativeRegulations.not.and
          f.compliesNationalStandards.not) = .established })⟩

theorem equipmentStandardReadings_unverified :
    (equipmentStandardReadings.expected.1).isCurrent = false ∧
      (equipmentStandardReadings.expected.2).isCurrent = false := by
  simp [equipmentStandardReadings, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 仅法律、行政法规规定确定不符合而国家标准确定符合时，“任一不符合”读法成立不符合，
“须同时不符合两项”读法不成立；在共同适用域上证明两候选读法分歧。 -/
theorem equipmentStandardReadings_disagree :
    Interpretation.DisagreeOn EquipmentStandardScope
      (equipmentStandardReadings.expected.1).holds
      (equipmentStandardReadings.expected.2).holds := by
  let f : EquipmentComplianceFacts :=
    { compliesLawsAndAdministrativeRegulations := .negated
      compliesNationalStandards := .established }
  refine ⟨f, ?_, Or.inl ⟨?_, ?_⟩⟩
  · simp [EquipmentStandardScope]
  · simp [equipmentStandardReadings, f, FactStatus.and, FactStatus.not]
  · simp [equipmentStandardReadings, f, FactStatus.and, FactStatus.not]

/-- 第77条第3款事实。`monitoringFacilityOrEquipment` 限定对象为监测设施、设备；四类
行为分别取证，只要任一行为成立即落入行为范围；设备合规状态与第77条第2款共用两项
合规事实。 -/
@[legal_model] structure EquipmentProhibitionFacts where
  monitoringFacilityOrEquipment : FactStatus
  producesMonitoringEquipment : FactStatus
  importsMonitoringEquipment : FactStatus
  sellsMonitoringEquipment : FactStatus
  usesMonitoringEquipment : FactStatus
  equipment : EquipmentComplianceFacts
  deriving DecidableEq, Repr

/-- 第77条第3款：禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的
监测设施、设备。对象属于监测设施、设备，实施任一法定行为，且设备不符合法定要求时，
禁止违反成立。现行工作规则按“任一要求不符合即不符合”读法表达。 -/
@[legal_model] def art77p3FacilityProhibition :
    LegalModel (EquipmentProhibitionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "3"
        "禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的监测设施、设备。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 77 "2"
          "生态环境监测应当使用符合法律、行政法规规定和国家标准的监测设施、设备，遵守有关监测规范。",
          .relatedProvision, "第2款对监测活动使用合规设施、设备提出要求，本款进一步对生产、进口、销售、使用不合规监测设施、设备设置禁令。"⟩]
     conclusion := "禁止生产、进口、销售或者使用不符合法律、行政法规规定和国家标准的监测设施、设备；对象为监测设施、设备，实施任一法定行为且设备不符合要求时，禁止违反成立。"
     scopeNote := "仅核第77条第3款针对不合规监测设施、设备的四类行为禁令；不禁止生产、进口、销售、使用合规监测设施、设备，也不将禁令扩张至非监测用途的设施、设备。不判断处罚、货值或具体技术标准。"
     assumptions := ["将“不符合法律、行政法规规定和国家标准”按“任一要求不符合即构成不符合”的读法表达；另一种“须同时不符合两项要求”的读法作为未核候选并列，见 equipmentStandardReadings。", "生产、进口、销售、使用作为四类并列行为，任一行为成立即满足行为要件；同一行为可能同时触发第77条第2款监测活动合规义务。"]
     externalFacts := ["对象是否为生态环境监测设施、设备；是否实施生产、进口、销售或使用行为；设施、设备是否符合法律、行政法规规定；是否符合国家标准。"] },
   fun f =>
     let anyAction :=
       f.producesMonitoringEquipment.or
         (f.importsMonitoringEquipment.or
           (f.sellsMonitoringEquipment.or f.usesMonitoringEquipment))
     let noncompliant :=
       (f.equipment.compliesLawsAndAdministrativeRegulations.and
         f.equipment.compliesNationalStandards).not
     f.monitoringFacilityOrEquipment.and (anyAction.and noncompliant)⟩

theorem art77p3_prohibition_iff (f : EquipmentProhibitionFacts) :
    art77p3FacilityProhibition.expected f = .established ↔
      f.monitoringFacilityOrEquipment = .established ∧
        (f.producesMonitoringEquipment = .established ∨
         f.importsMonitoringEquipment = .established ∨
         f.sellsMonitoringEquipment = .established ∨
         f.usesMonitoringEquipment = .established) ∧
        (f.equipment.compliesLawsAndAdministrativeRegulations = .negated ∨
         f.equipment.compliesNationalStandards = .negated) := by
  simp only [art77p3FacilityProhibition, FactStatus.and_eq_established_iff,
    not_eq_established_iff, and_eq_negated_iff, or_eq_established_iff]

/-- 监测设施、设备同时符合法律、行政法规规定和国家标准的，不因第77条第3款落入禁止；
私人主体生产、进口、销售、使用合规监测设施、设备不受本款禁止。 -/
theorem art77p3_compliant_equipment_no_prohibition (f : EquipmentProhibitionFacts)
    (hlaw : f.equipment.compliesLawsAndAdministrativeRegulations = .established)
    (hstd : f.equipment.compliesNationalStandards = .established) :
    art77p3FacilityProhibition.expected f = .negated := by
  simp [art77p3FacilityProhibition, hlaw, hstd, FactStatus.not,
    FactStatus.established_and, and_negated_right]

/-- 不属于生态环境监测设施、设备的对象，不因第77条第3款落入禁止。 -/
theorem art77p3_non_monitoring_equipment_no_prohibition
    (f : EquipmentProhibitionFacts)
    (h : f.monitoringFacilityOrEquipment = .negated) :
    art77p3FacilityProhibition.expected f = .negated := by
  simp [art77p3FacilityProhibition, h, FactStatus.and]

/-! ## 三、第78条：监测数据质量管理制度与数据质量责任 -/

/-- 第78条第1款事实。三类主体范围分别取证并作开放适用判断；一般企业事业单位不在
三类之列时不承担本款制度建立义务。 -/
@[legal_model] structure DataQualityManagementFacts where
  monitoringInstitution : FactStatus
  subjectToPollutantDischargePermit : FactStatus
  otherStatutoryMonitoringObligation : FactStatus
  establishedQualityManagementSystem : FactStatus
  deriving DecidableEq, Repr

/-- 第78条第1款：生态环境监测机构、实行排污许可管理和其他负有法定监测义务的企业
事业单位应当依法建立健全监测数据质量管理制度。任一主体类别成立且制度确定未建立
健全时，义务违反成立。 -/
@[legal_model] def art78p1QualityManagement :
    LegalModel (DataQualityManagementFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 78 "1"
        "生态环境监测机构、实行排污许可管理和其他负有法定监测义务的企业事业单位应当依法建立健全监测数据质量管理制度。"
     methods := [.literal, .systematic]
     conclusion := "生态环境监测机构、实行排污许可管理和其他负有法定监测义务的企业事业单位应当依法建立健全监测数据质量管理制度；任一主体类别成立且制度确定未建立健全时，义务违反成立。"
     scopeNote := "仅核第78条第1款三类主体的监测数据质量管理制度建立健全义务；不将本款义务扩展至三类之外的一般企业事业单位，不判断排污许可管理具体范围、其他法定监测义务来源或制度具体内容。"
     assumptions := ["“实行排污许可管理”和“其他负有法定监测义务”按企业事业单位主体类别理解；其具体覆盖范围由外部核定。", "“依法”与“建立健全”作为外部核定要件，不自行设定制度形式或文件清单。"]
     externalFacts := ["主体是否属于生态环境监测机构；是否实行排污许可管理；是否属于其他负有法定监测义务的企业事业单位；是否依法建立健全监测数据质量管理制度。"] },
   fun f =>
     (f.monitoringInstitution.or
       (f.subjectToPollutantDischargePermit.or
         f.otherStatutoryMonitoringObligation)).and
       f.establishedQualityManagementSystem.not⟩

theorem art78p1_quality_system_breach_iff (f : DataQualityManagementFacts) :
    art78p1QualityManagement.expected f = .established ↔
      (f.monitoringInstitution = .established ∨
       f.subjectToPollutantDischargePermit = .established ∨
       f.otherStatutoryMonitoringObligation = .established) ∧
        f.establishedQualityManagementSystem = .negated := by
  simp only [art78p1QualityManagement, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff]

/-- 不属于第78条第1款三类主体范围的一般企业事业单位，不因本款承担监测数据质量管理
制度建立健全义务。 -/
theorem art78p1_out_of_scope_no_duty (f : DataQualityManagementFacts)
    (h1 : f.monitoringInstitution = .negated)
    (h2 : f.subjectToPollutantDischargePermit = .negated)
    (h3 : f.otherStatutoryMonitoringObligation = .negated) :
    art78p1QualityManagement.expected f = .negated := by
  simp [art78p1QualityManagement, h1, h2, h3, FactStatus.or, FactStatus.and]

/-- 第78条第2款事实。前款主体范围三类事实与第78条第1款对应；`responsiblePerson`
表示前款主体单位的负责人；数据真实性、准确性、完整性分别取证。 -/
@[legal_model] structure DataQualityResponsibilityFacts where
  monitoringInstitution : FactStatus
  subjectToPollutantDischargePermit : FactStatus
  otherStatutoryMonitoringObligation : FactStatus
  responsiblePerson : FactStatus
  dataTruthful : FactStatus
  dataAccurate : FactStatus
  dataComplete : FactStatus
  deriving DecidableEq, Repr

/-- 第78条第2款：前款规定的监测机构和企业事业单位及其负责人应当对监测数据的真实性、
准确性和完整性负责。第一项输出单位责任，第二项输出负责人责任；负责人责任以所在
单位属于前款主体范围且负责人身份成立为条件。任一数据质量要求确定未达到时，相应
责任成立。 -/
@[legal_model] def art78p2DataResponsibility :
    LegalModel (DataQualityResponsibilityFacts → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 78 "2"
        "前款规定的监测机构和企业事业单位及其负责人应当对监测数据的真实性、准确性和完整性负责。"
     methods := [.literal, .systematic]
     supporting := [
       ⟨.inEdition ⟨"cn_07_001", "2026-08-15"⟩ 78 "1"
          "生态环境监测机构、实行排污许可管理和其他负有法定监测义务的企业事业单位应当依法建立健全监测数据质量管理制度。",
          .relatedProvision, "第2款“前款规定的监测机构和企业事业单位”指向第1款三类主体范围。"⟩]
     conclusion := "前款规定的监测机构和企业事业单位及其负责人应当对监测数据的真实性、准确性和完整性负责；单位属于前款主体范围且任一数据质量要求确定未达到时，单位责任成立；负责人身份成立且所在单位属于前款主体范围、任一数据质量要求确定未达到时，负责人责任成立。"
     scopeNote := "仅核第78条第2款单位与负责人对监测数据真实性、准确性、完整性的责任触发；不判断具体责任种类、归责原则、过错要件或处罚，不将负责人责任扩张至前款主体范围外单位的人员，也不在数据质量事实未核定时推定责任成立。"
     assumptions := ["“其负责人”的责任以所在单位属于第78条第1款主体范围为前提。", "“负责”仅按本款数据质量责任成立状态表达，不区分行政、民事或刑事责任，也不自行加入过错要件。", "真实性、准确性、完整性按三项并列质量要求分别取证，任一确定未达到即触发相应责任。"]
     externalFacts := ["单位是否属于第78条第1款规定的监测机构或企业事业单位；相关人员是否为该单位负责人；监测数据是否真实、准确、完整。"] },
   fun f =>
     let subjectScope :=
       f.monitoringInstitution.or
         (f.subjectToPollutantDischargePermit.or
           f.otherStatutoryMonitoringObligation)
     let qualityDefect :=
       (FactStatus.all [f.dataTruthful, f.dataAccurate, f.dataComplete]).not
     (subjectScope.and qualityDefect,
       (subjectScope.and f.responsiblePerson).and qualityDefect)⟩

theorem art78p2_institution_responsibility_iff
    (f : DataQualityResponsibilityFacts) :
    (art78p2DataResponsibility.expected f).1 = .established ↔
      (f.monitoringInstitution = .established ∨
       f.subjectToPollutantDischargePermit = .established ∨
       f.otherStatutoryMonitoringObligation = .established) ∧
        (f.dataTruthful = .negated ∨
         f.dataAccurate = .negated ∨
         f.dataComplete = .negated) := by
  simp only [art78p2DataResponsibility, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff, all_eq_negated_iff,
    three_negated_iff]

/-- 第78条第2款负责人责任的触发条件。 -/
theorem art78p2_person_responsibility_iff
    (f : DataQualityResponsibilityFacts) :
    (art78p2DataResponsibility.expected f).2 = .established ↔
      (f.monitoringInstitution = .established ∨
       f.subjectToPollutantDischargePermit = .established ∨
       f.otherStatutoryMonitoringObligation = .established) ∧
        f.responsiblePerson = .established ∧
        (f.dataTruthful = .negated ∨
         f.dataAccurate = .negated ∨
         f.dataComplete = .negated) := by
  simp only [art78p2DataResponsibility, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff, all_eq_negated_iff,
    three_negated_iff, and_assoc]

/-- 不属于第78条第1款主体范围单位的，单位与负责人均不因第78条第2款承担数据质量
责任，即使相关人员具有负责人身份。 -/
theorem art78p2_out_of_scope_no_responsibility
    (f : DataQualityResponsibilityFacts)
    (h1 : f.monitoringInstitution = .negated)
    (h2 : f.subjectToPollutantDischargePermit = .negated)
    (h3 : f.otherStatutoryMonitoringObligation = .negated) :
    (art78p2DataResponsibility.expected f).1 = .negated ∧
      (art78p2DataResponsibility.expected f).2 = .negated := by
  simp [art78p2DataResponsibility, h1, h2, h3, FactStatus.or,
    FactStatus.and]

/-! ## 四、第79条：生态环境监测机构能力与备案 -/

/-- 第79条事实。主体限定为生态环境监测机构；五项能力条件与备案义务分别取证；
“相应的”与“依法”“有关部门”由外部核定。 -/
@[legal_model] structure MonitoringInstitutionFacts where
  monitoringInstitution : FactStatus
  adequateFacilities : FactStatus
  adequateEquipment : FactStatus
  adequateTechnicalPersonnel : FactStatus
  adequateTechnicalCapacity : FactStatus
  adequateManagementCapacity : FactStatus
  filedWithRelevantDepartment : FactStatus
  deriving DecidableEq, Repr

/-- 第79条：生态环境监测机构应当具备相应的设施、设备、技术人员、技术能力和管理
能力，并依法报有关部门备案。主体为监测机构且五项能力条件或备案义务任一项确定
未满足时，义务违反成立。 -/
@[legal_model] def art79InstitutionCapacity :
    LegalModel (MonitoringInstitutionFacts → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 79 "1"
        "生态环境监测机构应当具备相应的设施、设备、技术人员、技术能力和管理能力，并依法报有关部门备案。"
     methods := [.literal, .systematic]
     conclusion := "生态环境监测机构应当具备相应的设施、设备、技术人员、技术能力和管理能力，并依法报有关部门备案；主体为监测机构且五项能力条件或备案义务任一项确定未满足时，义务违反成立。"
     scopeNote := "仅核第79条生态环境监测机构的能力条件与备案义务；不判断“相应的”具体标准、备案部门和程序、机构资质等级或处罚，也不将本条义务扩展至非生态环境监测机构。"
     assumptions := ["设施、设备、技术人员、技术能力、管理能力及备案按并列要件分别取证，任一确定未满足即构成违反。", "“依法报有关部门备案”的部门、材料与程序由外部核定。"]
     externalFacts := ["主体是否为生态环境监测机构；是否具备相应的设施、设备、技术人员、技术能力和管理能力；是否依法向有关部门备案。"] },
   fun f =>
     f.monitoringInstitution.and
       (FactStatus.all [
         f.adequateFacilities,
         f.adequateEquipment,
         f.adequateTechnicalPersonnel,
         f.adequateTechnicalCapacity,
         f.adequateManagementCapacity,
         f.filedWithRelevantDepartment]).not⟩

theorem art79_capacity_filing_breach_iff (f : MonitoringInstitutionFacts) :
    art79InstitutionCapacity.expected f = .established ↔
      f.monitoringInstitution = .established ∧
        (f.adequateFacilities = .negated ∨
         f.adequateEquipment = .negated ∨
         f.adequateTechnicalPersonnel = .negated ∨
         f.adequateTechnicalCapacity = .negated ∨
         f.adequateManagementCapacity = .negated ∨
         f.filedWithRelevantDepartment = .negated) := by
  simp only [art79InstitutionCapacity, FactStatus.and_eq_established_iff,
    not_eq_established_iff, all_eq_negated_iff]
  constructor
  · rintro ⟨hi, x, hx, hneg⟩
    refine ⟨hi, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl hneg
    · exact Or.inr (Or.inl hneg)
    · exact Or.inr (Or.inr (Or.inl hneg))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hneg)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hneg))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hneg))))
  · rintro ⟨hi, h | h | h | h | h | h⟩
    · exact ⟨hi, f.adequateFacilities, by simp, h⟩
    · exact ⟨hi, f.adequateEquipment, by simp, h⟩
    · exact ⟨hi, f.adequateTechnicalPersonnel, by simp, h⟩
    · exact ⟨hi, f.adequateTechnicalCapacity, by simp, h⟩
    · exact ⟨hi, f.adequateManagementCapacity, by simp, h⟩
    · exact ⟨hi, f.filedWithRelevantDepartment, by simp, h⟩

/-- 非生态环境监测机构不因第79条承担该能力条件与备案义务。 -/
theorem art79_non_institution_no_duty (f : MonitoringInstitutionFacts)
    (h : f.monitoringInstitution = .negated) :
    art79InstitutionCapacity.expected f = .negated := by
  simp [art79InstitutionCapacity, h, FactStatus.and]

/-- 生态环境监测机构身份成立但五项能力条件与备案均未查明时，不推定义务违反成立。 -/
theorem art79_unknown_not_established (f : MonitoringInstitutionFacts)
    (hi : f.monitoringInstitution = .established)
    (h1 : f.adequateFacilities = .undetermined)
    (h2 : f.adequateEquipment = .undetermined)
    (h3 : f.adequateTechnicalPersonnel = .undetermined)
    (h4 : f.adequateTechnicalCapacity = .undetermined)
    (h5 : f.adequateManagementCapacity = .undetermined)
    (h6 : f.filedWithRelevantDepartment = .undetermined) :
    art79InstitutionCapacity.expected f = .undetermined := by
  simp [art79InstitutionCapacity, hi, h1, h2, h3, h4, h5, h6,
    FactStatus.and, FactStatus.all, FactStatus.not]

end CnLaw.Semantics.Ecology.EcologicalCode.EnvMonitoring
