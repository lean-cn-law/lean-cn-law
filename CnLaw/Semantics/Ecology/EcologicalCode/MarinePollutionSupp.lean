import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》· 海洋污染防治分编未覆盖条款补充规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（`cn_07_001`）。条文逐字取自仓库固定
锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f` 的
`法律/生态环境法典/第0360条.md` 至 `第0383条.md`。本模块补充主专题
`CnLaw.Semantics.Ecology.EcologicalCode.MarinePollution` 未覆盖的第360—383条中可判定
条款，不重复主专题已覆盖的第349、352、353、357、359、363、371、379、384、388条，也不
重复其他已完成专题。

阅读导航：
- 第360条：沿海县级以上地方人民政府排水管网建设与完善、污水处理设施按需建设（两读法并列）、
  城乡污水处理加强、污水海洋处置工程符合国家规定；
- 第362条：新建、改建、扩建海岸海洋工程遵守建设项目生态环境保护规定并纳入所需资金；
  依法划定的自然保护地、重要渔业水域及其他需要特别保护区域违法建设或从事其他活动禁止；
- 第364条：从岸上打井开采海底矿产资源采取有效措施防止污染海洋环境；
- 第365条：海岸海洋工程不得使用含超标放射性物质或易溶出有毒有害物质材料，不得造成领海基点
  及其周边环境侵蚀、淤积、损害或危及领海基点稳定；
- 第366条：海岸海洋工程爆破作业保护海洋生态环境；海洋石油勘探开发及输油过程避免溢油事故；
- 第367条：海岸海洋工程禁止违法排放污染物、废弃物及其他有害物质；海洋油气装备含油污水和
  油性混合物处理达标后排放、残油废油回收且不得排海；油基泥浆和其他有毒复合泥浆禁止排海，
  水基泥浆、无毒复合泥浆及钻屑排放符合国家规定；
- 第368条：海洋油气装备及有关海上设施不得向海域处置含油工业固体废物，处置其他固体废物
  不得造成海洋环境污染；
- 第369条：海上试油确保油气充分燃烧，油和油性混合物不得排放入海；
- 第370条：勘探开发海洋油气资源按规定制定油气污染应急预案并报海域派出机构备案；
- 第372条：国务院生态环境主管部门按法定因素制定海洋倾倒废弃物评价程序和标准、制定可倾倒
  废弃物名录；
- 第373条：全国海洋倾倒区规划编制、征求意见与报批；倾倒区及时选划、原则、征求意见与公告；
- 第374条：海洋倾倒区使用状况评估与调整、暂停使用或封闭；有关情况通报与公开；
- 第375条：获准和实施倾倒废弃物单位按许可证期限、条件到指定区域倾倒；倾倒作业船舶等载运
  工具安装使用在线监控设备并联网；
- 第376条：获准和实施倾倒废弃物单位向颁发许可证的海域派出机构报告；倾倒船舶向驶出港海事
  管理机构、海警机构报告；
- 第377条：获准倾倒单位委托作业时核实受托单位主体资格、技术能力、信用状况，签订书面合同、
  约定污染防治和生态保护要求并监督实施；受托单位依法依约履行；
- 第378条：向海洋倾倒废弃物按规定缴纳倾倒费；具体办法由有关部门制定；
- 第380条：管辖海域船舶及有关作业禁止违法排放所列污染物、废弃物、压载水和沉积物及其他
  有害物质；船舶按规定处理处置压载水和沉积物并防控外来有害生物；接收、清舱、洗舱作业单位
  具备相应接收处理能力；
- 第381条：船舶配备防污设备和器材；材料、结构、设备器材符合国家规定并经检验合格；取得
  并持有防污证书文书，涉排放及操作按规定监测监控、如实记录保存；
- 第382条：船舶遵守海上交通安全法律法规，防止碰撞、触礁、搁浅、火灾、爆炸等海难事故造成
  海洋环境污染。

建模口径：所有事实使用三值 `FactStatus`，`undetermined` 表示尚未核定，不推定为合规或已违反。
标准数值、名录、污染或损害认定、区域划定、“等”项开放范围、“及时”“充分”“有效措施”等
均作为外部事实输入，不在模型中发明数值阈值或替代事实认定。条文中的术语按本条限定，不将
同一中文词跨条合并为单一全局概念。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.MarinePollutionSupp
open CnLaw CnLaw.Organization

/-! ## 共用三值逻辑与义务列表工具 -/

@[legal_auxiliary "三值逻辑析取成立的通用分解，不单独构成法律判断"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用分解，不单独构成法律判断"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑否定为否定的通用分解，不单独构成法律判断"]
private theorem not_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三值合取列表为否定的通用分解，不单独构成法律判断"]
private theorem all_eq_negated_iff : ∀ (xs : List FactStatus),
    FactStatus.all xs = .negated ↔ FactStatus.negated ∈ xs
  | [] => by simp [FactStatus.all]
  | x :: xs => by
      have h := all_eq_negated_iff xs
      cases x <;> cases hx : FactStatus.all xs <;>
        simp [FactStatus.all, FactStatus.and, hx, List.mem_cons, h.symm]

@[legal_auxiliary "由触发事实与三值义务列表计算违反状态的通用逻辑组合，不单独构成法律判断"]
private def dutyBreach (trigger : FactStatus) (duties : List FactStatus) : FactStatus :=
  trigger.and (FactStatus.all duties).not

@[legal_auxiliary "由触发事实与三值义务列表计算违反状态的通用逻辑分解"]
private theorem dutyBreach_iff (trigger : FactStatus) (duties : List FactStatus) :
    dutyBreach trigger duties = .established ↔
      trigger = .established ∧ FactStatus.negated ∈ duties := by
  unfold dutyBreach
  rw [FactStatus.and_eq_established_iff, not_established_iff, all_eq_negated_iff]

@[legal_auxiliary "三值否定成员在列表头部的分解，供具体义务列表定理使用"]
private theorem negated_mem_cons (a : FactStatus) (xs : List FactStatus) :
    FactStatus.negated ∈ a :: xs ↔ a = .negated ∨ FactStatus.negated ∈ xs := by
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | hxs
    · exact Or.inl rfl
    · exact Or.inr hxs
  · rintro (rfl | hxs)
    · exact List.mem_cons.mpr (Or.inl rfl)
    · exact List.mem_cons.mpr (Or.inr hxs)

/-- 并列读法只有在同取成立或同取否定时保留该结论；分歧或任一方未定时默认未定。 -/
@[legal_auxiliary "并列解释的共识状态合并规则，不单独构成法律判断"]
private def consensus (a b : FactStatus) : FactStatus :=
  match a, b with
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "并列读法结论不同则共识未定，供解释分歧定理使用"]
private theorem consensus_undetermined_of_ne (a b : FactStatus) (h : a ≠ b) :
    consensus a b = .undetermined := by
  cases a <;> cases b <;> simp [consensus] at h ⊢

@[legal_auxiliary "并列读法共识成立须两读法同取成立，供解释共识定理使用"]
private theorem consensus_established_iff (a b : FactStatus) :
    consensus a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> simp [consensus]

/-! ## 第360条：沿海地方人民政府排水与污水处理职责 -/

@[legal_model] structure CoastalSewageFacts where
  /-- 主体属于沿海县级以上地方人民政府。 -/
  coastalCountyOrAboveGovernment : FactStatus
  /-- 已建设和完善排水管网。 -/
  buildsAndImprovesDrainageNetwork : FactStatus
  /-- 存在改善海洋生态环境质量的需要（“根据……的需要”要件）。 -/
  needToImproveMarineEcoQuality : FactStatus
  /-- 已建设污水处理设施。 -/
  constructsSewageTreatmentFacilities : FactStatus
  /-- 已加强城乡污水处理。 -/
  strengthensUrbanRuralSewageTreatment : FactStatus
  /-- 建设污水海洋处置工程。 -/
  buildsMarineSewageDisposalProject : FactStatus
  /-- 污水海洋处置工程符合国家规定。 -/
  compliesWithStateRulesForDisposalProject : FactStatus

@[legal_model] def drainageNetworkBreach (f : CoastalSewageFacts) : FactStatus :=
  dutyBreach f.coastalCountyOrAboveGovernment [f.buildsAndImprovesDrainageNetwork]

/-- 读法A：第360条第1款“根据改善海洋生态环境质量的需要建设污水处理设施”以存在该需要为义务触发要件。 -/
@[legal_model] def sewageFacilityBreachReadingA (f : CoastalSewageFacts) : FactStatus :=
  dutyBreach
    (f.coastalCountyOrAboveGovernment.and f.needToImproveMarineEcoQuality)
    [f.constructsSewageTreatmentFacilities]

/-- 读法B：“根据……需要建设污水处理设施”为方针性表述，沿海县级以上地方政府负有无条件建设义务。 -/
@[legal_model] def sewageFacilityBreachReadingB (f : CoastalSewageFacts) : FactStatus :=
  dutyBreach f.coastalCountyOrAboveGovernment [f.constructsSewageTreatmentFacilities]

@[legal_model] def sewageFacilityBreachConsensus (f : CoastalSewageFacts) : FactStatus :=
  consensus (sewageFacilityBreachReadingA f) (sewageFacilityBreachReadingB f)

@[legal_model] def urbanRuralTreatmentBreach (f : CoastalSewageFacts) : FactStatus :=
  dutyBreach f.coastalCountyOrAboveGovernment [f.strengthensUrbanRuralSewageTreatment]

@[legal_model] def marineDisposalProjectBreach (f : CoastalSewageFacts) : FactStatus :=
  f.buildsMarineSewageDisposalProject.and f.compliesWithStateRulesForDisposalProject.not

@[legal_model] structure Art360P1Result where
  drainageNetworkBreach : FactStatus
  sewageFacilityBreach : FactStatus
  urbanRuralTreatmentBreach : FactStatus

@[legal_model] def art360P1ReadingAModel :
    LegalModel (CoastalSewageFacts → Art360P1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 360, "1"⟩,
        "沿海县级以上地方人民政府应当建设和完善排水管网，根据改善海洋生态环境质量的需要建设污水处理设施，加强城乡污水处理。"⟩
     methods := [.literal, .systematic]
     conclusion := "读法A：沿海县级以上地方人民政府承担建设和完善排水管网、加强城乡污水处理两项职责；污水处理设施建设以“根据改善海洋生态环境质量的需要”为触发要件，该需要成立而未建设时触发违反。"
     scopeNote := "只判断第1款三项职责；不判断“需要”的认定主体与标准、管网和设施技术标准或第2款污水海洋处置工程审批要求。"
     assumptions := ["“需要”由外部事实核定；需要未核定时设施建设违反状态保留未定。"]
     externalFacts := ["主体是否属于沿海县级以上地方人民政府、是否建设完善排水管网、是否存在改善海洋生态环境质量的需要、是否建设污水处理设施、是否加强城乡污水处理。"] },
   fun f =>
     { drainageNetworkBreach := drainageNetworkBreach f
       sewageFacilityBreach := sewageFacilityBreachReadingA f
       urbanRuralTreatmentBreach := urbanRuralTreatmentBreach f }⟩

@[legal_model] def art360P1ReadingBModel :
    LegalModel (CoastalSewageFacts → Art360P1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 360, "1"⟩,
        "沿海县级以上地方人民政府应当建设和完善排水管网，根据改善海洋生态环境质量的需要建设污水处理设施，加强城乡污水处理。"⟩
     methods := [.literal, .systematic]
     conclusion := "读法B：沿海县级以上地方人民政府承担建设和完善排水管网、建设污水处理设施、加强城乡污水处理三项并列职责，不因“需要”未成立而免除设施建设义务。"
     scopeNote := "与读法A并列，不预设优先；只判断第1款三项职责，不判断技术标准或第2款要求。"
     assumptions := ["“需要”按方针性表述理解，设施建设义务不以该事实为触发。"]
     externalFacts := ["主体是否属于沿海县级以上地方人民政府、是否建设完善排水管网、是否建设污水处理设施、是否加强城乡污水处理。"] },
   fun f =>
     { drainageNetworkBreach := drainageNetworkBreach f
       sewageFacilityBreach := sewageFacilityBreachReadingB f
       urbanRuralTreatmentBreach := urbanRuralTreatmentBreach f }⟩

@[legal_model] def art360P1ConsensusModel :
    LegalModel (CoastalSewageFacts → Art360P1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 360, "1"⟩,
        "沿海县级以上地方人民政府应当建设和完善排水管网，根据改善海洋生态环境质量的需要建设污水处理设施，加强城乡污水处理。"⟩
     methods := [.literal, .systematic]
     supporting :=
       [⟨art360P1ReadingAModel.reading.source, .relatedProvision,
          "读法A：污水处理设施建设以存在改善海洋生态环境质量的需要为触发要件。"⟩,
        ⟨art360P1ReadingBModel.reading.source, .relatedProvision,
          "读法B：建设污水处理设施为并列职责，不以该需要为触发要件。"⟩]
     conclusion := "第360条第1款“根据改善海洋生态环境质量的需要建设污水处理设施”存在读法A与读法B；两读法并列保留，设施建设违反结论仅在二者一致时保留，分歧或未定时默认未定。"
     scopeNote := "不判断“需要”的认定标准，也不将该表述分歧定性为立法漏洞。"
     assumptions := ["读法A与读法B对同一事实分别计算；共识合并仅在二者同取成立或同取否定时保留确定结论。"]
     externalFacts := ["主体是否属于沿海县级以上地方人民政府、是否建设完善排水管网、是否存在改善海洋生态环境质量的需要、是否建设污水处理设施、是否加强城乡污水处理。"] },
   fun f =>
     { drainageNetworkBreach := drainageNetworkBreach f
       sewageFacilityBreach := sewageFacilityBreachConsensus f
       urbanRuralTreatmentBreach := urbanRuralTreatmentBreach f }⟩

@[legal_model] def art360P2Model :
    LegalModel (CoastalSewageFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 360, "2"⟩,
        "建设污水海洋处置工程，应当符合国家规定。"⟩
     methods := [.literal]
     conclusion := "第360条第2款以建设污水海洋处置工程为触发，要求符合国家规定；建设而不符合国家规定时触发违反。"
     scopeNote := "只判断第2款国家规定符合性；不判断“国家规定”的具体文件层级、技术要求或审批程序。"
     assumptions := ["是否建设污水海洋处置工程及是否符合国家规定由外部事实核定。"]
     externalFacts := ["是否建设污水海洋处置工程、是否符合国家规定。"] },
   marineDisposalProjectBreach⟩

theorem art360P1_readingA_iff (f : CoastalSewageFacts) :
    let r := art360P1ReadingAModel.expected f
    (r.drainageNetworkBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.buildsAndImprovesDrainageNetwork = .negated) ∧
    (r.sewageFacilityBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.needToImproveMarineEcoQuality = .established ∧
        f.constructsSewageTreatmentFacilities = .negated) ∧
    (r.urbanRuralTreatmentBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.strengthensUrbanRuralSewageTreatment = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art360P1ReadingAModel, drainageNetworkBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art360P1ReadingAModel, sewageFacilityBreachReadingA]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, and_assoc, negated_mem_cons,
      List.not_mem_nil, or_false]
  · dsimp only [art360P1ReadingAModel, urbanRuralTreatmentBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art360P1_readingB_iff (f : CoastalSewageFacts) :
    let r := art360P1ReadingBModel.expected f
    (r.drainageNetworkBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.buildsAndImprovesDrainageNetwork = .negated) ∧
    (r.sewageFacilityBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.constructsSewageTreatmentFacilities = .negated) ∧
    (r.urbanRuralTreatmentBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.strengthensUrbanRuralSewageTreatment = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art360P1ReadingBModel, drainageNetworkBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art360P1ReadingBModel, sewageFacilityBreachReadingB]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art360P1ReadingBModel, urbanRuralTreatmentBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art360P1_consensus_iff (f : CoastalSewageFacts) :
    let r := art360P1ConsensusModel.expected f
    (r.drainageNetworkBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.buildsAndImprovesDrainageNetwork = .negated) ∧
    (r.sewageFacilityBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.needToImproveMarineEcoQuality = .established ∧
        f.constructsSewageTreatmentFacilities = .negated) ∧
    (r.urbanRuralTreatmentBreach = .established ↔
      f.coastalCountyOrAboveGovernment = .established ∧
        f.strengthensUrbanRuralSewageTreatment = .negated) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art360P1ConsensusModel, drainageNetworkBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art360P1ConsensusModel, sewageFacilityBreachConsensus,
      sewageFacilityBreachReadingA, sewageFacilityBreachReadingB]
    rw [consensus_established_iff, dutyBreach_iff, dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro h
      rcases h with ⟨⟨⟨hgov, hneed⟩, hfac⟩, _⟩
      exact ⟨hgov, hneed, hfac⟩
    · intro h
      rcases h with ⟨hgov, hneed, hfac⟩
      exact ⟨⟨⟨hgov, hneed⟩, hfac⟩, ⟨hgov, hfac⟩⟩
  · dsimp only [art360P1ConsensusModel, urbanRuralTreatmentBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art360P1_consensus_undetermined_on_conflict (f : CoastalSewageFacts)
    (hgov : f.coastalCountyOrAboveGovernment = .established)
    (hneed : f.needToImproveMarineEcoQuality = .negated)
    (hfac : f.constructsSewageTreatmentFacilities = .negated) :
    (art360P1ConsensusModel.expected f).sewageFacilityBreach = .undetermined := by
  dsimp only [art360P1ConsensusModel, sewageFacilityBreachConsensus,
    sewageFacilityBreachReadingA, sewageFacilityBreachReadingB]
  unfold dutyBreach
  rw [hgov, hneed, hfac]
  decide

theorem art360P2_iff (f : CoastalSewageFacts) :
    art360P2Model.expected f = .established ↔
      f.buildsMarineSewageDisposalProject = .established ∧
        f.compliesWithStateRulesForDisposalProject = .negated := by
  dsimp only [art360P2Model, marineDisposalProjectBreach]
  rw [FactStatus.and_eq_established_iff, not_established_iff]

/-! ## 第362条：海岸海洋工程建设项目合规与特别保护区域禁止 -/

@[legal_model] structure CoastalMarineProjectFacts where
  /-- 属于海岸工程和海洋工程建设项目。 -/
  coastalOrMarineProject : FactStatus
  /-- 属于新建、改建、扩建。 -/
  newAlterationExpansion : FactStatus
  /-- 遵守国家有关建设项目生态环境保护的规定。 -/
  compliesWithStateProjectEcoRules : FactStatus
  /-- 已将污染防治和生态保护所需资金纳入建设项目投资计划。 -/
  includesPollutionPreventionAndEcoProtectionFunds : FactStatus
  /-- 位于依法划定的自然保护地、重要渔业水域及其他需要特别保护的区域。 -/
  inLegallyDesignatedProtectedArea : FactStatus
  /-- 建设海岸工程和海洋工程建设项目或者从事其他活动。 -/
  constructsProjectOrEngagesActivity : FactStatus
  /-- 污染环境、破坏生态。 -/
  pollutesEnvironmentOrDamagesEcology : FactStatus
  /-- 建设或活动具有违法性。 -/
  illegalityEstablished : FactStatus

@[legal_model] def projectEcoComplianceBreach (f : CoastalMarineProjectFacts) : FactStatus :=
  (f.coastalOrMarineProject.and f.newAlterationExpansion).and
    (f.compliesWithStateProjectEcoRules.not.or
      f.includesPollutionPreventionAndEcoProtectionFunds.not)

@[legal_model] def protectedAreaProjectProhibition (f : CoastalMarineProjectFacts) : FactStatus :=
  f.inLegallyDesignatedProtectedArea.and
    (f.constructsProjectOrEngagesActivity.and
      (f.pollutesEnvironmentOrDamagesEcology.and f.illegalityEstablished))

@[legal_model] def art362P1Model :
    LegalModel (CoastalMarineProjectFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 362, "1"⟩,
        "新建、改建、扩建海岸工程和海洋工程建设项目，应当遵守国家有关建设项目生态环境保护的规定，并把污染防治和生态保护所需资金纳入建设项目投资计划。"⟩
     methods := [.literal]
     conclusion := "新建、改建、扩建海岸工程和海洋工程建设项目须同时遵守国家有关建设项目生态环境保护规定，并将污染防治和生态保护所需资金纳入建设项目投资计划；两项义务任一已确定未履行即触发违反。"
     scopeNote := "只判断第1款两项义务；不判断项目审批、环评程序、资金数额或第2款特别保护区域禁止。"
     assumptions := ["项目类型、建设性质、合规情况与资金纳入情况由外部事实核定。"]
     externalFacts := ["是否属于海岸工程或海洋工程建设项目、是否属于新建改建扩建、是否遵守国家有关建设项目生态环境保护规定、是否将所需资金纳入投资计划。"] },
   projectEcoComplianceBreach⟩

@[legal_model] def art362P2Model :
    LegalModel (CoastalMarineProjectFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 362, "2"⟩,
        "禁止在依法划定的自然保护地、重要渔业水域及其他需要特别保护的区域，违法建设污染环境、破坏生态的海岸工程和海洋工程建设项目或者从事其他活动。"⟩
     methods := [.literal, .systematic]
     conclusion := "第362条第2款禁止在依法划定的自然保护地、重要渔业水域及其他需要特别保护的区域，违法建设污染环境、破坏生态的海岸工程和海洋工程建设项目或者从事其他活动；区域、建设或活动、污染或破坏生态、违法四项要件须同时成立。"
     scopeNote := "“违法”“污染环境、破坏生态”与“其他需要特别保护的区域”均作为外部核定要件；不把未明列的合法活动纳入禁止，也不判断具体区域划定文件或处罚。"
     assumptions := ["区域类别、建设或活动性质、污染或生态破坏及违法性由外部事实核定。"]
     externalFacts := ["是否位于依法划定的自然保护地、重要渔业水域或其他需要特别保护的区域、是否建设海岸海洋工程或从事其他活动、是否污染环境或破坏生态、是否违法。"] },
   protectedAreaProjectProhibition⟩

theorem art362P1_iff (f : CoastalMarineProjectFacts) :
    art362P1Model.expected f = .established ↔
      f.coastalOrMarineProject = .established ∧
        f.newAlterationExpansion = .established ∧
        (f.compliesWithStateProjectEcoRules = .negated ∨
          f.includesPollutionPreventionAndEcoProtectionFunds = .negated) := by
  dsimp only [art362P1Model, projectEcoComplianceBreach]
  simp only [FactStatus.and_eq_established_iff, or_established_iff,
    not_established_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, h2⟩, h3⟩

theorem art362P2_iff (f : CoastalMarineProjectFacts) :
    art362P2Model.expected f = .established ↔
      f.inLegallyDesignatedProtectedArea = .established ∧
        f.constructsProjectOrEngagesActivity = .established ∧
        f.pollutesEnvironmentOrDamagesEcology = .established ∧
        f.illegalityEstablished = .established := by
  dsimp only [art362P2Model, protectedAreaProjectProhibition]
  simp [FactStatus.and_eq_established_iff]

theorem art362P2_illegality_pending (f : CoastalMarineProjectFacts)
    (harea : f.inLegallyDesignatedProtectedArea = .established)
    (hact : f.constructsProjectOrEngagesActivity = .established)
    (hpoll : f.pollutesEnvironmentOrDamagesEcology = .established)
    (hillegal : f.illegalityEstablished = .undetermined) :
    art362P2Model.expected f = .undetermined := by
  dsimp only [art362P2Model, protectedAreaProjectProhibition]
  rw [harea, hact, hpoll, hillegal]
  decide

/-! ## 第364条：从岸上打井开采海底矿产资源 -/

@[legal_model] structure ShoreDrillingFacts where
  /-- 从岸上打井开采海底矿产资源。 -/
  drillsFromShoreForSeabedMinerals : FactStatus
  /-- 已采取有效措施。 -/
  takesEffectiveMeasures : FactStatus

@[legal_model] def shoreDrillingBreach (f : ShoreDrillingFacts) : FactStatus :=
  dutyBreach f.drillsFromShoreForSeabedMinerals [f.takesEffectiveMeasures]

@[legal_model] def art364Model : LegalModel (ShoreDrillingFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 364, "1"⟩,
        "从岸上打井开采海底矿产资源，应当采取有效措施，防止污染海洋环境。"⟩
     methods := [.literal]
     conclusion := "第364条以从岸上打井开采海底矿产资源为触发，要求采取有效措施防止污染海洋环境；未采取有效措施时触发违反，“防止污染”作为措施目的而非独立结果要件。"
     scopeNote := "只判断有效措施的采取；不判断措施的具体技术标准、是否实际发生污染或开采许可。"
     assumptions := ["是否从岸上打井开采海底矿产资源和是否采取有效措施由外部事实核定。"]
     externalFacts := ["是否从岸上打井开采海底矿产资源、是否采取有效措施。"] },
   shoreDrillingBreach⟩

theorem art364_iff (f : ShoreDrillingFacts) :
    art364Model.expected f = .established ↔
      f.drillsFromShoreForSeabedMinerals = .established ∧
        f.takesEffectiveMeasures = .negated := by
  dsimp only [art364Model, shoreDrillingBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第365条：海岸海洋工程材料与领海基点保护 -/

@[legal_model] structure CoastalMarineMaterialFacts where
  /-- 属于海岸工程和海洋工程建设项目。 -/
  coastalOrMarineProject : FactStatus
  /-- 使用含超标放射性物质的材料。 -/
  usesExcessiveRadioactiveMaterial : FactStatus
  /-- 使用易溶出有毒有害物质的材料。 -/
  usesLeachingToxicHarmfulMaterial : FactStatus
  /-- 造成领海基点及其周边环境的侵蚀、淤积、损害。 -/
  causesErosionSiltationOrDamage : FactStatus
  /-- 危及领海基点的稳定。 -/
  endangersTerritorialSeaBasePointStability : FactStatus

@[legal_model] def prohibitedProjectMaterial (f : CoastalMarineMaterialFacts) : FactStatus :=
  f.coastalOrMarineProject.and
    (f.usesExcessiveRadioactiveMaterial.or f.usesLeachingToxicHarmfulMaterial)

@[legal_model] def prohibitedBasePointHarm (f : CoastalMarineMaterialFacts) : FactStatus :=
  f.coastalOrMarineProject.and
    (f.causesErosionSiltationOrDamage.or f.endangersTerritorialSeaBasePointStability)

@[legal_model] structure Art365Result where
  prohibitedMaterial : FactStatus
  prohibitedBasePointHarm : FactStatus

@[legal_model] def art365Model :
    LegalModel (CoastalMarineMaterialFacts → Art365Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 365, "1"⟩,
        "海岸工程和海洋工程建设项目不得使用含超标放射性物质或者易溶出有毒有害物质的材料；不得造成领海基点及其周边环境的侵蚀、淤积、损害，不得危及领海基点的稳定。"⟩
     methods := [.literal]
     conclusion := "第365条禁止海岸工程和海洋工程建设项目使用含超标放射性物质或者易溶出有毒有害物质的材料；禁止造成领海基点及其周边环境侵蚀、淤积、损害，禁止危及领海基点稳定。材料/后果两类禁止分别判断，均以项目存在为前提。"
     scopeNote := "只判断两类禁止；“超标”“有毒有害”“易溶出”及领海基点具体位置由外部标准核定，不判断处罚或修复责任。"
     assumptions := ["材料属性、是否使用及是否造成所列后果由外部事实核定。"]
     externalFacts := ["是否属于海岸工程或海洋工程建设项目、是否使用含超标放射性物质材料、是否使用易溶出有毒有害物质材料、是否造成领海基点及其周边环境侵蚀淤积损害、是否危及领海基点稳定。"] },
   fun f =>
     { prohibitedMaterial := prohibitedProjectMaterial f
       prohibitedBasePointHarm := prohibitedBasePointHarm f }⟩

theorem art365_iff (f : CoastalMarineMaterialFacts) :
    let r := art365Model.expected f
    (r.prohibitedMaterial = .established ↔
      f.coastalOrMarineProject = .established ∧
        (f.usesExcessiveRadioactiveMaterial = .established ∨
          f.usesLeachingToxicHarmfulMaterial = .established)) ∧
    (r.prohibitedBasePointHarm = .established ↔
      f.coastalOrMarineProject = .established ∧
        (f.causesErosionSiltationOrDamage = .established ∨
          f.endangersTerritorialSeaBasePointStability = .established)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art365Model, prohibitedProjectMaterial]
    simp [FactStatus.and_eq_established_iff, or_established_iff]
  · dsimp only [art365Model, prohibitedBasePointHarm]
    simp [FactStatus.and_eq_established_iff, or_established_iff]

/-! ## 第366条：海岸海洋工程爆破与海洋石油溢油预防 -/

@[legal_model] structure BlastingAndOilSpillFacts where
  /-- 海岸工程和海洋工程建设项目需要爆破作业。 -/
  coastalOrMarineProjectBlasting : FactStatus
  /-- 已采取有效措施保护海洋生态环境。 -/
  takesBlastingProtectionMeasures : FactStatus
  /-- 进行海洋石油勘探开发及输油。 -/
  offshoreOilExplorationDevelopmentOrTransport : FactStatus
  /-- 已采取有效措施避免溢油事故发生。 -/
  takesOilSpillPreventionMeasures : FactStatus

@[legal_model] def blastingProtectionBreach (f : BlastingAndOilSpillFacts) : FactStatus :=
  dutyBreach f.coastalOrMarineProjectBlasting [f.takesBlastingProtectionMeasures]

@[legal_model] def oilSpillPreventionBreach (f : BlastingAndOilSpillFacts) : FactStatus :=
  dutyBreach f.offshoreOilExplorationDevelopmentOrTransport
    [f.takesOilSpillPreventionMeasures]

@[legal_model] def art366P1Model :
    LegalModel (BlastingAndOilSpillFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 366, "1"⟩,
        "海岸工程和海洋工程建设项目需要爆破作业时，应当采取有效措施，保护海洋生态环境。"⟩
     methods := [.literal]
     conclusion := "第366条第1款以海岸工程和海洋工程建设项目需要爆破作业为触发，要求采取有效措施保护海洋生态环境；未采取有效措施时触发违反。"
     scopeNote := "只判断第1款爆破保护义务；不判断爆破许可、具体技术规范或第2款溢油预防义务。"
     assumptions := ["是否需要爆破作业及是否采取有效措施由外部事实核定。"]
     externalFacts := ["海岸工程或海洋工程建设项目是否需要爆破作业、是否采取有效措施保护海洋生态环境。"] },
   blastingProtectionBreach⟩

@[legal_model] def art366P2Model :
    LegalModel (BlastingAndOilSpillFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 366, "2"⟩,
        "海洋石油勘探开发及输油过程中，应当采取有效措施，避免溢油事故的发生。"⟩
     methods := [.literal]
     conclusion := "第366条第2款以海洋石油勘探开发及输油过程为触发，要求采取有效措施避免溢油事故发生；未采取有效措施时触发违反。"
     scopeNote := "只判断第2款溢油预防措施义务；不判断“有效措施”的具体技术标准、溢油事故实际发生与否或应急处置责任。"
     assumptions := ["是否处于海洋石油勘探开发及输油过程、是否采取有效措施由外部事实核定。"]
     externalFacts := ["是否进行海洋石油勘探开发及输油、是否采取有效措施避免溢油事故。"] },
   oilSpillPreventionBreach⟩

theorem art366P1_iff (f : BlastingAndOilSpillFacts) :
    art366P1Model.expected f = .established ↔
      f.coastalOrMarineProjectBlasting = .established ∧
        f.takesBlastingProtectionMeasures = .negated := by
  dsimp only [art366P1Model, blastingProtectionBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art366P2_iff (f : BlastingAndOilSpillFacts) :
    art366P2Model.expected f = .established ↔
      f.offshoreOilExplorationDevelopmentOrTransport = .established ∧
        f.takesOilSpillPreventionMeasures = .negated := by
  dsimp only [art366P2Model, oilSpillPreventionBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第367条：海岸海洋工程排放与海洋油气作业排放 -/

@[legal_model] structure OffshoreDischargeFacts where
  /-- 属于海岸工程和海洋工程建设项目。 -/
  coastalOrMarineProject : FactStatus
  /-- 向海洋排放污染物、废弃物及其他有害物质。 -/
  dischargesPollutantWasteOrHarmfulSubstance : FactStatus
  /-- 排放对象属于污染物、废弃物或其他有害物质。 -/
  dischargeObjectQualifies : FactStatus
  /-- 排放具有违法性。 -/
  dischargeIllegalityEstablished : FactStatus
  /-- 属于海洋油气钻井平台（船）、生产生活平台、生产储卸装置等海洋油气装备。 -/
  offshoreOilGasEquipment : FactStatus
  /-- 排放含油污水和油性混合物。 -/
  dischargesOilySewageOrMixture : FactStatus
  /-- 含油污水和油性混合物经过处理达标。 -/
  oilySewageTreatedToStandard : FactStatus
  /-- 存在残油、废油。 -/
  residualOrWasteOilPresent : FactStatus
  /-- 已回收残油、废油。 -/
  recoversResidualOrWasteOil : FactStatus
  /-- 将残油、废油排放入海。 -/
  dischargesResidualOrWasteOilIntoSea : FactStatus
  /-- 进行钻井作业。 -/
  oilGasDrilling : FactStatus
  /-- 排放入海的油基泥浆。 -/
  dischargesOilBasedMud : FactStatus
  /-- 排放入海的其他有毒复合泥浆。 -/
  dischargesOtherToxicCompositeMud : FactStatus
  /-- 排放水基泥浆、无毒复合泥浆或钻屑。 -/
  dischargesWaterBasedOrNonToxicMudOrCuttings : FactStatus
  /-- 水基泥浆、无毒复合泥浆及钻屑排放符合国家规定。 -/
  mudDischargeMeetsStateRules : FactStatus

@[legal_model] def illegalSeaDischargeProhibited (f : OffshoreDischargeFacts) : FactStatus :=
  f.coastalOrMarineProject.and
    (f.dischargesPollutantWasteOrHarmfulSubstance.and
      (f.dischargeObjectQualifies.and f.dischargeIllegalityEstablished))

@[legal_model] def oilySewageDischargeBreach (f : OffshoreDischargeFacts) : FactStatus :=
  f.offshoreOilGasEquipment.and
    (f.dischargesOilySewageOrMixture.and f.oilySewageTreatedToStandard.not)

@[legal_model] def residualOilRecoveryBreach (f : OffshoreDischargeFacts) : FactStatus :=
  dutyBreach (f.offshoreOilGasEquipment.and f.residualOrWasteOilPresent)
    [f.recoversResidualOrWasteOil]

@[legal_model] def residualOilSeaDischargeProhibited (f : OffshoreDischargeFacts) : FactStatus :=
  f.offshoreOilGasEquipment.and f.dischargesResidualOrWasteOilIntoSea

@[legal_model] def prohibitedDrillingMudDischarge (f : OffshoreDischargeFacts) : FactStatus :=
  f.oilGasDrilling.and
    (f.dischargesOilBasedMud.or f.dischargesOtherToxicCompositeMud)

@[legal_model] def mudCuttingsDischargeBreach (f : OffshoreDischargeFacts) : FactStatus :=
  (f.oilGasDrilling.and f.dischargesWaterBasedOrNonToxicMudOrCuttings).and
    f.mudDischargeMeetsStateRules.not

@[legal_model] structure Art367P2Result where
  oilySewageDischargeBreach : FactStatus
  residualOilRecoveryBreach : FactStatus
  residualOilSeaDischargeProhibited : FactStatus

@[legal_model] structure Art367P3Result where
  prohibitedMudDischarge : FactStatus
  mudCuttingsDischargeBreach : FactStatus

@[legal_model] def art367P1Model :
    LegalModel (OffshoreDischargeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 367, "1"⟩,
        "海岸工程和海洋工程建设项目不得违法向海洋排放污染物、废弃物及其他有害物质。"⟩
     methods := [.literal]
     conclusion := "第367条第1款禁止海岸工程和海洋工程建设项目违法向海洋排放污染物、废弃物及其他有害物质；项目、排放行为、对象属性和违法性须同时成立。"
     scopeNote := "“违法”为独立外部要件，不把一切排放行为当然视为违法；不判断污染物、废弃物与其他有害物质的具体鉴别标准或第2、3款油气装备排放规则。"
     assumptions := ["项目属性、排放事实、对象属性和违法性由外部事实核定。"]
     externalFacts := ["是否属于海岸工程或海洋工程建设项目、是否向海洋排放污染物废弃物或其他有害物质、对象属性、排放是否违法。"] },
   illegalSeaDischargeProhibited⟩

@[legal_model] def art367P2Model :
    LegalModel (OffshoreDischargeFacts → Art367P2Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 367, "2"⟩,
        "海洋油气钻井平台（船）、生产生活平台、生产储卸装置等海洋油气装备的含油污水和油性混合物，应当经过处理达标后排放；残油、废油应当予以回收，不得排放入海。"⟩
     methods := [.literal, .systematic]
     conclusion := "第367条第2款以海洋油气装备为适用对象：含油污水和油性混合物须经处理达标后排放；残油、废油须回收且不得排放入海。达标排放义务、回收义务与禁止排海分别判断。"
     scopeNote := "只判断第2款三项规则；不判断“等海洋油气装备”的具体范围、排放标准数值、残油废油回收技术或第3款泥浆钻屑规则。"
     assumptions := ["装备属性、排放行为、处理达标、残油废油存在与排海事实由外部核定。"]
     externalFacts := ["是否属于海洋油气装备、是否排放含油污水或油性混合物、是否处理达标、是否存在残油废油、是否回收、是否排放入海。"] },
   fun f =>
     { oilySewageDischargeBreach := oilySewageDischargeBreach f
       residualOilRecoveryBreach := residualOilRecoveryBreach f
       residualOilSeaDischargeProhibited := residualOilSeaDischargeProhibited f }⟩

@[legal_model] def art367P3Model :
    LegalModel (OffshoreDischargeFacts → Art367P3Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 367, "3"⟩,
        "钻井所使用的油基泥浆和其他有毒复合泥浆不得排放入海。水基泥浆和无毒复合泥浆及钻屑的排放，应当符合国家规定。"⟩
     methods := [.literal]
     conclusion := "第367条第3款禁止钻井所使用的油基泥浆和其他有毒复合泥浆排放入海；水基泥浆、无毒复合泥浆及钻屑的排放须符合国家规定，不符合即触发违反。"
     scopeNote := "只判断第3款两类泥浆钻屑规则；不判断泥浆分类鉴别标准、国家规定的具体文件或第2款含油污水规则。"
     assumptions := ["钻井作业、泥浆类别、排放事实和国家规定符合性由外部事实核定。"]
     externalFacts := ["是否钻井、是否排放油基泥浆或其他有毒复合泥浆、是否排放水基泥浆无毒复合泥浆或钻屑、是否符合国家规定。"] },
   fun f =>
     { prohibitedMudDischarge := prohibitedDrillingMudDischarge f
       mudCuttingsDischargeBreach := mudCuttingsDischargeBreach f }⟩

theorem art367P1_iff (f : OffshoreDischargeFacts) :
    art367P1Model.expected f = .established ↔
      f.coastalOrMarineProject = .established ∧
        f.dischargesPollutantWasteOrHarmfulSubstance = .established ∧
        f.dischargeObjectQualifies = .established ∧
        f.dischargeIllegalityEstablished = .established := by
  dsimp only [art367P1Model, illegalSeaDischargeProhibited]
  simp [FactStatus.and_eq_established_iff]

theorem art367P2_iff (f : OffshoreDischargeFacts) :
    let r := art367P2Model.expected f
    (r.oilySewageDischargeBreach = .established ↔
      f.offshoreOilGasEquipment = .established ∧
        f.dischargesOilySewageOrMixture = .established ∧
        f.oilySewageTreatedToStandard = .negated) ∧
    (r.residualOilRecoveryBreach = .established ↔
      f.offshoreOilGasEquipment = .established ∧
        f.residualOrWasteOilPresent = .established ∧
        f.recoversResidualOrWasteOil = .negated) ∧
    (r.residualOilSeaDischargeProhibited = .established ↔
      f.offshoreOilGasEquipment = .established ∧
        f.dischargesResidualOrWasteOilIntoSea = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [art367P2Model, oilySewageDischargeBreach]
    simp [FactStatus.and_eq_established_iff, not_established_iff]
  · dsimp only [art367P2Model, residualOilRecoveryBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro h
      rcases h with ⟨⟨hequip, hoil⟩, hnot⟩
      exact ⟨hequip, hoil, hnot⟩
    · intro h
      rcases h with ⟨hequip, hoil, hnot⟩
      exact ⟨⟨hequip, hoil⟩, hnot⟩
  · dsimp only [art367P2Model, residualOilSeaDischargeProhibited]
    rw [FactStatus.and_eq_established_iff]

theorem art367P3_iff (f : OffshoreDischargeFacts) :
    let r := art367P3Model.expected f
    (r.prohibitedMudDischarge = .established ↔
      f.oilGasDrilling = .established ∧
        (f.dischargesOilBasedMud = .established ∨
          f.dischargesOtherToxicCompositeMud = .established)) ∧
    (r.mudCuttingsDischargeBreach = .established ↔
      f.oilGasDrilling = .established ∧
        f.dischargesWaterBasedOrNonToxicMudOrCuttings = .established ∧
        f.mudDischargeMeetsStateRules = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art367P3Model, prohibitedDrillingMudDischarge]
    simp [FactStatus.and_eq_established_iff, or_established_iff]
  · dsimp only [art367P3Model, mudCuttingsDischargeBreach]
    simp only [FactStatus.and_eq_established_iff, not_established_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h1, h2, h3⟩
    · rintro ⟨h1, h2, h3⟩
      exact ⟨⟨h1, h2⟩, h3⟩

/-! ## 第368条：海洋油气装备固体废物处置 -/

@[legal_model] structure OffshoreSolidWasteFacts where
  /-- 属于海洋油气装备及其有关海上设施。 -/
  offshoreOilGasEquipmentOrFacility : FactStatus
  /-- 向海域处置含油的工业固体废物。 -/
  disposesOilContainingIndustrialSolidWaste : FactStatus
  /-- 向海域处置其他固体废物。 -/
  disposesOtherSolidWaste : FactStatus
  /-- 造成海洋环境污染。 -/
  causesMarineEnvironmentalPollution : FactStatus

@[legal_model] def oilContainingSolidWasteDisposalProhibited
    (f : OffshoreSolidWasteFacts) : FactStatus :=
  f.offshoreOilGasEquipmentOrFacility.and
    f.disposesOilContainingIndustrialSolidWaste

@[legal_model] def otherSolidWastePollutionBreach
    (f : OffshoreSolidWasteFacts) : FactStatus :=
  f.offshoreOilGasEquipmentOrFacility.and
    (f.disposesOtherSolidWaste.and f.causesMarineEnvironmentalPollution)

@[legal_model] structure Art368Result where
  prohibitedOilContainingSolidWasteDisposal : FactStatus
  otherSolidWastePollutionBreach : FactStatus

@[legal_model] def art368Model :
    LegalModel (OffshoreSolidWasteFacts → Art368Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 368, "1"⟩,
        "海洋油气钻井平台（船）、生产生活平台、生产储卸装置等海洋油气装备及其有关海上设施，不得向海域处置含油的工业固体废物。处置其他固体废物，不得造成海洋环境污染。"⟩
     methods := [.literal]
     conclusion := "第368条禁止海洋油气装备及其有关海上设施向海域处置含油的工业固体废物，不设但书；处置其他固体废物不得造成海洋环境污染，以实际造成污染为违反要件。"
     scopeNote := "只判断两类固体废物处置规则；不判断固体废物属性鉴别、海洋环境污染认定标准或第367条污水排放规则。"
     assumptions := ["装备及设施属性、废物类别和是否造成污染由外部事实核定。"]
     externalFacts := ["是否属于海洋油气装备及其有关海上设施、是否处置含油工业固体废物、是否处置其他固体废物、是否造成海洋环境污染。"] },
   fun f =>
     { prohibitedOilContainingSolidWasteDisposal :=
         oilContainingSolidWasteDisposalProhibited f
       otherSolidWastePollutionBreach := otherSolidWastePollutionBreach f }⟩

theorem art368_iff (f : OffshoreSolidWasteFacts) :
    let r := art368Model.expected f
    (r.prohibitedOilContainingSolidWasteDisposal = .established ↔
      f.offshoreOilGasEquipmentOrFacility = .established ∧
        f.disposesOilContainingIndustrialSolidWaste = .established) ∧
    (r.otherSolidWastePollutionBreach = .established ↔
      f.offshoreOilGasEquipmentOrFacility = .established ∧
        f.disposesOtherSolidWaste = .established ∧
        f.causesMarineEnvironmentalPollution = .established) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art368Model, oilContainingSolidWasteDisposalProhibited]
    rw [FactStatus.and_eq_established_iff]
  · dsimp only [art368Model, otherSolidWastePollutionBreach]
    simp [FactStatus.and_eq_established_iff]

/-! ## 第369条：海上试油 -/

@[legal_model] structure OffshoreOilTrialFacts where
  /-- 进行海上试油。 -/
  offshoreOilTrialProduction : FactStatus
  /-- 确保油气充分燃烧。 -/
  ensuresOilGasFullyBurned : FactStatus
  /-- 将油和油性混合物排放入海。 -/
  dischargesOilOrOilyMixtureIntoSea : FactStatus

@[legal_model] def oilGasCombustionBreach (f : OffshoreOilTrialFacts) : FactStatus :=
  dutyBreach f.offshoreOilTrialProduction [f.ensuresOilGasFullyBurned]

@[legal_model] def oilOilyMixtureSeaDischargeProhibited
    (f : OffshoreOilTrialFacts) : FactStatus :=
  f.offshoreOilTrialProduction.and f.dischargesOilOrOilyMixtureIntoSea

@[legal_model] structure Art369Result where
  oilGasCombustionBreach : FactStatus
  oilOilyMixtureSeaDischargeProhibited : FactStatus

@[legal_model] def art369Model :
    LegalModel (OffshoreOilTrialFacts → Art369Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 369, "1"⟩,
        "海上试油时，应当确保油气充分燃烧，油和油性混合物不得排放入海。"⟩
     methods := [.literal]
     conclusion := "第369条以海上试油为触发，要求确保油气充分燃烧并绝对禁止将油和油性混合物排放入海；两项规则分别判断。"
     scopeNote := "只判断第369条试油义务；不判断“充分燃烧”的量化标准、排放检测方法或第367条其他排放规则。"
     assumptions := ["是否进行海上试油、是否确保充分燃烧、是否排放油或油性混合物由外部事实核定。"]
     externalFacts := ["是否进行海上试油、是否确保油气充分燃烧、是否将油和油性混合物排放入海。"] },
   fun f =>
     { oilGasCombustionBreach := oilGasCombustionBreach f
       oilOilyMixtureSeaDischargeProhibited := oilOilyMixtureSeaDischargeProhibited f }⟩

theorem art369_iff (f : OffshoreOilTrialFacts) :
    let r := art369Model.expected f
    (r.oilGasCombustionBreach = .established ↔
      f.offshoreOilTrialProduction = .established ∧
        f.ensuresOilGasFullyBurned = .negated) ∧
    (r.oilOilyMixtureSeaDischargeProhibited = .established ↔
      f.offshoreOilTrialProduction = .established ∧
        f.dischargesOilOrOilyMixtureIntoSea = .established) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art369Model, oilGasCombustionBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art369Model, oilOilyMixtureSeaDischargeProhibited]
    rw [FactStatus.and_eq_established_iff]

/-! ## 第370条：海洋油气勘探开发应急预案与备案 -/

@[legal_model] structure OffshoreOilEmergencyPlanFacts where
  /-- 勘探开发海洋油气资源。 -/
  exploresOrDevelopsOffshoreOilGas : FactStatus
  /-- 已按规定制定油气污染应急预案。 -/
  formulatesOilGasPollutionEmergencyPlanAsRequired : FactStatus
  /-- 已将应急预案报国务院生态环境主管部门海域派出机构备案。 -/
  filesEmergencyPlanWithDispatchingAgency : FactStatus

@[legal_model] def oilGasEmergencyPlanBreach
    (f : OffshoreOilEmergencyPlanFacts) : FactStatus :=
  dutyBreach f.exploresOrDevelopsOffshoreOilGas
    [f.formulatesOilGasPollutionEmergencyPlanAsRequired,
     f.filesEmergencyPlanWithDispatchingAgency]

@[legal_model] def art370Model :
    LegalModel (OffshoreOilEmergencyPlanFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 370, "1"⟩,
        "勘探开发海洋油气资源，应当按照规定制定油气污染应急预案，报国务院生态环境主管部门海域派出机构备案。"⟩
     methods := [.literal]
     conclusion := "第370条以勘探开发海洋油气资源为触发，要求按规定制定油气污染应急预案并向国务院生态环境主管部门海域派出机构备案；制定与备案两项义务任一已确定未履行即触发违反。"
     scopeNote := "只判断应急预案制定与备案义务；不判断预案内容、备案受理程序、备案是否构成批准或未备案的处罚。"
     assumptions := ["是否勘探开发海洋油气资源、是否按规定制定预案、是否报备案均由外部事实核定。"]
     externalFacts := ["是否勘探开发海洋油气资源、是否按规定制定油气污染应急预案、是否向国务院生态环境主管部门海域派出机构备案。"] },
   oilGasEmergencyPlanBreach⟩

theorem art370_iff (f : OffshoreOilEmergencyPlanFacts) :
    art370Model.expected f = .established ↔
      f.exploresOrDevelopsOffshoreOilGas = .established ∧
        (f.formulatesOilGasPollutionEmergencyPlanAsRequired = .negated ∨
          f.filesEmergencyPlanWithDispatchingAgency = .negated) := by
  dsimp only [art370Model, oilGasEmergencyPlanBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第372条：海洋倾倒废弃物评价程序、标准与可倾倒名录 -/

@[legal_model] structure DumpingEvaluationFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  stateCouncilEcologyDepartment : FactStatus
  /-- 已根据毒性、有毒物质含量和对海洋生态环境的影响程度制定评价程序和标准。 -/
  formulatesEvaluationProceduresAndStandards : FactStatus
  /-- 已制定可以向海洋倾倒的废弃物名录。 -/
  formulatesDumpableWasteList : FactStatus

@[legal_model] def evaluationStandardBreach (f : DumpingEvaluationFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDepartment
    [f.formulatesEvaluationProceduresAndStandards]

@[legal_model] def dumpableWasteListBreach (f : DumpingEvaluationFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDepartment [f.formulatesDumpableWasteList]

@[legal_model] def art372P1Model :
    LegalModel (DumpingEvaluationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 372, "1"⟩,
        "国务院生态环境主管部门根据废弃物的毒性、有毒物质含量和对海洋生态环境的影响程度，制定海洋倾倒废弃物评价程序和标准。"⟩
     methods := [.literal]
     conclusion := "第372条第1款要求国务院生态环境主管部门根据废弃物毒性、有毒物质含量和对海洋生态环境的影响程度制定海洋倾倒废弃物评价程序和标准；主体成立而未制定时触发违反。"
     scopeNote := "只判断第1款评价程序和标准制定职责；三项“根据”因素作为制定依据的外部核定内容，不判断其量化指标或具体程序文件。"
     assumptions := ["是否属于国务院生态环境主管部门、是否已依法定因素制定程序和标准由外部事实核定。"]
     externalFacts := ["主体是否属于国务院生态环境主管部门、是否已根据毒性、有毒物质含量和对海洋生态环境的影响程度制定评价程序和标准。"] },
   evaluationStandardBreach⟩

@[legal_model] def art372P2Model :
    LegalModel (DumpingEvaluationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 372, "2"⟩,
        "可以向海洋倾倒的废弃物名录，由国务院生态环境主管部门制定。"⟩
     methods := [.literal]
     conclusion := "第372条第2款要求国务院生态环境主管部门制定可以向海洋倾倒的废弃物名录；主体成立而未制定时触发违反。"
     scopeNote := "只判断第2款名录制定职责；不判断名录具体内容或未列入名录物质能否倾倒的后果。"
     assumptions := ["主体身份与名录是否制定由外部事实核定。"]
     externalFacts := ["主体是否属于国务院生态环境主管部门、是否制定可以向海洋倾倒的废弃物名录。"] },
   dumpableWasteListBreach⟩

theorem art372P1_iff (f : DumpingEvaluationFacts) :
    art372P1Model.expected f = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        f.formulatesEvaluationProceduresAndStandards = .negated := by
  dsimp only [art372P1Model, evaluationStandardBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art372P2_iff (f : DumpingEvaluationFacts) :
    art372P2Model.expected f = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        f.formulatesDumpableWasteList = .negated := by
  dsimp only [art372P2Model, dumpableWasteListBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第373条：海洋倾倒区规划与选划 -/

@[legal_model] structure DumpingAreaPlanningFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  stateCouncilEcologyDepartment : FactStatus
  /-- 会同国务院自然资源主管部门。 -/
  jointlyWithNaturalResourcesDepartment : FactStatus
  /-- 已编制全国海洋倾倒区规划。 -/
  preparesNationalDumpingAreaPlan : FactStatus
  /-- 已征求国务院交通运输、渔业渔政等有关部门和海警机构意见。 -/
  consultsRelevantDepartmentsAndCoastGuard : FactStatus
  /-- 已将规划报国务院批准。 -/
  submitsPlanToStateCouncilForApproval : FactStatus
  /-- 已根据全国海洋倾倒区规划选划。 -/
  selectsAccordingToPlan : FactStatus
  /-- 已及时选划海洋倾倒区。 -/
  selectsDumpingAreaTimely : FactStatus
  /-- 已按照科学、合理、经济、安全的原则选划。 -/
  followsStatutoryPrinciples : FactStatus
  /-- 已向社会公告。 -/
  announcesSelectionToSociety : FactStatus

@[legal_model] def planPreparationBreach (f : DumpingAreaPlanningFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDepartment
    [f.jointlyWithNaturalResourcesDepartment,
     f.preparesNationalDumpingAreaPlan,
     f.consultsRelevantDepartmentsAndCoastGuard,
     f.submitsPlanToStateCouncilForApproval]

@[legal_model] def areaSelectionBreach (f : DumpingAreaPlanningFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDepartment
    [f.selectsAccordingToPlan,
     f.selectsDumpingAreaTimely,
     f.followsStatutoryPrinciples,
     f.consultsRelevantDepartmentsAndCoastGuard,
     f.announcesSelectionToSociety]

@[legal_model] def art373P1Model :
    LegalModel (DumpingAreaPlanningFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 373, "1"⟩,
        "国务院生态环境主管部门会同国务院自然资源主管部门编制全国海洋倾倒区规划，并征求国务院交通运输、渔业渔政等有关部门和海警机构的意见，报国务院批准。"⟩
     methods := [.literal]
     conclusion := "第373条第1款要求国务院生态环境主管部门会同国务院自然资源主管部门编制全国海洋倾倒区规划，征求国务院交通运输、渔业渔政等有关部门和海警机构意见，并报国务院批准；四项程序义务任一已确定未履行即触发违反。"
     scopeNote := "只判断第1款规划编制、会商、征求意见和报批程序；不判断“等有关部门”的完整范围、规划内容、批准效力或第2款选划程序。"
     assumptions := ["主体身份、会同情况、编制、征求意见和报批事实由外部核定。"]
     externalFacts := ["主体是否属于国务院生态环境主管部门、是否会同国务院自然资源主管部门、是否编制全国海洋倾倒区规划、是否征求有关部门和海警机构意见、是否报国务院批准。"] },
   planPreparationBreach⟩

@[legal_model] def art373P2Model :
    LegalModel (DumpingAreaPlanningFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 373, "2"⟩,
        "国务院生态环境主管部门根据全国海洋倾倒区规划，按照科学、合理、经济、安全的原则及时选划海洋倾倒区，征求国务院交通运输、渔业渔政等有关部门和海警机构的意见，并向社会公告。"⟩
     methods := [.literal]
     conclusion := "第373条第2款要求国务院生态环境主管部门根据全国海洋倾倒区规划，按照科学、合理、经济、安全原则及时选划海洋倾倒区，征求有关部门和海警机构意见并向社会公告；依据、及时性、原则、征求意见与公告五项义务任一已确定未履行即触发违反。"
     scopeNote := "只判断第2款选划程序与原则义务；不判断“及时”时限、原则的具体权重、倾倒区技术标准或第374条使用状况评估。"
     assumptions := ["依据、时间、原则遵循、征求意见和公告事实由外部核定。"]
     externalFacts := ["主体是否属于国务院生态环境主管部门、是否根据全国海洋倾倒区规划选划、是否及时、是否遵循科学合理经济安全原则、是否征求有关部门和海警机构意见、是否向社会公告。"] },
   areaSelectionBreach⟩

theorem art373P1_iff (f : DumpingAreaPlanningFacts) :
    art373P1Model.expected f = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        (f.jointlyWithNaturalResourcesDepartment = .negated ∨
         f.preparesNationalDumpingAreaPlan = .negated ∨
         f.consultsRelevantDepartmentsAndCoastGuard = .negated ∨
         f.submitsPlanToStateCouncilForApproval = .negated) := by
  dsimp only [art373P1Model, planPreparationBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art373P2_iff (f : DumpingAreaPlanningFacts) :
    art373P2Model.expected f = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        (f.selectsAccordingToPlan = .negated ∨
         f.selectsDumpingAreaTimely = .negated ∨
         f.followsStatutoryPrinciples = .negated ∨
         f.consultsRelevantDepartmentsAndCoastGuard = .negated ∨
         f.announcesSelectionToSociety = .negated) := by
  dsimp only [art373P2Model, areaSelectionBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第374条：海洋倾倒区使用状况评估、处置与信息公开 -/

@[legal_model] structure DumpingAreaEvaluationFacts where
  /-- 主体属于国务院生态环境主管部门。 -/
  stateCouncilEcologyDepartment : FactStatus
  /-- 已组织开展海洋倾倒区使用状况评估。 -/
  undertakesUseStatusEvaluation : FactStatus
  /-- 评估结果要求调整、暂停使用或者封闭。 -/
  evaluationCallsForDisposition : FactStatus
  /-- 已实施调整、暂停使用或者封闭。 -/
  implementsAdjustSuspensionOrClosure : FactStatus
  /-- 已通报国务院有关部门、海警机构。 -/
  notifiesRelevantDepartmentsAndCoastGuard : FactStatus
  /-- 已向社会公开。 -/
  disclosesToSociety : FactStatus

@[legal_model] def areaEvaluationBreach (f : DumpingAreaEvaluationFacts) : FactStatus :=
  dutyBreach f.stateCouncilEcologyDepartment [f.undertakesUseStatusEvaluation]

@[legal_model] def areaDispositionBreach (f : DumpingAreaEvaluationFacts) : FactStatus :=
  dutyBreach
    (f.stateCouncilEcologyDepartment.and f.evaluationCallsForDisposition)
    [f.implementsAdjustSuspensionOrClosure]

@[legal_model] def areaDispositionInfoBreach (f : DumpingAreaEvaluationFacts) : FactStatus :=
  dutyBreach
    (f.stateCouncilEcologyDepartment.and f.implementsAdjustSuspensionOrClosure)
    [f.notifiesRelevantDepartmentsAndCoastGuard, f.disclosesToSociety]

@[legal_model] structure Art374P1Result where
  areaEvaluationBreach : FactStatus
  areaDispositionBreach : FactStatus

@[legal_model] def art374P1Model :
    LegalModel (DumpingAreaEvaluationFacts → Art374P1Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 374, "1"⟩,
        "国务院生态环境主管部门组织开展海洋倾倒区使用状况评估，根据评估结果予以调整、暂停使用或者封闭海洋倾倒区。"⟩
     methods := [.literal]
     conclusion := "第374条第1款要求国务院生态环境主管部门组织开展海洋倾倒区使用状况评估；评估结果要求调整、暂停使用或者封闭时，应实施相应处置；未组织评估或评估要求处置而未实施时触发违反。"
     scopeNote := "只判断评估组织义务及评估结果要求处置时的实施义务；不判断评估方法、何种评估结果对应调整、暂停或封闭的选择，也不判断具体处罚。"
     assumptions := ["主体身份、评估组织、评估结果是否要求处置及是否实施处置由外部事实核定。"]
     externalFacts := ["主体是否属于国务院生态环境主管部门、是否组织使用状况评估、评估结果是否要求调整暂停或封闭、是否实施相应处置。"] },
   fun f =>
     { areaEvaluationBreach := areaEvaluationBreach f
       areaDispositionBreach := areaDispositionBreach f }⟩

@[legal_model] def art374P2Model :
    LegalModel (DumpingAreaEvaluationFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 374, "2"⟩,
        "海洋倾倒区的调整、暂停使用和封闭情况，应当通报国务院有关部门、海警机构并向社会公开。"⟩
     methods := [.literal]
     conclusion := "第374条第2款以海洋倾倒区调整、暂停使用或者封闭为触发，要求通报国务院有关部门、海警机构并向社会公开；通报与公开任一已确定未履行即触发违反。"
     scopeNote := "只判断第2款通报与公开义务；不判断“国务院有关部门”的具体范围、公开方式与时限或第1款评估处置。"
     assumptions := ["是否实施调整暂停或封闭、是否通报、是否公开由外部事实核定。"]
     externalFacts := ["是否实施海洋倾倒区调整暂停或封闭、是否通报国务院有关部门和海警机构、是否向社会公开。"] },
   areaDispositionInfoBreach⟩

theorem art374P1_iff (f : DumpingAreaEvaluationFacts) :
    let r := art374P1Model.expected f
    (r.areaEvaluationBreach = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        f.undertakesUseStatusEvaluation = .negated) ∧
    (r.areaDispositionBreach = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        f.evaluationCallsForDisposition = .established ∧
        f.implementsAdjustSuspensionOrClosure = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art374P1Model, areaEvaluationBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art374P1Model, areaDispositionBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons, List.not_mem_nil,
      or_false]
    constructor
    · intro h
      rcases h with ⟨⟨hdept, hneed⟩, hnot⟩
      exact ⟨hdept, hneed, hnot⟩
    · intro h
      rcases h with ⟨hdept, hneed, hnot⟩
      exact ⟨⟨hdept, hneed⟩, hnot⟩

theorem art374P1_no_disposition_breach_when_not_required
    (f : DumpingAreaEvaluationFacts)
    (hdept : f.stateCouncilEcologyDepartment = .established)
    (hnot : f.implementsAdjustSuspensionOrClosure = .established)
    (hno : f.evaluationCallsForDisposition = .negated) :
    (art374P1Model.expected f).areaDispositionBreach = .negated := by
  dsimp only [art374P1Model, areaDispositionBreach]
  unfold dutyBreach
  simp [FactStatus.all, FactStatus.and, FactStatus.not, hdept, hnot, hno]

theorem art374P2_iff (f : DumpingAreaEvaluationFacts) :
    art374P2Model.expected f = .established ↔
      f.stateCouncilEcologyDepartment = .established ∧
        f.implementsAdjustSuspensionOrClosure = .established ∧
        (f.notifiesRelevantDepartmentsAndCoastGuard = .negated ∨
          f.disclosesToSociety = .negated) := by
  dsimp only [art374P2Model, areaDispositionInfoBreach]
  rw [dutyBreach_iff]
  simp only [FactStatus.and_eq_established_iff, negated_mem_cons, List.not_mem_nil,
    or_false]
  constructor
  · intro h
    rcases h with ⟨⟨hdept, himp⟩, hinfo⟩
    rcases hinfo with hnot | hdisc
    · exact ⟨hdept, himp, Or.inl hnot⟩
    · exact ⟨hdept, himp, Or.inr hdisc⟩
  · intro h
    rcases h with ⟨hdept, himp, hinfo⟩
    rcases hinfo with hnot | hdisc
    · exact ⟨⟨hdept, himp⟩, Or.inl hnot⟩
    · exact ⟨⟨hdept, himp⟩, Or.inr hdisc⟩

/-! ## 第375条：倾倒许可期限、区域、条件与在线监控 -/

@[legal_model] structure DumpingOperationFacts where
  /-- 属于获准和实施倾倒废弃物的单位。 -/
  permittedAndImplementingDumpingUnit : FactStatus
  /-- 到指定的区域进行倾倒。 -/
  dumpsAtDesignatedArea : FactStatus
  /-- 按照许可证注明的期限倾倒。 -/
  dumpsWithinPermitDeadline : FactStatus
  /-- 按照许可证注明的条件倾倒。 -/
  dumpsAccordingToPermitConditions : FactStatus
  /-- 属于倾倒作业船舶等载运工具。 -/
  dumpingOperationVesselOrConveyance : FactStatus
  /-- 已安装使用符合要求的海洋倾倒在线监控设备。 -/
  installsAndUsesCompliantOnlineMonitoringEquipment : FactStatus
  /-- 已与国务院生态环境主管部门监管系统联网。 -/
  connectsToSupervisorySystem : FactStatus

@[legal_model] def unitDumpingBreach (f : DumpingOperationFacts) : FactStatus :=
  dutyBreach f.permittedAndImplementingDumpingUnit
    [f.dumpsAtDesignatedArea, f.dumpsWithinPermitDeadline,
     f.dumpsAccordingToPermitConditions]

@[legal_model] def vesselOnlineMonitoringBreach (f : DumpingOperationFacts) : FactStatus :=
  dutyBreach f.dumpingOperationVesselOrConveyance
    [f.installsAndUsesCompliantOnlineMonitoringEquipment,
     f.connectsToSupervisorySystem]

@[legal_model] structure Art375Result where
  unitDumpingBreach : FactStatus
  vesselOnlineMonitoringBreach : FactStatus

@[legal_model] def art375Model :
    LegalModel (DumpingOperationFacts → Art375Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 375, "1"⟩,
        "获准和实施倾倒废弃物的单位，应当按照许可证注明的期限及条件，到指定的区域进行倾倒。倾倒作业船舶等载运工具应当安装使用符合要求的海洋倾倒在线监控设备，并与国务院生态环境主管部门监管系统联网。"⟩
     methods := [.literal]
     conclusion := "第375条要求获准和实施倾倒废弃物的单位按照许可证注明的期限及条件到指定区域倾倒；要求倾倒作业船舶等载运工具安装使用符合要求的海洋倾倒在线监控设备并与国务院生态环境主管部门监管系统联网。两类主体义务分别判断，任一已确定未履行即触发违反。"
     scopeNote := "只判断单位倾倒行为与船舶监控联网义务；不判断许可证具体内容、设备技术标准、联网验收或第376条报告义务。"
     assumptions := ["主体及工具身份、倾倒地点期限条件、设备安装联网情况由外部事实核定。"]
     externalFacts := ["是否属于获准和实施倾倒废弃物单位、是否到指定区域倾倒、是否在许可证期限内、是否符合许可证条件、是否属于倾倒作业船舶等载运工具、是否安装使用符合要求的在线监控设备、是否与监管系统联网。"] },
   fun f =>
     { unitDumpingBreach := unitDumpingBreach f
       vesselOnlineMonitoringBreach := vesselOnlineMonitoringBreach f }⟩

theorem art375_iff (f : DumpingOperationFacts) :
    let r := art375Model.expected f
    (r.unitDumpingBreach = .established ↔
      f.permittedAndImplementingDumpingUnit = .established ∧
        (f.dumpsAtDesignatedArea = .negated ∨
         f.dumpsWithinPermitDeadline = .negated ∨
         f.dumpsAccordingToPermitConditions = .negated)) ∧
    (r.vesselOnlineMonitoringBreach = .established ↔
      f.dumpingOperationVesselOrConveyance = .established ∧
        (f.installsAndUsesCompliantOnlineMonitoringEquipment = .negated ∨
         f.connectsToSupervisorySystem = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art375Model, unitDumpingBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art375Model, vesselOnlineMonitoringBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第376条：倾倒情况报告 -/

@[legal_model] structure DumpingReportingFacts where
  /-- 属于获准和实施倾倒废弃物的单位。 -/
  permittedAndImplementingDumpingUnit : FactStatus
  /-- 已按规定向颁发许可证的国务院生态环境主管部门海域派出机构报告倾倒情况。 -/
  reportsToIssuingSeaAreaAgencyAsRequired : FactStatus
  /-- 属于倾倒废弃物的船舶。 -/
  dumpingVessel : FactStatus
  /-- 已向驶出港的海事管理机构报告。 -/
  reportsToDeparturePortMaritimeAgency : FactStatus
  /-- 已向驶出港的海警机构报告。 -/
  reportsToDeparturePortCoastGuard : FactStatus

@[legal_model] def unitDumpingReportBreach (f : DumpingReportingFacts) : FactStatus :=
  dutyBreach f.permittedAndImplementingDumpingUnit
    [f.reportsToIssuingSeaAreaAgencyAsRequired]

@[legal_model] def vesselDumpingReportBreach (f : DumpingReportingFacts) : FactStatus :=
  dutyBreach f.dumpingVessel
    [f.reportsToDeparturePortMaritimeAgency, f.reportsToDeparturePortCoastGuard]

@[legal_model] structure Art376Result where
  unitDumpingReportBreach : FactStatus
  vesselDumpingReportBreach : FactStatus

@[legal_model] def art376Model :
    LegalModel (DumpingReportingFacts → Art376Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 376, "1"⟩,
        "获准和实施倾倒废弃物的单位，应当按照规定向颁发许可证的国务院生态环境主管部门海域派出机构报告倾倒情况。倾倒废弃物的船舶应当向驶出港的海事管理机构、海警机构报告。"⟩
     methods := [.literal]
     conclusion := "第376条要求获准和实施倾倒废弃物的单位按规定向颁发许可证的国务院生态环境主管部门海域派出机构报告倾倒情况；要求倾倒废弃物的船舶向驶出港的海事管理机构、海警机构报告。两类主体报告义务分别判断。"
     scopeNote := "只判断单位与船舶报告义务；不判断报告时限、格式、内容、电子方式或第375条监控联网义务。"
     assumptions := ["主体身份与报告事实由外部事实核定。"]
     externalFacts := ["是否属于获准和实施倾倒废弃物单位、是否按规定向颁发许可证海域派出机构报告、是否属于倾倒废弃物船舶、是否向驶出港海事管理机构报告、是否向驶出港海警机构报告。"] },
   fun f =>
     { unitDumpingReportBreach := unitDumpingReportBreach f
       vesselDumpingReportBreach := vesselDumpingReportBreach f }⟩

theorem art376_iff (f : DumpingReportingFacts) :
    let r := art376Model.expected f
    (r.unitDumpingReportBreach = .established ↔
      f.permittedAndImplementingDumpingUnit = .established ∧
        f.reportsToIssuingSeaAreaAgencyAsRequired = .negated) ∧
    (r.vesselDumpingReportBreach = .established ↔
      f.dumpingVessel = .established ∧
        (f.reportsToDeparturePortMaritimeAgency = .negated ∨
          f.reportsToDeparturePortCoastGuard = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art376Model, unitDumpingReportBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art376Model, vesselDumpingReportBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第377条：委托倾倒作业的核实、合同与监督 -/

@[legal_model] structure DumpingEntrustmentFacts where
  /-- 获准倾倒废弃物的单位委托实施废弃物海洋倾倒作业。 -/
  permittedUnitEntrustsDumping : FactStatus
  /-- 已核实受托单位主体资格。 -/
  verifiesSubjectQualification : FactStatus
  /-- 已核实受托单位技术能力。 -/
  verifiesTechnicalCapability : FactStatus
  /-- 已核实受托单位信用状况。 -/
  verifiesCreditStatus : FactStatus
  /-- 已依法签订书面合同。 -/
  signsWrittenContractAccordingToLaw : FactStatus
  /-- 已在合同中约定污染防治和生态保护要求。 -/
  stipulatesPollutionPreventionAndEcoProtectionRequirements : FactStatus
  /-- 已监督受托单位实施。 -/
  supervisesImplementation : FactStatus
  /-- 受托单位实施废弃物海洋倾倒作业。 -/
  entrustedUnitImplementsDumping : FactStatus
  /-- 受托单位依照法律法规规定履行污染防治和生态保护要求。 -/
  performsPerLawsAndRegulations : FactStatus
  /-- 受托单位依照合同约定履行污染防治和生态保护要求。 -/
  performsPerContract : FactStatus

@[legal_model] def entrustingUnitBreach (f : DumpingEntrustmentFacts) : FactStatus :=
  dutyBreach f.permittedUnitEntrustsDumping
    [f.verifiesSubjectQualification, f.verifiesTechnicalCapability,
     f.verifiesCreditStatus, f.signsWrittenContractAccordingToLaw,
     f.stipulatesPollutionPreventionAndEcoProtectionRequirements,
     f.supervisesImplementation]

@[legal_model] def entrustedUnitBreach (f : DumpingEntrustmentFacts) : FactStatus :=
  dutyBreach f.entrustedUnitImplementsDumping
    [f.performsPerLawsAndRegulations, f.performsPerContract]

@[legal_model] def art377P1Model :
    LegalModel (DumpingEntrustmentFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 377, "1"⟩,
        "获准倾倒废弃物的单位委托实施废弃物海洋倾倒作业的，应当对受托单位的主体资格、技术能力和信用状况进行核实，依法签订书面合同，在合同中约定污染防治和生态保护要求，并监督实施。"⟩
     methods := [.literal]
     conclusion := "第377条第1款以获准倾倒单位委托实施海洋倾倒作业为触发，要求核实受托单位主体资格、技术能力和信用状况，依法签订书面合同，在合同中约定污染防治和生态保护要求并监督实施；任一已确定未履行即触发违反。"
     scopeNote := "只判断委托单位六项义务；不判断核实方式与标准、书面合同形式要件或受托单位行政责任。"
     assumptions := ["委托事实、核实、签约、约定与监督情况由外部事实核定。"]
     externalFacts := ["是否获准倾倒单位委托实施倾倒作业、是否核实主体资格技术能力信用状况、是否依法签订书面合同、是否在合同中约定污染防治和生态保护要求、是否监督实施。"] },
   entrustingUnitBreach⟩

@[legal_model] def art377P2Model :
    LegalModel (DumpingEntrustmentFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 377, "2"⟩,
        "受托单位实施废弃物海洋倾倒作业，应当依照法律法规规定和合同约定，履行污染防治和生态保护要求。"⟩
     methods := [.literal]
     conclusion := "第377条第2款以受托单位实施废弃物海洋倾倒作业为触发，要求其依照法律法规规定和合同约定履行污染防治和生态保护要求；法律法规与合同两项依据义务任一已确定未履行即触发违反。"
     scopeNote := "只判断受托单位依法依约履行义务；不判断合同效力、法律法规具体内容或第1款委托单位义务。"
     assumptions := ["受托实施事实与依法依约履行情况由外部事实核定。"]
     externalFacts := ["受托单位是否实施废弃物海洋倾倒作业、是否依照法律法规规定履行污染防治和生态保护要求、是否依照合同约定履行污染防治和生态保护要求。"] },
   entrustedUnitBreach⟩

theorem art377P1_iff (f : DumpingEntrustmentFacts) :
    art377P1Model.expected f = .established ↔
      f.permittedUnitEntrustsDumping = .established ∧
        (f.verifiesSubjectQualification = .negated ∨
         f.verifiesTechnicalCapability = .negated ∨
         f.verifiesCreditStatus = .negated ∨
         f.signsWrittenContractAccordingToLaw = .negated ∨
         f.stipulatesPollutionPreventionAndEcoProtectionRequirements = .negated ∨
         f.supervisesImplementation = .negated) := by
  dsimp only [art377P1Model, entrustingUnitBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art377P2_iff (f : DumpingEntrustmentFacts) :
    art377P2Model.expected f = .established ↔
      f.entrustedUnitImplementsDumping = .established ∧
        (f.performsPerLawsAndRegulations = .negated ∨
          f.performsPerContract = .negated) := by
  dsimp only [art377P2Model, entrustedUnitBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第378条：海洋倾倒费与具体办法 -/

@[legal_model] structure DumpingFeeFacts where
  /-- 向海洋倾倒废弃物。 -/
  dumpsWasteIntoSea : FactStatus
  /-- 已按照国家规定缴纳倾倒费。 -/
  paysDumpingFeeAsRequiredByState : FactStatus
  /-- 主体属于国务院发展改革部门、财政部门及国务院生态环境主管部门。 -/
  stateCouncilDepartmentsQualify : FactStatus
  /-- 已制定倾倒费具体办法。 -/
  formulatesSpecificMeasures : FactStatus

@[legal_model] def dumpingFeePaymentBreach (f : DumpingFeeFacts) : FactStatus :=
  f.dumpsWasteIntoSea.and f.paysDumpingFeeAsRequiredByState.not

@[legal_model] def dumpingFeeMeasuresBreach (f : DumpingFeeFacts) : FactStatus :=
  dutyBreach f.stateCouncilDepartmentsQualify [f.formulatesSpecificMeasures]

@[legal_model] structure Art378Result where
  dumpingFeePaymentBreach : FactStatus
  dumpingFeeMeasuresBreach : FactStatus

@[legal_model] def art378Model :
    LegalModel (DumpingFeeFacts → Art378Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 378, "1"⟩,
        "向海洋倾倒废弃物，应当按照国家规定缴纳倾倒费。具体办法由国务院发展改革部门、财政部门会同国务院生态环境主管部门制定。"⟩
     methods := [.literal]
     conclusion := "第378条以向海洋倾倒废弃物为触发，要求按照国家规定缴纳倾倒费；并要求国务院发展改革部门、财政部门会同国务院生态环境主管部门制定具体办法。缴费义务与办法制定职责分别判断。"
     scopeNote := "只判断缴费义务与具体办法制定职责；不判断倾倒费费率、计费基准、缴纳期限、减免情形或收费主体具体分工。"
     assumptions := ["是否倾倒废弃物、是否缴费、有关部门身份及是否制定办法由外部事实核定。"]
     externalFacts := ["是否向海洋倾倒废弃物、是否按照国家规定缴纳倾倒费、主体是否属于国务院发展改革部门财政部门及国务院生态环境主管部门、是否制定具体办法。"] },
   fun f =>
     { dumpingFeePaymentBreach := dumpingFeePaymentBreach f
       dumpingFeeMeasuresBreach := dumpingFeeMeasuresBreach f }⟩

theorem art378_iff (f : DumpingFeeFacts) :
    let r := art378Model.expected f
    (r.dumpingFeePaymentBreach = .established ↔
      f.dumpsWasteIntoSea = .established ∧
        f.paysDumpingFeeAsRequiredByState = .negated) ∧
    (r.dumpingFeeMeasuresBreach = .established ↔
      f.stateCouncilDepartmentsQualify = .established ∧
        f.formulatesSpecificMeasures = .negated) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art378Model, dumpingFeePaymentBreach]
    rw [FactStatus.and_eq_established_iff, not_established_iff]
  · dsimp only [art378Model, dumpingFeeMeasuresBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第380条：船舶污染物排放、压载水处理与接收能力 -/

/-- 第380条第1款所列向海洋排放的污染物、废弃物、压载水和沉积物等类别；
`otherPollutant` 表示“废气等污染物”的“等”项开放类别，`unknown` 表示类别未核定。 -/
@[legal_model, legal_non_action] inductive ShipDischargedSubstance where
  | shipGarbage
  | domesticSewage
  | oilySewage
  | toxicHarmfulSewage
  | exhaustGas
  | waste
  | ballastWaterAndSediments
  | otherHarmfulSubstance
  | otherPollutant
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第380条第1款“废气等污染物”中“等”项其他污染物的开放类别"]
  ShipDischargedSubstance.otherPollutant
attribute [legal_auxiliary "排放物质类别尚未核定的证据状态"]
  ShipDischargedSubstance.unknown

@[legal_model] def dischargedShipSubstances : LegalModel (List ShipDischargedSubstance) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 380, "1"⟩,
        "在中华人民共和国管辖海域，任何船舶及有关作业不得违法向海洋排放船舶垃圾、生活污水、含油污水、含有毒有害物质污水、废气等污染物，废弃物，压载水和沉积物及其他有害物质。"⟩
     methods := [.literal]
     conclusion := "第380条第1款明列船舶垃圾、生活污水、含油污水、含有毒有害物质污水、废气、废弃物、压载水和沉积物及其他有害物质，并以“废气等污染物”保留其他污染物开放类别。"
     scopeNote := "只登记第1款明列类别及“等”项开放类别；不判断具体污染物鉴别标准、压载水处理技术或第2、3款义务。"
     externalFacts := ["拟排放物质属于第1款哪一类别或“等”项其他污染物。"] },
   [.shipGarbage, .domesticSewage, .oilySewage, .toxicHarmfulSewage,
     .exhaustGas, .waste, .ballastWaterAndSediments, .otherHarmfulSubstance]⟩

@[legal_model] def dischargedShipSubstanceMapping :
    LegalModel.EnumerationMapping dischargedShipSubstances :=
  { entries :=
      [("船舶垃圾", [.shipGarbage]),
       ("生活污水", [.domesticSewage]),
       ("含油污水", [.oilySewage]),
       ("含有毒有害物质污水", [.toxicHarmfulSewage]),
       ("废气", [.exhaustGas]),
       ("废弃物", [.waste]),
       ("压载水和沉积物", [.ballastWaterAndSediments]),
       ("其他有害物质", [.otherHarmfulSubstance])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def dischargedSubstanceStatus (k : ShipDischargedSubstance)
    (otherPollutantQualifies : FactStatus) : FactStatus :=
  match k with
  | .shipGarbage | .domesticSewage | .oilySewage | .toxicHarmfulSewage
  | .exhaustGas | .waste | .ballastWaterAndSediments | .otherHarmfulSubstance =>
      .established
  | .otherPollutant => otherPollutantQualifies
  | .unknown => .undetermined

@[legal_model] structure ShipDischargeFacts where
  /-- 处于中华人民共和国管辖海域。 -/
  inPrcJurisdictionalSeaArea : FactStatus
  /-- 属于船舶或者有关作业。 -/
  shipOrRelatedOperation : FactStatus
  /-- 向海洋排放物质。 -/
  dischargesSubstance : FactStatus
  /-- 排放物质类别。 -/
  substance : ShipDischargedSubstance
  /-- 属于“废气等污染物”中的“等”项其他污染物。 -/
  otherPollutantQualifies : FactStatus
  /-- 排放具有违法性。 -/
  illegalityEstablished : FactStatus
  /-- 属于船舶。 -/
  shipQualifies : FactStatus
  /-- 已按照国家规定采取有效措施对压载水和沉积物进行处理处置。 -/
  takesEffectiveMeasuresForBallastWaterAndSediments : FactStatus
  /-- 已严格防控引入外来有害生物。 -/
  strictlyPreventsIntroductionOfInvasiveAlienSpecies : FactStatus
  /-- 从事船舶污染物、废弃物接收和船舶清舱、洗舱作业活动。 -/
  engagesInReceivingOrTankCleaningOperations : FactStatus
  /-- 具备相应的接收处理能力。 -/
  hasCorrespondingReceivingAndTreatmentCapacity : FactStatus

@[legal_model] def illegalShipDischargeProhibited (f : ShipDischargeFacts) : FactStatus :=
  f.inPrcJurisdictionalSeaArea.and
    (f.shipOrRelatedOperation.and
      (f.dischargesSubstance.and
        (f.illegalityEstablished.and
          (dischargedSubstanceStatus f.substance f.otherPollutantQualifies))))

@[legal_model] def shipBallastWaterDutyBreach (f : ShipDischargeFacts) : FactStatus :=
  dutyBreach f.shipQualifies
    [f.takesEffectiveMeasuresForBallastWaterAndSediments,
     f.strictlyPreventsIntroductionOfInvasiveAlienSpecies]

@[legal_model] def shipReceptionCapacityBreach (f : ShipDischargeFacts) : FactStatus :=
  dutyBreach f.engagesInReceivingOrTankCleaningOperations
    [f.hasCorrespondingReceivingAndTreatmentCapacity]

@[legal_model] def art380P1Model :
    LegalModel (ShipDischargeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 380, "1"⟩,
        "在中华人民共和国管辖海域，任何船舶及有关作业不得违法向海洋排放船舶垃圾、生活污水、含油污水、含有毒有害物质污水、废气等污染物，废弃物，压载水和沉积物及其他有害物质。"⟩
     methods := [.literal]
     conclusion := "第380条第1款禁止在中华人民共和国管辖海域的船舶及有关作业违法向海洋排放船舶垃圾、生活污水、含油污水、含有毒有害物质污水、废气等污染物、废弃物、压载水和沉积物及其他有害物质；海域、主体、排放行为、物质类别和违法性须同时成立。"
     scopeNote := "“违法”为独立外部要件；不把一切排放行为当然认定为违法。不判断具体排放标准或第2、3款压载水处理与接收能力义务。"
     assumptions := ["海域范围、主体身份、排放物质类别及违法性由外部事实核定；“等”项其他污染物由外部事实认定。"]
     externalFacts := ["是否处于中华人民共和国管辖海域、是否属于船舶或有关作业、是否向海洋排放物质、物质类别、是否属于其他污染物、排放是否违法。"] },
   illegalShipDischargeProhibited⟩

@[legal_model] def art380P2Model :
    LegalModel (ShipDischargeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 380, "2"⟩,
        "船舶应当按照国家规定采取有效措施，对压载水和沉积物进行处理处置，严格防控引入外来有害生物。"⟩
     methods := [.literal]
     conclusion := "第380条第2款以船舶为义务主体，要求按照国家规定采取有效措施对压载水和沉积物进行处理处置，并严格防控引入外来有害生物；两项义务任一已确定未履行即触发违反。"
     scopeNote := "只判断第2款船舶压载水和沉积物义务；不判断国家规定的具体处理处置技术、外来有害生物名录或第1款排放禁止。"
     assumptions := ["船舶身份、措施采取与防控外来有害生物情况由外部事实核定。"]
     externalFacts := ["是否属于船舶、是否按照国家规定采取有效措施处理处置压载水和沉积物、是否严格防控引入外来有害生物。"] },
   shipBallastWaterDutyBreach⟩

@[legal_model] def art380P3Model :
    LegalModel (ShipDischargeFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 380, "3"⟩,
        "从事船舶污染物、废弃物接收和船舶清舱、洗舱作业活动的，应当具备相应的接收处理能力。"⟩
     methods := [.literal]
     conclusion := "第380条第3款以从事船舶污染物、废弃物接收和船舶清舱、洗舱作业活动为触发，要求具备相应的接收处理能力；不具备时触发违反。"
     scopeNote := "只判断第3款接收处理能力义务；不判断“相应”的能力标准、设施配置或作业许可。"
     assumptions := ["是否从事所列接收或清舱洗舱作业、是否具备相应接收处理能力由外部事实核定。"]
     externalFacts := ["是否从事船舶污染物废弃物接收或船舶清舱洗舱作业、是否具备相应的接收处理能力。"] },
   shipReceptionCapacityBreach⟩

theorem art380P1_iff (f : ShipDischargeFacts) :
    art380P1Model.expected f = .established ↔
      f.inPrcJurisdictionalSeaArea = .established ∧
      f.shipOrRelatedOperation = .established ∧
      f.dischargesSubstance = .established ∧
      f.illegalityEstablished = .established ∧
      ((f.substance = .shipGarbage ∨ f.substance = .domesticSewage ∨
        f.substance = .oilySewage ∨ f.substance = .toxicHarmfulSewage ∨
        f.substance = .exhaustGas ∨ f.substance = .waste ∨
        f.substance = .ballastWaterAndSediments ∨
        f.substance = .otherHarmfulSubstance) ∨
       (f.substance = .otherPollutant ∧ f.otherPollutantQualifies = .established)) := by
  dsimp only [art380P1Model, illegalShipDischargeProhibited,
    dischargedSubstanceStatus]
  cases f.substance <;>
    simp [FactStatus.and_eq_established_iff]

theorem art380P2_iff (f : ShipDischargeFacts) :
    art380P2Model.expected f = .established ↔
      f.shipQualifies = .established ∧
        (f.takesEffectiveMeasuresForBallastWaterAndSediments = .negated ∨
          f.strictlyPreventsIntroductionOfInvasiveAlienSpecies = .negated) := by
  dsimp only [art380P2Model, shipBallastWaterDutyBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art380P3_iff (f : ShipDischargeFacts) :
    art380P3Model.expected f = .established ↔
      f.engagesInReceivingOrTankCleaningOperations = .established ∧
        f.hasCorrespondingReceivingAndTreatmentCapacity = .negated := by
  dsimp only [art380P3Model, shipReceptionCapacityBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

/-! ## 第381条：船舶防污设备、检验与证书文书 -/

@[legal_model] structure ShipPollutionPreventionFacts where
  /-- 属于船舶。 -/
  shipQualifies : FactStatus
  /-- 已配备相应的防污设备和器材。 -/
  equipsCorrespondingAntiPollutionEquipmentAndMaterials : FactStatus
  /-- 船舶材料、结构、配备的防污设备和器材符合国家防治船舶污染海洋环境的规定。 -/
  materialsStructureEquipmentComplyWithStateRules : FactStatus
  /-- 经检验合格。 -/
  passesInspection : FactStatus
  /-- 已取得并持有防治海洋环境污染的证书与文书。 -/
  obtainsAndHoldsCertificatesAndDocuments : FactStatus
  /-- 进行涉及船舶污染物、压载水和沉积物等排放及操作。 -/
  conductsDischargeOrOperation : FactStatus
  /-- 已按照规定开展监测、监控。 -/
  conductsMonitoringAndControlAsRequired : FactStatus
  /-- 已如实记录并保存。 -/
  truthfullyRecordsAndPreserves : FactStatus

@[legal_model] def antiPollutionEquipmentBreach (f : ShipPollutionPreventionFacts) : FactStatus :=
  dutyBreach f.shipQualifies [f.equipsCorrespondingAntiPollutionEquipmentAndMaterials]

@[legal_model] def shipMaterialsInspectionBreach (f : ShipPollutionPreventionFacts) : FactStatus :=
  dutyBreach f.shipQualifies
    [f.materialsStructureEquipmentComplyWithStateRules, f.passesInspection]

@[legal_model] def certificateDocumentsBreach (f : ShipPollutionPreventionFacts) : FactStatus :=
  dutyBreach f.shipQualifies [f.obtainsAndHoldsCertificatesAndDocuments]

@[legal_model] def dischargeMonitoringRecordBreach
    (f : ShipPollutionPreventionFacts) : FactStatus :=
  dutyBreach (f.shipQualifies.and f.conductsDischargeOrOperation)
    [f.conductsMonitoringAndControlAsRequired, f.truthfullyRecordsAndPreserves]

@[legal_model] structure Art381P3Result where
  certificateDocumentsBreach : FactStatus
  dischargeMonitoringRecordBreach : FactStatus

@[legal_model] def art381P1Model :
    LegalModel (ShipPollutionPreventionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 381, "1"⟩,
        "船舶应当配备相应的防污设备和器材。"⟩
     methods := [.literal]
     conclusion := "第381条第1款以船舶为义务主体，要求配备相应的防污设备和器材；未配备时触发违反。"
     scopeNote := "只判断第1款配备义务；不判断“相应”的设备器材清单、数量标准或第2款检验、第3款证书文书。"
     assumptions := ["船舶身份及是否配备相应设备和器材由外部事实核定。"]
     externalFacts := ["是否属于船舶、是否配备相应的防污设备和器材。"] },
   antiPollutionEquipmentBreach⟩

@[legal_model] def art381P2Model :
    LegalModel (ShipPollutionPreventionFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 381, "2"⟩,
        "船舶的材料、结构、配备的防污设备和器材应当符合国家防治船舶污染海洋环境的规定，并经检验合格。"⟩
     methods := [.literal]
     conclusion := "第381条第2款以船舶为适用对象，要求船舶材料、结构、配备的防污设备和器材符合国家防治船舶污染海洋环境的规定并经验收合格；符合规定与检验合格两项任一已确定未满足即触发违反。"
     scopeNote := "只判断第2款符合规定与检验合格义务；不判断具体船舶技术规范、检验机构资质或检验程序。"
     assumptions := ["船舶身份、符合规定与检验合格情况由外部事实核定。"]
     externalFacts := ["是否属于船舶、材料结构设备器材是否符合国家防治船舶污染海洋环境规定、是否经检验合格。"] },
   shipMaterialsInspectionBreach⟩

@[legal_model] def art381P3Model :
    LegalModel (ShipPollutionPreventionFacts → Art381P3Result) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 381, "3"⟩,
        "船舶应当取得并持有防治海洋环境污染的证书与文书，进行涉及船舶污染物、压载水和沉积物等排放及操作，应当按照规定开展监测、监控，如实记录并保存。"⟩
     methods := [.literal]
     conclusion := "第381条第3款要求船舶取得并持有防治海洋环境污染的证书与文书；进行涉及船舶污染物、压载水和沉积物等排放及操作时，应按规定开展监测、监控并如实记录保存。证书文书义务与排放操作监测记录义务分别判断。"
     scopeNote := "只判断第3款证书文书持有与监测记录义务；不判断证书种类清单、监测技术标准、记录保存期限或第1、2款设备检验义务。"
     assumptions := ["船舶身份、证书文书持有、是否进行所列排放或操作、监测记录保存情况由外部事实核定。"]
     externalFacts := ["是否属于船舶、是否取得并持有防治海洋环境污染的证书与文书、是否进行涉及船舶污染物压载水和沉积物等排放及操作、是否按规定开展监测监控、是否如实记录并保存。"] },
   fun f =>
     { certificateDocumentsBreach := certificateDocumentsBreach f
       dischargeMonitoringRecordBreach := dischargeMonitoringRecordBreach f }⟩

theorem art381P1_iff (f : ShipPollutionPreventionFacts) :
    art381P1Model.expected f = .established ↔
      f.shipQualifies = .established ∧
        f.equipsCorrespondingAntiPollutionEquipmentAndMaterials = .negated := by
  dsimp only [art381P1Model, antiPollutionEquipmentBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art381P2_iff (f : ShipPollutionPreventionFacts) :
    art381P2Model.expected f = .established ↔
      f.shipQualifies = .established ∧
        (f.materialsStructureEquipmentComplyWithStateRules = .negated ∨
          f.passesInspection = .negated) := by
  dsimp only [art381P2Model, shipMaterialsInspectionBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

theorem art381P3_iff (f : ShipPollutionPreventionFacts) :
    let r := art381P3Model.expected f
    (r.certificateDocumentsBreach = .established ↔
      f.shipQualifies = .established ∧
        f.obtainsAndHoldsCertificatesAndDocuments = .negated) ∧
    (r.dischargeMonitoringRecordBreach = .established ↔
      f.shipQualifies = .established ∧
        f.conductsDischargeOrOperation = .established ∧
        (f.conductsMonitoringAndControlAsRequired = .negated ∨
          f.truthfullyRecordsAndPreserves = .negated)) := by
  refine ⟨?_, ?_⟩
  · dsimp only [art381P3Model, certificateDocumentsBreach]
    rw [dutyBreach_iff]
    simp only [negated_mem_cons, List.not_mem_nil, or_false]
  · dsimp only [art381P3Model, dischargeMonitoringRecordBreach]
    rw [dutyBreach_iff]
    simp only [FactStatus.and_eq_established_iff, negated_mem_cons, List.not_mem_nil,
      or_false, and_assoc]

/-! ## 第382条：船舶遵守海上交通安全规定与防止海难污染 -/

@[legal_model] structure ShipMaritimeSafetyFacts where
  /-- 属于船舶。 -/
  shipQualifies : FactStatus
  /-- 遵守海上交通安全法律法规的规定。 -/
  compliesWithMaritimeTrafficSafetyRules : FactStatus
  /-- 防止因碰撞、触礁、搁浅、火灾、爆炸等引起的海难事故造成海洋环境污染。 -/
  preventsMaritimeCasualtyMarinePollution : FactStatus

@[legal_model] def shipMaritimeSafetyBreach (f : ShipMaritimeSafetyFacts) : FactStatus :=
  dutyBreach f.shipQualifies
    [f.compliesWithMaritimeTrafficSafetyRules,
     f.preventsMaritimeCasualtyMarinePollution]

@[legal_model] def art382Model :
    LegalModel (ShipMaritimeSafetyFacts → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 382, "1"⟩,
        "船舶应当遵守海上交通安全法律法规的规定，防止因碰撞、触礁、搁浅、火灾或者爆炸等引起的海难事故，造成海洋环境污染。"⟩
     methods := [.literal]
     conclusion := "第382条以船舶为义务主体，要求遵守海上交通安全法律法规的规定，并防止因碰撞、触礁、搁浅、火灾、爆炸等引起的海难事故造成海洋环境污染；两项义务任一已确定未履行即触发违反。"
     scopeNote := "只判断遵守海上交通安全规定与防止海难事故造成海洋环境污染义务；不判断“等”项事故原因、因果关系的技术鉴定、行政处罚或民事责任。"
     assumptions := ["船舶身份、遵守交通法规情况与防止海难污染情况由外部事实核定；事故原因是否属于所列或“等”项由外部核定。"]
     externalFacts := ["是否属于船舶、是否遵守海上交通安全法律法规规定、是否防止因碰撞触礁搁浅火灾爆炸等引起的海难事故造成海洋环境污染。"] },
   shipMaritimeSafetyBreach⟩

theorem art382_iff (f : ShipMaritimeSafetyFacts) :
    art382Model.expected f = .established ↔
      f.shipQualifies = .established ∧
        (f.compliesWithMaritimeTrafficSafetyRules = .negated ∨
          f.preventsMaritimeCasualtyMarinePollution = .negated) := by
  dsimp only [art382Model, shipMaritimeSafetyBreach]
  rw [dutyBreach_iff]
  simp only [negated_mem_cons, List.not_mem_nil, or_false]

end CnLaw.Semantics.Ecology.EcologicalCode.MarinePollutionSupp
