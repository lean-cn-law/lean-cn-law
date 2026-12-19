import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》固体废物污染防治专章语义模块

《中华人民共和国生态环境法典》（`cn_07_001`）自 2026-08-15 起施行。
本模块依据 `OFFICIAL_EXCERPTS.md`（lexifina/china-law@8cfb75c）逐字核验并建模
固体废物污染防治分编的下列条款：

- 第464条：分编适用范围，并体系衔接第486条的海域、放射性、液态废物与废水边界；
- 第465条：固体废物定义、法律行政法规纳入管理以及两类例外；
- 第466条：减量化、资源化和无害化原则与六环节全过程管控；
- 第468条第2至4款：贮存、利用、处置三类活动的法定定义；
- 第475条：产生至处置六环节主体的防污染措施义务与擅自处置禁止；
- 第480条：收集至处置五环节主体的设施、设备、场所管理维护义务；
- 第481条：特别保护区域内特定集中设施、场所和生活垃圾填埋场的禁建规则。

共同口径：事实状态沿用 `FactStatus`，未查明保留 `undetermined`，不当作否定；
模型只核各条所列积极条件或禁止要件，不推定行政许可、行政处罚、民事责任或
跨条竞合结论。所有条文均按同一施行版本逐字引用，未采用旧法或草案文本。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.SolidWaste
open CnLaw CnLaw.Organization

/-! ## 法源原文（逐字引用 `OFFICIAL_EXCERPTS.md`） -/

@[legal_source] def art464 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 464, "1"⟩
  quotation := "本分编适用于固体废物污染的防治。"

@[legal_source] def art465 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 465, "1"⟩
  quotation := "本法所称固体废物，是指在生产、生活和其他活动中产生的丧失原有利用价值或者虽未丧失利用价值但是被抛弃或者放弃的固态、半固态和置于容器中的气态的物品、物质以及法律、行政法规规定纳入固体废物管理的物品、物质。经无害化加工处理，并且符合强制性国家产品质量标准，不会危害公众健康和生态安全，或者根据固体废物鉴别标准和鉴别程序认定为不属于固体废物的除外。"

@[legal_source] def art466 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 466, "1"⟩
  quotation := "固体废物污染防治坚持减量化、资源化和无害化的原则，加强产生、收集、贮存、运输、利用、处置等全过程管控。"

@[legal_source] def art468p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 468, "2"⟩
  quotation := "贮存固体废物，是指将固体废物临时置于特定设施或者场所中的活动。"

@[legal_source] def art468p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 468, "3"⟩
  quotation := "利用固体废物，是指将固体废物直接作为替代原材料或者燃料使用、从固体废物中提取物质作为原材料或者燃料的活动。"

@[legal_source] def art468p4 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 468, "4"⟩
  quotation := "处置固体废物，是指将固体废物焚烧和用其他改变固体废物的物理、化学、生物特性的方法，达到减少已产生的固体废物数量、缩小固体废物体积、减少或者消除其危险成分的活动，或者将固体废物最终置于符合生态环境保护规定要求的填埋场的活动。"

@[legal_source] def art475 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 475, "1"⟩
  quotation := "产生、收集、贮存、运输、利用、处置固体废物的单位和其他生产经营者，应当采取防扬散、防流失、防渗漏或者其他防止污染环境的措施，不得擅自倾倒、堆放、丢弃、抛撒、遗撒或者焚烧固体废物。"

@[legal_source] def art480 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 480, "1"⟩
  quotation := "收集、贮存、运输、利用、处置固体废物的单位和其他生产经营者，应当加强对相关设施、设备和场所的管理和维护，保证其正常运行和使用。"

@[legal_source] def art481 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 481, "1"⟩
  quotation := "在生态保护红线区域、永久基本农田集中区域和其他需要特别保护的区域，禁止建设工业固体废物、建筑垃圾、危险废物集中贮存、利用、处置的设施、场所和生活垃圾填埋场。"

@[legal_source] def art486p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 486, "1"⟩
  quotation := "固体废物污染海洋的防治和放射性固体废物污染的防治不适用本分编。"

@[legal_source] def art486p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 486, "2"⟩
  quotation := "液态废物污染的防治适用本分编，但是排入水体的废水污染的防治不适用本分编。"

/-! ## 三值逻辑证明辅助 -/

@[legal_auxiliary "三值逻辑析取达致成立的通用判定，仅用于证明，不构成具体法律规则"]
theorem fact_or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑合取达致否定的通用判定，仅用于证明，不构成具体法律规则"]
theorem fact_and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定达致成立的通用判定，仅用于证明，不构成具体法律规则"]
theorem fact_not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑合取的常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_and_negated_left (a : FactStatus) :
    FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑合取的常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_and_negated_right (a : FactStatus) :
    a.and FactStatus.negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_not_established : FactStatus.established.not = .negated := rfl

@[legal_auxiliary "三值逻辑常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_not_undetermined : FactStatus.undetermined.not = .undetermined := rfl

@[legal_auxiliary "三值逻辑常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_and_established_undetermined :
    FactStatus.established.and FactStatus.undetermined = .undetermined := rfl

@[legal_auxiliary "三值逻辑常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_or_established_left (a : FactStatus) :
    FactStatus.established.or a = .established := by
  cases a <;> rfl

@[legal_auxiliary "三值逻辑常量化简，仅用于证明，不构成具体法律规则"]
theorem fact_or_established_right (a : FactStatus) :
    a.or FactStatus.established = .established := by
  cases a <;> rfl

/-! ## 第464条：分编适用范围及其第486条边界 -/

/-- 固废分编可能面对的环境污染防治事项。`otherPollution` 表示固废污染防治以外的
其他污染事项；各构造子描述事项的法律属性，而非具体物质名称。 -/
@[legal_model, legal_non_action] inductive ChapterSubject where
  | solidWaste
  | liquidWaste
  | marineSolidWaste
  | radioactiveSolidWaste
  | wastewaterIntoWater
  | otherPollution
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第464条与第486条未列举的其他污染事项，仅用于刻画分编适用范围外情形"]
  ChapterSubject.otherPollution

/-- 第464条正面规定本分编适用于固体废物污染防治；第486条进一步排除污染海洋的
固体废物、放射性固体废物和排入水体的废水，同时将液态废物纳入本分编。 -/
@[legal_model] def chapterScope :
    LegalModel (ChapterSubject → FactStatus) :=
  ⟨{ source := art464
     methods := [.literal, .systematic]
     supporting :=
       [⟨art486p1, .relatedProvision,
          "同版第486条第1款排除固体废物污染海洋的防治和放射性固体废物污染的防治。"⟩,
        ⟨art486p2, .relatedProvision,
          "同版第486条第2款纳入液态废物污染的防治，排除排入水体的废水污染的防治。"⟩]
     conclusion := "固体废物污染防治和液态废物污染防治适用本分编；污染海洋的固体废物、放射性固体废物、排入水体的废水以及其他污染事项不适用本分编。"
     scopeNote := "仅判断事项是否落入本分编适用范围；不判断某一具体活动是否已构成污染、是否取得许可或应适用哪一具体罚则。"
     assumptions := ["以事项类别而非物质名称区分适用边界；海洋、放射性、废水和液态废物的具体识别由外部事实核定。"]
     externalFacts := ["待判断事项属于固体废物、液态废物、污染海洋的固体废物、放射性固体废物、排入水体的废水或其他污染中的哪一法定类别。"] },
   fun s =>
     match s with
     | .solidWaste => .established
     | .liquidWaste => .established
     | .marineSolidWaste => .negated
     | .radioactiveSolidWaste => .negated
     | .wastewaterIntoWater => .negated
     | .otherPollution => .negated⟩

@[legal_model] def listedChapterSubjects : LegalModel (List ChapterSubject) :=
  ⟨chapterScope.reading,
    [.solidWaste, .liquidWaste, .marineSolidWaste, .radioactiveSolidWaste,
      .wastewaterIntoWater]⟩

@[legal_model] def chapterSubjectMapping :
    LegalModel.EnumerationMapping listedChapterSubjects :=
  ⟨[("固体废物", [.solidWaste]),
     ("液态废物", [.liquidWaste]),
     ("固体废物污染海洋", [.marineSolidWaste]),
     ("放射性固体废物", [.radioactiveSolidWaste]),
     ("排入水体的废水", [.wastewaterIntoWater])],
    by decide, by decide, by decide, by decide⟩

theorem chapterScope_spec (s : ChapterSubject) :
    (chapterScope.expected s = .established ↔
      s = .solidWaste ∨ s = .liquidWaste) ∧
    (chapterScope.expected s = .negated ↔
      s = .marineSolidWaste ∨ s = .radioactiveSolidWaste ∨
        s = .wastewaterIntoWater ∨ s = .otherPollution) := by
  cases s <;> decide

/-! ## 第465条：固体废物定义与两类例外 -/

/-- 第465条判断所需的外部事实。`statutorilyIncluded` 对应法律、行政法规规定
纳入固体废物管理的独立情形；两类例外分别保留三要件无害化加工路径与鉴别程序路径。 -/
@[legal_model] structure WasteFacts where
  producedInActivities : FactStatus
  lostOriginalValue : FactStatus
  discardedOrAbandoned : FactStatus
  physicalForm : FactStatus
  statutorilyIncluded : FactStatus
  harmlessProcessing : FactStatus
  meetsMandatoryQualityStandard : FactStatus
  noHarmToPublicHealthAndEcology : FactStatus
  identifiedNotSolidWaste : FactStatus
  deriving DecidableEq, Repr

/-- 基础列入条件为「生产、生活和其他活动中产生 + 丧失价值或抛弃放弃 + 固态、半固态
或置于容器中的气态」或者「法律、行政法规规定纳入固体废物管理」；两类例外均成立时
否定固体废物属性。 -/
@[legal_model] def solidWasteDefinition :
    LegalModel (WasteFacts → FactStatus) :=
  ⟨{ source := art465
     methods := [.literal, .systematic]
     conclusion := "在生产和生活等活动中产生、丧失原有利用价值或被抛弃放弃且具有法定物理形态的物品物质，以及法律行政法规规定纳入固体废物管理的物品物质，属于固体废物；经无害化加工并符合强制性产品质量标准且不危害公众健康和生态安全，或者依鉴别标准和程序认定不属于固体废物的，除外。"
     scopeNote := "仅核第465条定义与例外；不判断具体鉴别标准、鉴别程序、强制性产品质量标准内容或危险废物名录。"
     assumptions := ["「虽未丧失利用价值但是被抛弃或者放弃」与「丧失原有利用价值」在二值实质条件上合并为择一，三值输入下抛弃或放弃已证实即可满足价值要件，不因价值是否丧失未查明而悬置。" ]
     externalFacts := ["产生活动属性、价值丧失或抛弃放弃事实、物理形态、法律行政法规纳入管理情况、无害化加工、强制性国家产品质量标准符合性、公众健康和生态安全影响、鉴别标准与程序结论。"] },
   fun x =>
     let producedWaste := x.producedInActivities.and
       ((x.lostOriginalValue.or x.discardedOrAbandoned).and x.physicalForm)
     let includedWaste := x.statutorilyIncluded
     let base := producedWaste.or includedWaste
     let excluded :=
       (x.harmlessProcessing.and
         (x.meetsMandatoryQualityStandard.and x.noHarmToPublicHealthAndEcology)).or
         x.identifiedNotSolidWaste
     base.and excluded.not⟩

theorem solidWaste_established_iff (x : WasteFacts) :
    solidWasteDefinition.expected x = .established ↔
      (((x.producedInActivities = .established ∧
          (x.lostOriginalValue = .established ∨
            x.discardedOrAbandoned = .established)) ∧
          x.physicalForm = .established) ∨
        x.statutorilyIncluded = .established) ∧
      ((x.harmlessProcessing = .negated ∨
          x.meetsMandatoryQualityStandard = .negated ∨
          x.noHarmToPublicHealthAndEcology = .negated) ∧
        x.identifiedNotSolidWaste = .negated) := by
  simp only [solidWasteDefinition, FactStatus.and_eq_established_iff,
    FactStatus.or_eq_negated_iff, fact_or_eq_established_iff,
    fact_and_eq_negated_iff, fact_not_eq_established_iff]
  simp [and_assoc]

/-- 三要件无害化加工路径任一要件成立时，例外成立，不再要求鉴别程序结论否定。 -/
theorem solidWaste_harmless_route (x : WasteFacts)
    (h1 : x.harmlessProcessing = .established)
    (h2 : x.meetsMandatoryQualityStandard = .established)
    (h3 : x.noHarmToPublicHealthAndEcology = .established) :
    solidWasteDefinition.expected x = .negated := by
  have hexcluded :
      (x.harmlessProcessing.and
        (x.meetsMandatoryQualityStandard.and x.noHarmToPublicHealthAndEcology)).or
        x.identifiedNotSolidWaste = .established := by
    simp [h1, h2, h3, FactStatus.and, FactStatus.or]
  simp only [solidWasteDefinition]
  rw [hexcluded, fact_not_established]
  exact fact_and_negated_right _

/-- 依鉴别标准和鉴别程序认定不属于固体废物的，直接发生定义除外效果。 -/
theorem solidWaste_identified_not_waste (x : WasteFacts)
    (h : x.identifiedNotSolidWaste = .established) :
    solidWasteDefinition.expected x = .negated := by
  have hexcluded :
      (x.harmlessProcessing.and
        (x.meetsMandatoryQualityStandard.and x.noHarmToPublicHealthAndEcology)).or
        x.identifiedNotSolidWaste = .established := by
    simp only [h]
    exact fact_or_established_right _
  simp only [solidWasteDefinition]
  rw [hexcluded, fact_not_established]
  exact fact_and_negated_right _

/-- 即使不具备生产活动、价值丧失和物理形态要件，法律、行政法规纳入固体废物管理的
物品、物质仍可独立成立基础列入条件。 -/
theorem solidWaste_statutory_inclusion (x : WasteFacts)
    (hinc : x.statutorilyIncluded = .established)
    (hex : (x.harmlessProcessing = .negated ∨
        x.meetsMandatoryQualityStandard = .negated ∨
        x.noHarmToPublicHealthAndEcology = .negated) ∧
      x.identifiedNotSolidWaste = .negated) :
    solidWasteDefinition.expected x = .established := by
  rw [solidWaste_established_iff]
  exact ⟨Or.inr hinc, hex⟩

/-- 基础条件已经成立，但三要件无害化路径中有一项未查明且鉴别程序未认定排除时，
固体废物属性保持未定。 -/
theorem solidWaste_unverified_exclusion (x : WasteFacts)
    (hbase :
      ((x.producedInActivities = .established ∧
          (x.lostOriginalValue = .established ∨
            x.discardedOrAbandoned = .established)) ∧
          x.physicalForm = .established) ∨
        x.statutorilyIncluded = .established)
    (h1 : x.harmlessProcessing = .established)
    (h2 : x.meetsMandatoryQualityStandard = .undetermined)
    (h3 : x.noHarmToPublicHealthAndEcology = .established)
    (h4 : x.identifiedNotSolidWaste = .negated) :
    solidWasteDefinition.expected x = .undetermined := by
  have hbaseEstablished :
      (x.producedInActivities.and
          ((x.lostOriginalValue.or x.discardedOrAbandoned).and x.physicalForm)).or
        x.statutorilyIncluded = .established := by
    rw [fact_or_eq_established_iff]
    rcases hbase with h | h
    · left
      rw [FactStatus.and_eq_established_iff]
      refine ⟨h.1.1, ?_⟩
      rw [FactStatus.and_eq_established_iff, fact_or_eq_established_iff]
      exact ⟨h.1.2, h.2⟩
    · exact Or.inr h
  have hexcluded :
      (x.harmlessProcessing.and
          (x.meetsMandatoryQualityStandard.and x.noHarmToPublicHealthAndEcology)).or
        x.identifiedNotSolidWaste = .undetermined := by
    simp [h1, h2, h3, h4, FactStatus.and, FactStatus.or]
  simp only [solidWasteDefinition]
  rw [hbaseEstablished, hexcluded, fact_not_undetermined]
  exact fact_and_established_undetermined

/-! ## 第466条：三项原则与全过程管控 -/

/-- 减量化、资源化、无害化三项原则的落实状态。 -/
@[legal_model] structure ThreePrinciples where
  reduction : FactStatus
  resourceUtilization : FactStatus
  harmlessness : FactStatus
  deriving DecidableEq, Repr

/-- 产生、收集、贮存、运输、利用、处置六个环节的全过程管控状态。 -/
@[legal_model] structure FullProcessControl where
  generation : FactStatus
  collection : FactStatus
  storage : FactStatus
  transport : FactStatus
  utilization : FactStatus
  disposal : FactStatus
  deriving DecidableEq, Repr

/-- 第466条描述减量化、资源化、无害化原则与六环节全过程管控的覆盖情况。
全部落实为 established；明确有一项未落实为 negated；只有事实未核定时为 undetermined。
这里的 negated 只表示原则或环节的覆盖不完整，不是本条违法成立，也不直接对应罚则。 -/
@[legal_model] def principleAndProcess :
    LegalModel (ThreePrinciples → FullProcessControl → FactStatus) :=
  ⟨{ source := art466
     methods := [.literal]
     conclusion := "本条表述固体废物污染防治坚持减量化、资源化和无害化的原则，并加强产生、收集、贮存、运输、利用、处置等全过程管控。模型仅描述三项原则与明示六环节的覆盖状态：全部落实为 established；明确有一项未落实为 negated；只有事实未核定时为 undetermined。这里的 negated 只表示原则或环节的覆盖不完整，不是本条违法成立，也不直接对应罚则。"
     scopeNote := "仅作原则与全过程管控的覆盖描述，不把原则直接转换为具体排放限值、处罚要件、行政责任或刚性违法推定；也不判断各环节措施是否实际充分履行。不以「等」外发明新环节，也不否定「等」的概括外延。"
     assumptions := ["以有限六环节表示原文「产生、收集、贮存、运输、利用、处置等」的明示范围；未另造「等」外的新环节，也不据此否定「等」可能涵盖的其他环节。", "原则条款的规范强度不同于具体义务条款；覆盖不完整不等于本条违法成立。"]
     externalFacts := ["三项原则在具体活动中的实际落实情况；六个环节是否已采取管控措施。"] },
   fun p f =>
     let principles :=
       p.reduction.and (p.resourceUtilization.and p.harmlessness)
     let process :=
       f.generation.and (f.collection.and (f.storage.and
         (f.transport.and (f.utilization.and f.disposal))))
     principles.and process⟩

theorem principleAndProcess_iff (p : ThreePrinciples) (f : FullProcessControl) :
    principleAndProcess.expected p f = .established ↔
      p.reduction = .established ∧
      p.resourceUtilization = .established ∧
      p.harmlessness = .established ∧
      f.generation = .established ∧
      f.collection = .established ∧
      f.storage = .established ∧
      f.transport = .established ∧
      f.utilization = .established ∧
      f.disposal = .established := by
  simp [principleAndProcess, FactStatus.and_eq_established_iff]
  simp [and_assoc]

/-- 任一环节明确未落实时，覆盖状态为 negated。该 negated 只表示覆盖不完整，
不是本条违法成立，也不直接对应罚则。 -/
theorem principleAndProcess_missing_stage
    (p : ThreePrinciples) (f : FullProcessControl)
    (h : f.transport = .negated) :
    principleAndProcess.expected p f = .negated := by
  simp only [principleAndProcess]
  rw [h]
  simp [fact_and_negated_left, fact_and_negated_right]

/-- 原则与六环节中某一环节管控情况未查明的，覆盖完整性保持未定。 -/
theorem principleAndProcess_unknown_stage
    (p : ThreePrinciples) (f : FullProcessControl)
    (hp : p = ⟨.established, .established, .established⟩)
    (hf : f = ⟨.established, .established, .established, .undetermined,
      .established, .established⟩) :
    principleAndProcess.expected p f = .undetermined := by
  subst p
  subst f
  decide

/-! ## 第468条第2至4款：贮存、利用、处置的定义 -/

/-- 贮存须同时具备「临时」与「置于特定设施或者场所」两项要素。 -/
@[legal_model] def storageDefinition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art468p2
     methods := [.literal]
     conclusion := "贮存是临时将固体废物置于特定设施或者场所的活动，须同时满足临时性与特定设施、场所两项要素。"
     scopeNote := "仅判断第468条第2款的贮存定义，不判断贮存设施是否达标、是否取得许可或是否构成违法倾倒。"
     externalFacts := ["活动是否具有临时性；是否将固体废物置于特定设施或者场所。"] },
   fun temporary specificPlace => temporary.and specificPlace⟩

theorem storage_iff (temporary specificPlace : FactStatus) :
    storageDefinition.expected temporary specificPlace = .established ↔
      temporary = .established ∧ specificPlace = .established := by
  simp [storageDefinition, FactStatus.and_eq_established_iff]

/-- 利用包括直接作为替代原材料或燃料使用，以及从固体废物中提取物质作为原材料
或燃料两类路径。 -/
@[legal_model] def utilizationDefinition :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art468p3
     methods := [.literal]
     conclusion := "将固体废物直接作为替代原材料或者燃料使用，或者从固体废物中提取物质作为原材料或者燃料，任一情形即构成利用。"
     scopeNote := "仅判断第468条第3款的利用定义，不判断综合利用产品是否符合标准、用途是否合规或是否属于资源化产品。"
     externalFacts := ["是否将固体废物直接作为替代原材料或者燃料使用；是否从固体废物中提取物质作为原材料或者燃料。"] },
   fun directUse extraction => directUse.or extraction⟩

theorem utilization_iff (directUse extraction : FactStatus) :
    utilizationDefinition.expected directUse extraction = .established ↔
      directUse = .established ∨ extraction = .established := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [utilizationDefinition, hor]

/-- 处置事实输入。前三个效果要件表示焚烧或其他改变理化生物特性的方法达到的
法定效果；`finalCompliantLandfill` 表示最终置于符合生态环境保护规定要求的填埋场。 -/
@[legal_model] structure DisposalFacts where
  incineration : FactStatus
  otherPropertyChange : FactStatus
  reducesQuantity : FactStatus
  reducesVolume : FactStatus
  eliminatesHazard : FactStatus
  finalCompliantLandfill : FactStatus
  deriving DecidableEq, Repr

/-- 第468条第4款区分「焚烧或其他改变理化生物特性方法并达到减量、减容或减害
效果」与「最终安全填埋」两条处置路径。 -/
@[legal_model] def disposalDefinition :
    LegalModel (DisposalFacts → FactStatus) :=
  ⟨{ source := art468p4
     methods := [.literal]
     conclusion := "焚烧或者以其他改变物理、化学、生物特性的方法达到减少数量、缩小体积、减少或者消除危险成分之一的效果，或者最终置于符合生态环境保护规定要求的填埋场，任一情形构成处置。"
     scopeNote := "仅判断第468条第4款的处置定义；不判断焚烧设施是否达标、填埋场是否符合具体标准或是否取得经营许可。"
     assumptions := ["焚烧与改变理化生物特性的其他方法按原文并列表述处理为择一方法路径；减量、减容、减害三项效果亦按并列择一处理。"]
     externalFacts := ["是否采用焚烧或其他改变理化生物特性的方法；是否实际达到减少数量、缩小体积、减少或者消除危险成分的效果；是否最终置于符合生态环境保护规定要求的填埋场。"] },
   fun x =>
     let method := x.incineration.or x.otherPropertyChange
     let effect :=
       x.reducesQuantity.or (x.reducesVolume.or x.eliminatesHazard)
     (method.and effect).or x.finalCompliantLandfill⟩

theorem disposal_established_iff (x : DisposalFacts) :
    disposalDefinition.expected x = .established ↔
      (((x.incineration = .established ∨
          x.otherPropertyChange = .established) ∧
        (x.reducesQuantity = .established ∨
          x.reducesVolume = .established ∨
          x.eliminatesHazard = .established)) ∨
        x.finalCompliantLandfill = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [disposalDefinition, FactStatus.and_eq_established_iff, hor]

/-- 最终置于符合规定的填埋场本身足以构成处置，无须另行证明焚烧或减量效果。 -/
theorem disposal_landfill_route (x : DisposalFacts)
    (h : x.finalCompliantLandfill = .established) :
    disposalDefinition.expected x = .established := by
  simp only [disposalDefinition]
  rw [h]
  exact fact_or_established_right _

/-! ## 第475条：六环节防污染措施义务与擅自处置禁止 -/

/-- 第475条的主体、六类活动、防治措施和擅自处置行为事实。 -/
@[legal_model] structure PollutionPreventionFacts where
  unitOrOtherBusiness : FactStatus
  generation : FactStatus
  collection : FactStatus
  storage : FactStatus
  transport : FactStatus
  utilization : FactStatus
  disposal : FactStatus
  dustPrevention : FactStatus
  lossPrevention : FactStatus
  leakagePrevention : FactStatus
  otherPrevention : FactStatus
  unauthorized : FactStatus
  dump : FactStatus
  pile : FactStatus
  discard : FactStatus
  scatter : FactStatus
  spill : FactStatus
  incinerate : FactStatus
  deriving DecidableEq, Repr

/-- 第475条同时约束产生至处置六环节的单位和其他生产经营者。输出依次为
义务主体范围、防治措施是否满足、擅自处置禁止是否被违反。 -/
@[legal_model] def pollutionPrevention :
    LegalModel (PollutionPreventionFacts → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := art475
     methods := [.literal, .systematic]
     supporting :=
       [⟨art466, .relatedProvision,
          "同版第466条将产生、收集、贮存、运输、利用、处置列为全过程管控环节。"⟩]
     conclusion := "产生、收集、贮存、运输、利用、处置固体废物的单位和其他生产经营者均属本条义务主体；应采取防扬散、防流失、防渗漏或者其他防止污染环境的措施，且不得擅自倾倒、堆放、丢弃、抛撒、遗撒或者焚烧固体废物。"
     scopeNote := "仅核第475条主体范围、防治措施覆盖和擅自处置禁止；不判断具体许可、处罚幅度、民事责任或第480条设施管理义务。"
     assumptions := ["防扬散、防流失、防渗漏与其他防止污染环境措施按原文并列择一处理；具体废物种类和场所是否要求全部采取三项措施，留待法学复核。" ]
     externalFacts := ["主体是否为单位或其他生产经营者；从事哪一环节；是否采取各类防治措施；处置行为是否未经有权许可或授权；实施哪一处置行为。"] },
   fun x =>
     let covered := x.unitOrOtherBusiness.and
       (x.generation.or (x.collection.or (x.storage.or
         (x.transport.or (x.utilization.or x.disposal)))))
     let measures :=
       x.dustPrevention.or (x.lossPrevention.or
         (x.leakagePrevention.or x.otherPrevention))
     let prohibitedAct :=
       x.dump.or (x.pile.or (x.discard.or (x.scatter.or
         (x.spill.or x.incinerate))))
     (covered, covered.and measures,
       covered.and (x.unauthorized.and prohibitedAct))⟩

theorem pollutionPrevention_scope_iff (x : PollutionPreventionFacts) :
    (pollutionPrevention.expected x).1 = .established ↔
      x.unitOrOtherBusiness = .established ∧
      (x.generation = .established ∨ x.collection = .established ∨
        x.storage = .established ∨ x.transport = .established ∨
        x.utilization = .established ∨ x.disposal = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [pollutionPrevention, FactStatus.and_eq_established_iff, hor]

theorem pollutionPrevention_measure_iff (x : PollutionPreventionFacts) :
    (pollutionPrevention.expected x).2.1 = .established ↔
      (pollutionPrevention.expected x).1 = .established ∧
      (x.dustPrevention = .established ∨ x.lossPrevention = .established ∨
        x.leakagePrevention = .established ∨ x.otherPrevention = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [pollutionPrevention, FactStatus.and_eq_established_iff, hor]

theorem pollutionPrevention_violation_iff (x : PollutionPreventionFacts) :
    (pollutionPrevention.expected x).2.2 = .established ↔
      (pollutionPrevention.expected x).1 = .established ∧
      x.unauthorized = .established ∧
      (x.dump = .established ∨ x.pile = .established ∨ x.discard = .established ∨
        x.scatter = .established ∨ x.spill = .established ∨
        x.incinerate = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [pollutionPrevention, FactStatus.and_eq_established_iff, hor]

/-- 经授权或未查明是否擅自时，即使实施了处置行为，也不能依第475条擅自处置禁止
直接认定违反；是否违反其他规范另核。 -/
theorem pollutionPrevention_authorized_exception (x : PollutionPreventionFacts)
    (h : x.unauthorized = .negated) :
    (pollutionPrevention.expected x).2.2 = .negated := by
  simp only [pollutionPrevention]
  rw [h, fact_and_negated_left]
  exact fact_and_negated_right _

/-! ## 第480条：五环节设施、设备、场所管理维护 -/

/-- 第480条义务主体及五类活动、三类对象管理维护和正常运行使用事实。 -/
@[legal_model] structure FacilityOperator where
  unitOrOtherBusiness : FactStatus
  collection : FactStatus
  storage : FactStatus
  transport : FactStatus
  utilization : FactStatus
  disposal : FactStatus
  facilityMaintained : FactStatus
  equipmentMaintained : FactStatus
  siteMaintained : FactStatus
  normalOperationOrUse : FactStatus
  deriving DecidableEq, Repr

/-- 第480条限于收集、贮存、运输、利用、处置五类活动的单位和其他生产经营者；
输出依次为义务范围与管理维护要求是否满足。 -/
@[legal_model] def facilityMaintenance :
    LegalModel (FacilityOperator → FactStatus × FactStatus) :=
  ⟨{ source := art480
     methods := [.literal]
     conclusion := "收集、贮存、运输、利用、处置固体废物的单位和其他生产经营者均属义务主体，应加强对相关设施、设备和场所的管理和维护，保证其正常运行和使用。"
     scopeNote := "仅判断第480条主体范围与管理维护要求；不判断具体维护标准、正常运行技术认定或行政责任。该条未列举「产生」活动，不能从第468条定义或第475条主体范围当然补入。"
     assumptions := ["设施、设备、场所三类对象均须管理和维护，其正常运行和使用作为独立的保证结果要件。"]
     externalFacts := ["主体是否为单位或其他生产经营者；从事哪一环节；设施、设备和场所管理维护情况及是否正常运行和使用。"] },
   fun x =>
     let covered := x.unitOrOtherBusiness.and
       (x.collection.or (x.storage.or (x.transport.or
         (x.utilization.or x.disposal))))
     let maintained :=
       x.facilityMaintained.and (x.equipmentMaintained.and
         (x.siteMaintained.and x.normalOperationOrUse))
     (covered, covered.and maintained)⟩

theorem facilityMaintenance_scope_iff (x : FacilityOperator) :
    (facilityMaintenance.expected x).1 = .established ↔
      x.unitOrOtherBusiness = .established ∧
      (x.collection = .established ∨ x.storage = .established ∨
        x.transport = .established ∨ x.utilization = .established ∨
        x.disposal = .established) := by
  have hor : ∀ a b : FactStatus,
      a.or b = .established ↔ a = .established ∨ b = .established := by
    intro a b; cases a <;> cases b <;> decide
  simp [facilityMaintenance, FactStatus.and_eq_established_iff, hor]

theorem facilityMaintenance_performance_iff (x : FacilityOperator) :
    (facilityMaintenance.expected x).2 = .established ↔
      (facilityMaintenance.expected x).1 = .established ∧
      x.facilityMaintained = .established ∧
      x.equipmentMaintained = .established ∧
      x.siteMaintained = .established ∧
      x.normalOperationOrUse = .established := by
  simp [facilityMaintenance, FactStatus.and_eq_established_iff]

/-- 仅从事产生活动的经营者不落入第480条明文列举的五类活动，设施管理义务
不能仅由本条触发；其他条款是否另设义务不在本模型内。 -/
theorem facilityMaintenance_generation_only (x : FacilityOperator)
    (h : x = ⟨.established, .negated, .negated, .negated, .negated,
      .negated, .established, .established, .established, .established⟩) :
    (facilityMaintenance.expected x).1 = .negated := by
  subst x
  simp [facilityMaintenance, FactStatus.and, FactStatus.or]

/-! ## 第481条：特别保护区域禁建特定集中设施和生活垃圾填埋场 -/

/-- 第481条列举的特别保护区域类别，以及用于开放兜底的「其他区域」。
`otherArea` 是否属于「需要特别保护的区域」由外部核定事实决定。 -/
@[legal_model, legal_non_action] inductive AreaKind where
  | ecologicalRedLine
  | permanentBasicFarmlandCluster
  | otherArea
  | generalArea
  deriving DecidableEq, Repr

attribute [legal_auxiliary "需另行核定是否属于第481条「其他需要特别保护的区域」的其余区域输入，非法条直接明列的区域名称"]
  AreaKind.otherArea
attribute [legal_auxiliary "第481条特别保护区域范围之外的其余区域，仅用于检验本条禁止边界"]
  AreaKind.generalArea

/-- 第481条禁止建设的设施、场所类型；`otherFacility` 表示未落入该条明列范围
的其他设施，仅在检验本条禁止边界时使用。 -/
@[legal_model, legal_non_action] inductive FacilityKind where
  | industrialSolidWasteCentral
  | constructionWasteCentral
  | hazardousWasteCentral
  | domesticWasteLandfill
  | otherFacility
  deriving DecidableEq, Repr

attribute [legal_auxiliary "第481条明列四类以外的其他设施、场所，仅用于检验本条禁止边界"]
  FacilityKind.otherFacility

/-- 第481条禁建规则：仅在法定特别保护区域与法定明列设施类型同时成立时触发；
`otherArea` 的特别保护属性须由外部核定，未查明时保持未定。 -/
@[legal_model] def constructionBan :
    LegalModel (AreaKind → FactStatus → FacilityKind → FactStatus) :=
  ⟨{ source := art481
     methods := [.literal]
     conclusion := "在生态保护红线区域、永久基本农田集中区域和其他经核定需要特别保护的区域，禁止建设工业固体废物、建筑垃圾、危险废物集中贮存、利用、处置的设施、场所和生活垃圾填埋场；一般区域或明列范围外的其他设施不触发本条禁止。"
     scopeNote := "仅判断第481条禁建规则是否触发；不判断建设项目是否已取得规划、环评或施工许可，不判断处罚，也不把「禁止建设」反推为其他区域或其他设施当然允许。"
     assumptions := ["工业固体废物、建筑垃圾、危险废物三类设施、场所须具有集中贮存、利用或处置属性；生活垃圾填埋场按原文独立列举。"]
     externalFacts := ["具体区域是否属于生态保护红线区域、永久基本农田集中区域，或其他需要特别保护的区域；拟建设施、场所是否属于法定明列类型；是否属于集中贮存、利用、处置设施或场所。"] },
   fun area otherSpecialDesignated facility =>
     let areaStatus : FactStatus :=
       match area with
       | .ecologicalRedLine => FactStatus.established
       | .permanentBasicFarmlandCluster => FactStatus.established
       | .otherArea => otherSpecialDesignated
       | .generalArea => FactStatus.negated
     let facilityStatus : FactStatus :=
       match facility with
       | .industrialSolidWasteCentral => FactStatus.established
       | .constructionWasteCentral => FactStatus.established
       | .hazardousWasteCentral => FactStatus.established
       | .domesticWasteLandfill => FactStatus.established
       | .otherFacility => FactStatus.negated
     areaStatus.and facilityStatus⟩

@[legal_model] def listedAreas : LegalModel (List AreaKind) :=
  ⟨constructionBan.reading, [.ecologicalRedLine, .permanentBasicFarmlandCluster]⟩

@[legal_model] def areaKindMapping : LegalModel.EnumerationMapping listedAreas :=
  ⟨[("生态保护红线区域", [.ecologicalRedLine]),
     ("永久基本农田集中区域", [.permanentBasicFarmlandCluster])],
    by decide, by decide, by decide, by decide⟩

@[legal_model] def listedFacilityKinds : LegalModel (List FacilityKind) :=
  ⟨constructionBan.reading,
    [.industrialSolidWasteCentral, .constructionWasteCentral,
      .hazardousWasteCentral, .domesticWasteLandfill]⟩

@[legal_model] def facilityKindMapping :
    LegalModel.EnumerationMapping listedFacilityKinds :=
  ⟨[("工业固体废物", [.industrialSolidWasteCentral]),
     ("建筑垃圾", [.constructionWasteCentral]),
     ("危险废物", [.hazardousWasteCentral]),
     ("生活垃圾填埋场", [.domesticWasteLandfill])],
    by decide, by decide, by decide, by decide⟩

theorem constructionBan_iff (a : AreaKind) (designated : FactStatus)
    (f : FacilityKind) :
    constructionBan.expected a designated f = .established ↔
      ((a = .ecologicalRedLine ∨ a = .permanentBasicFarmlandCluster ∨
          (a = .otherArea ∧ designated = .established)) ∧
        (f = .industrialSolidWasteCentral ∨
          f = .constructionWasteCentral ∨
          f = .hazardousWasteCentral ∨
          f = .domesticWasteLandfill)) := by
  cases a <;> cases f <;> cases designated <;> simp [constructionBan, FactStatus.and]

theorem constructionBan_otherArea (designated : FactStatus) (f : FacilityKind)
    (hf : f = .industrialSolidWasteCentral ∨
      f = .constructionWasteCentral ∨
      f = .hazardousWasteCentral ∨
      f = .domesticWasteLandfill) :
    constructionBan.expected .otherArea designated f = designated := by
  rcases hf with rfl | rfl | rfl | rfl <;>
    simp [constructionBan, FactStatus.and_established]

theorem constructionBan_generalArea (designated : FactStatus) (f : FacilityKind) :
    constructionBan.expected .generalArea designated f = .negated := by
  cases f <;> simp [constructionBan, FactStatus.and]

theorem constructionBan_otherFacility (a : AreaKind) (designated : FactStatus) :
    constructionBan.expected a designated .otherFacility = .negated := by
  cases a <;> simp [constructionBan, fact_and_negated_right]

/-! ## 合成对照与版本定位检查 -/

example :
    chapterScope.expected .solidWaste = .established ∧
    chapterScope.expected .liquidWaste = .established ∧
    chapterScope.expected .marineSolidWaste = .negated ∧
    chapterScope.expected .radioactiveSolidWaste = .negated ∧
    chapterScope.expected .wastewaterIntoWater = .negated ∧
    chapterScope.expected .otherPollution = .negated := by
  simp [chapterScope]

example :
    storageDefinition.expected .established .negated = .negated ∧
    utilizationDefinition.expected .negated .established = .established ∧
    disposalDefinition.expected
      ⟨.negated, .negated, .negated, .negated, .negated, .established⟩ = .established := by
  simp [storageDefinition, utilizationDefinition, disposalDefinition,
    FactStatus.and, FactStatus.or]

example :
    (facilityMaintenance.expected
      ⟨.established, .established, .negated, .negated, .negated, .negated,
       .established, .established, .established, .established⟩).1 = .established ∧
    (facilityMaintenance.expected
      ⟨.established, .negated, .negated, .negated, .negated, .negated,
       .established, .established, .established, .established⟩).1 = .negated := by
  simp [facilityMaintenance, FactStatus.and, FactStatus.or]

example :
    constructionBan.expected .ecologicalRedLine .negated .domesticWasteLandfill =
      .established ∧
    constructionBan.expected .otherArea .undetermined .hazardousWasteCentral =
      .undetermined ∧
    constructionBan.expected .generalArea .established .industrialSolidWasteCentral =
      .negated := by
  simp [constructionBan, FactStatus.and]

-- 对照双语映射的条款顺序，防止法源定位错移。
example :
    [art464, art465, art466, art468p2, art468p3, art468p4, art475, art480,
      art481, art486p1, art486p2].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(.ordinary 464, "1"), (.ordinary 465, "1"), (.ordinary 466, "1"),
      (.ordinary 468, "2"), (.ordinary 468, "3"), (.ordinary 468, "4"),
      (.ordinary 475, "1"), (.ordinary 480, "1"), (.ordinary 481, "1"),
      (.ordinary 486, "1"), (.ordinary 486, "2")] := by
  simp [art464, art465, art466, art468p2, art468p3, art468p4, art475,
    art480, art481, art486p1, art486p2]

end CnLaw.Semantics.Ecology.EcologicalCode.SolidWaste
