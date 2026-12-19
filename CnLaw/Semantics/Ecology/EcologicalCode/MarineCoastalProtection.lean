import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 中华人民共和国生态环境法典（2026-03-12 通过，2026-08-15 施行）· 海洋、海岸线与海岛生态保护

官方法源：生态环境部《中华人民共和国生态环境法典》发布文本（2026-04-16 发布，
https://ecro.mee.gov.cn/fgbz/fl/202604/t20260416_1148993.html）；
仓库固定镜像 `lexifina/china-law@8cfb75cfc5` 的 `法律/生态环境法典/第0734条.md` 至
`第0745条.md` 与本模块引文逐字核对一致。第1242条规定本法自2026-08-15起施行，
同时废止《海洋环境保护法》等十部法律；本模块只建模《生态环境法典》本身，不追溯形式化已废止单行法。

## 阅读导航与建模范围
本模块集中于第七百三十四至七百四十五条中具有可判定边界、义务/禁止结构或转致边界的规则：
1. **第739条第1款、第3款**：沿海省、自治区、直辖市人民政府划定并发布严格保护岸线范围的
   权限与确认条件；自然岸线禁止“违法占用、损害”，保留合法性要件，不将“禁止占用、损害”
   误读为绝对禁止；
2. **第740条第2款**：禁止毁坏海岸防护设施、沿海防护林、沿海城镇园林和绿地四类对象的
   绝对文义禁止，并逐项映射四类受保护对象；
3. **第743条第1款**：转致《中华人民共和国海岛保护法》等法律法规，模型只承载外部核定结果，
   不对被转致法律作实体判断；
4. **第743条第2款**：开发海岛及周围海域资源的“采取严格生态保护措施”义务，以及不得造成
   海岛地形、岸滩、植被、海岛周围海域生态环境损害的禁止，四项对象逐项判定；
5. **第743条第3款**：自然保护区内海岛海岸线改变、海岛周边海域红树林砍伐以及采挖、破坏
   珊瑚和珊瑚礁三项禁止及其各自的对象/地域条件；
6. **第744条第1款、第2款**：有居民海岛开发建设的守法与生态系统保护义务；未经批准利用的
   无居民海岛维持现状义务；可利用无居民海岛开发利用遵守国土空间规划、采取严格生态保护
   措施并避免生态系统破坏的义务；
7. **第745条**：涉海洋生态环境保护国际条约与本法规定不同时的适用规则，以及声明保留条款例外。

未逐条建模部分及理由：第734、737、741条属原则性、重点保护事项或鼓励性规范，缺少可直接
判定的义务/禁制边界；第735、736、742条主要规定部门职责、监测与灾害应对，其中“必要应对
措施”等概念开放且缺少明确触发边界，暂不将其强作可判定规则；第738条海洋生物多样性条款
涉及开放保护体系与科学论证，留待后续专题结合配套规范另核。第739条第2款、第740条第1款
所列海岸线分类保护、岸线修复、海岸建筑退缩线、海岸防护设施建设等政府措施，均以“加强”
“科学合理”“因地制宜”等开放性要求表述，本模块仅保留其与第1款、第2款禁令的体系关联，不对
裁量基准作具体化。

## 术语作用域与建模边界
- “自然岸线”“严格保护岸线”“海岸建筑退缩线”“无居民海岛”“可利用无居民海岛”“有居民海岛”
  “自然保护区内海岛”“海岛周围海域”“土地利用/国土空间规划”等概念，本法条文未在本模块内
  给出定义；模型以外部核定的事实状态输入，不擅自限定为某一具体名录或测绘口径。
- “违法占用、损害自然岸线”中的“违法”是法定要件。取得合法审批、依法划定使用范围等是否
  构成合法化事由，属于外部事实核定；事实不足时保持 `.undetermined`，不推定为违法，也不
  推定为合法。
- 第743条第1款转致《海岛保护法》等法律法规，模型不代替被转致法律判断其规定的具体义务
  与责任。仓库现有《海岛保护法》专题亦独立建模，二者法源不同、互不替代。
- 第743条第3款“禁止采挖、破坏珊瑚和珊瑚礁”一句未另写“自然保护区内”等地域限定，本模块
  不为该句附加条文未写的地点条件；其具体对象与行为事实由外部核定。
- 本模块不涵盖《生态环境法典》污染防治编的海洋污染规则、海域使用管理、渔业捕捞许可、
  自然保护地体系或罚款计算；与第1217条等罚则的衔接仅作外部复核提示，不在本模块裁量处罚。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.MarineCoastalProtection
open CnLaw CnLaw.Organization CnLaw.Semantics

/-! ## 版别与法源身份 -/

/-- 《生态环境法典》单一现行版别身份；通过日与施行日分列。 -/
inductive Revision where
  | adopted2026
  deriving DecidableEq, Repr

/-- 固定文本摘要摘自仓库语料目录（`corpus/catalog/mirror_8cfb75c.json`），
施行起点 20260815 取自第1242条；通过日 2026-03-12 取自官方法律发布页。 -/
@[legal_auxiliary "生态环境法典固定文本摘要与整法施行起点，个案适用与过渡规则另查"]
def edition : Edition.Version :=
  ⟨"cn_07_001", "lexifina/china-law@8cfb75cf/法律/生态环境法典",
   "3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6", 20260815, none⟩

@[legal_edition_family]
def family : Edition.Family Revision :=
  let r : Edition.Reference := ⟨edition.instrument, "2026-03-12"⟩
  ⟨r.instrument, [(.adopted2026, ⟨r, "中华人民共和国生态环境法典"⟩)], by decide, by decide,
   by decide, by decide, [(.adopted2026, ⟨r, edition⟩)]⟩

/-! ## 第739条 — 严格保护岸线范围与自然岸线禁令 -/

@[legal_source] def art739p1 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 739 "1"
  quotation := "国家严格保护海洋自然岸线，建立健全自然岸线控制制度。沿海省、自治区、直辖市人民政府负责划定严格保护岸线的范围并发布。"

@[legal_source] def art739p3 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 739 "3"
  quotation := "禁止违法占用、损害自然岸线。"

/-- 第739条第1款法定划定并发布严格保护岸线范围的主体类别；
非沿海省级人民政府的机关不属本款法定主体。 -/
@[legal_model, legal_non_action] inductive CoastlineDelimiter where
  | coastalProvincialGovernment
  | otherStateOrgan
  deriving DecidableEq, Repr

attribute [legal_auxiliary "非第739条第1款法定划定并发布主体，用于核对法无授权不可为的边界"]
  CoastlineDelimiter.otherStateOrgan

@[legal_model] def art739Delimiters : LegalModel (List CoastlineDelimiter) :=
  ⟨{ source := art739p1
     methods := [.literal]
     conclusion := "第739条第1款将严格保护岸线范围的划定并发布职责赋予沿海省、自治区、直辖市人民政府。"
     scopeNote := "仅列明本款法定主体，不推断该政府可再授权其他机关代行划定并发布。"
     externalFacts := ["实际作出划定并发布行为的机关身份。"] },
   [.coastalProvincialGovernment]⟩

@[legal_model] def art739DelimiterMapping :
    LegalModel.EnumerationMapping art739Delimiters :=
  { entries := [("沿海省、自治区、直辖市人民政府", [.coastalProvincialGovernment])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 按第739条第1款确认岸线段落是否落入“严格保护岸线范围”。
只有沿海省、自治区、直辖市人民政府既已划定又已发布时，方确认该范围成立；
非沿海省级人民政府机关作出的划定发布不产生本款确认效果；任一事实未核定则待定。 -/
@[legal_model] def strictProtectedScopeConfirmed (delimiter : CoastlineDelimiter)
    (delimited published : FactStatus) : FactStatus :=
  match delimiter with
  | .coastalProvincialGovernment => delimited.and published
  | .otherStateOrgan => .negated

@[legal_model] def art739p1Model :
    LegalModel (CoastlineDelimiter → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art739p1
     methods := [.literal, .systematic]
     conclusion := "严格保护岸线范围须由沿海省、自治区、直辖市人民政府划定并发布；其他机关不能依本款确认该范围。"
     scopeNote := "仅判断第739条第1款下严格保护岸线范围的形式确认；不判断某一自然岸线段是否属于该范围，也不决定海岸建筑退缩线或海砂禁令。"
     supporting := [⟨art739p3, .relatedProvision, "第3款针对自然岸线的禁止另以合法性为要件，与本款范围确认不同。"⟩]
     externalFacts := ["划定主体身份、是否已划定范围、是否已发布及具体岸线段是否位于该范围内。"] },
   strictProtectedScopeConfirmed⟩

/-- 第739条第3款明列的“占用”“损害”两类行为。 -/
@[legal_model, legal_action] inductive CoastlineConduct where
  | occupy
  | damage
  deriving DecidableEq, Repr

@[legal_model] def art739p3Conducts : LegalModel (List CoastlineConduct) :=
  ⟨{ source := art739p3
     methods := [.literal]
     conclusion := "第739条第3款明列占用、损害自然岸线两类禁止行为。"
     scopeNote := "仅列明两类行为；不将其他未明列行为自动纳入本款禁止。" },
   [.occupy, .damage]⟩

@[legal_model] def art739p3ConductMapping :
    LegalModel.EnumerationMapping art739p3Conducts :=
  { entries := [("占用", [.occupy]), ("损害", [.damage])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def coastlineActionAdapter :
    LegalModel (CoastlineConduct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art739p3
     methods := [.literal]
     conclusion := "占用自然岸线归入侵占类抽象动作，损害自然岸线归入改变类抽象动作。"
     scopeNote := "仅作共享动作词汇适配，不决定行为是否违法。" },
   fun
     | .occupy => [.encroach]
     | .damage => [.change]⟩

/-- 按第739条第3款判断两类行为是否触发自然岸线禁令。
“违法”为法定要件：仅当行为指向自然岸线且违法性成立时禁令成立；
合法占用、损害或非自然岸线不触发本款禁令；违法性未核定时保持待定。 -/
@[legal_model] def naturalCoastlineProhibited (conduct : CoastlineConduct)
    (isNaturalCoastline unlawful : FactStatus) : FactStatus :=
  let _ := conduct
  isNaturalCoastline.and unlawful

@[legal_model] def art739p3Model :
    LegalModel (CoastlineConduct → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art739p3
     methods := [.literal, .systematic]
     conclusion := "禁止违法占用、损害自然岸线；“违法”限定禁止范围，合法利用自然岸线和针对人工岸线的行为不当然落入本款禁止。"
     scopeNote := "仅判断第739条第3款禁令是否成立；不判断行政许可、行政处罚或生态修复责任，也不把“占用”等同于所有岸线利用。"
     supporting := [⟨art739p1, .relatedProvision, "第1款确立自然岸线控制制度与严格保护岸线范围，二者对象不完全重合。"⟩]
     externalFacts := ["对象是否为自然岸线、占用或损害事实是否发生，以及该行为是否违法（含依法审批等合法化事由）。"] },
   naturalCoastlineProhibited⟩

/-- 第739条第1款严格保护岸线范围确认与第3款自然岸线禁令的充要条件。 -/
theorem art739_strict_scope_and_prohibition_iff
    (delimiter : CoastlineDelimiter) (delimited published : FactStatus)
    (conduct : CoastlineConduct) (isNatural unlawful : FactStatus) :
    (art739p1Model.expected delimiter delimited published = .established ↔
      delimiter = .coastalProvincialGovernment ∧ delimited = .established ∧
        published = .established) ∧
    (art739p3Model.expected conduct isNatural unlawful = .established ↔
      isNatural = .established ∧ unlawful = .established) := by
  simp only [art739p1Model, strictProtectedScopeConfirmed, art739p3Model,
    naturalCoastlineProhibited]
  constructor
  · cases delimiter <;> cases delimited <;> cases published <;> decide
  · cases conduct <;> cases isNatural <;> cases unlawful <;> decide

/-! ## 第740条第2款 — 毁坏海岸防护设施、沿海防护林、城镇园林和绿地的禁止 -/

@[legal_source] def art740p2 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 740 "2"
  quotation := "禁止毁坏海岸防护设施、沿海防护林、沿海城镇园林和绿地。"

/-- 第740条第2款明列的四类受保护对象。 -/
@[legal_model, legal_non_action] inductive CoastalDefenseObject where
  | protectionFacility
  | shelterbelt
  | urbanGarden
  | greenSpace
  deriving DecidableEq, Repr

@[legal_model] def art740Objects : LegalModel (List CoastalDefenseObject) :=
  ⟨{ source := art740p2
     methods := [.literal]
     conclusion := "第740条第2款明列海岸防护设施、沿海防护林、沿海城镇园林、绿地四类受保护对象。"
     scopeNote := "仅列明本款四类对象；其他海岸设施或绿地是否受其他规范保护另核。" },
   [.protectionFacility, .shelterbelt, .urbanGarden, .greenSpace]⟩

@[legal_model] def art740ObjectMapping :
    LegalModel.EnumerationMapping art740Objects :=
  { entries :=
      [("海岸防护设施", [.protectionFacility]),
       ("沿海防护林", [.shelterbelt]),
       ("沿海城镇园林", [.urbanGarden]),
       ("绿地", [.greenSpace])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第740条第2款对四类对象设定毁坏禁止；文义未附加“违法”要件或但书。
`destroyed = .established` 表示毁坏事实成立；对象类别本身不改变禁止效果。 -/
@[legal_model] def coastalDefenseObjectDestroyed (_obj : CoastalDefenseObject)
    (destroyed : FactStatus) : FactStatus :=
  destroyed

@[legal_model] def art740p2Model :
    LegalModel (CoastalDefenseObject → FactStatus → FactStatus) :=
  ⟨{ source := art740p2
     methods := [.literal]
     conclusion := "禁止毁坏四类沿海防护与绿化对象；本款没有“违法”限定，也不含但书。"
     scopeNote := "仅判断第740条第2款禁止是否被毁坏事实触发；不判断合法征收、改造或更新是否构成“毁坏”，也不决定修复或处罚责任。"
     externalFacts := ["对象是否属于四类之一以及毁坏事实是否成立；“毁坏”的开放含义须外部核定。"] },
   coastalDefenseObjectDestroyed⟩

/-- 第740条第2款：四类对象任一毁坏事实成立即触发本款禁止。 -/
theorem art740p2_prohibited_iff (obj : CoastalDefenseObject) (destroyed : FactStatus) :
    art740p2Model.expected obj destroyed = .established ↔ destroyed = .established := by
  simp only [art740p2Model, coastalDefenseObjectDestroyed]

/-! ## 第743条第1款 — 转致《海岛保护法》等法律法规的边界 -/

@[legal_source] def art743p1 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 743 "1"
  quotation := "国务院和沿海地方各级人民政府应当依照《中华人民共和国海岛保护法》等法律法规的规定采取措施，保护海岛的自然资源、自然景观以及自然遗迹、人文遗迹。"

/-- 第743条第1款明列的四类海岛保护对象。 -/
@[legal_model, legal_non_action] inductive IslandProtectedObject where
  | naturalResources
  | naturalLandscape
  | naturalRelics
  | culturalRelics
  deriving DecidableEq, Repr

@[legal_model] def art743Objects : LegalModel (List IslandProtectedObject) :=
  ⟨{ source := art743p1
     methods := [.literal]
     conclusion := "第743条第1款明列海岛的自然资源、自然景观、自然遗迹、人文遗迹四类保护对象。"
     scopeNote := "仅列明本款保护对象；具体保护措施及其标准转致《海岛保护法》等法律法规，不在本清单内推定。" },
   [.naturalResources, .naturalLandscape, .naturalRelics, .culturalRelics]⟩

@[legal_model] def art743ObjectMapping :
    LegalModel.EnumerationMapping art743Objects :=
  { entries :=
      [("自然资源", [.naturalResources]),
       ("自然景观", [.naturalLandscape]),
       ("自然遗迹", [.naturalRelics]),
       ("人文遗迹", [.culturalRelics])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第743条第1款规定依照《中华人民共和国海岛保护法》等法律法规采取措施；
本模型不作替被转致法律作实体判断的独立规则，仅原样承载外部核定结果。 -/
@[legal_model] def islandProtectionReferral (_obj : IslandProtectedObject)
    (referencedLawAssessment : FactStatus) : FactStatus :=
  referencedLawAssessment

@[legal_model] def art743p1Model :
    LegalModel (IslandProtectedObject → FactStatus → FactStatus) :=
  ⟨{ source := art743p1
     methods := [.literal, .systematic]
     conclusion := "第743条第1款对四类海岛保护对象转致《中华人民共和国海岛保护法》等法律法规，合规性须依被转致规范核定。"
     scopeNote := "本模型不判断《海岛保护法》及其配套规范的具体义务、许可或责任内容，也不以本法替代被转致法律；外部核定结果未定时保持未定。"
     externalFacts := ["依《中华人民共和国海岛保护法》等法律法规及个案事实作出的合规性核定结果。"] },
   islandProtectionReferral⟩

/-- 第743条第1款转致模型不改变外部核定结果，防止在形式化中代替被转致法律作实体判断。 -/
theorem art743p1_referral_external (obj : IslandProtectedObject)
    (externalAssessment : FactStatus) :
    art743p1Model.expected obj externalAssessment = externalAssessment := by
  rfl

/-! ## 第743条第2款 — 海岛及周围海域资源开发的保护义务与损害禁止 -/

@[legal_source] def art743p2 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 743 "2"
  quotation := "开发海岛及周围海域的资源，应当采取严格的生态保护措施，不得造成海岛地形、岸滩、植被和海岛周围海域生态环境的损害。"

/-- 第743条第2款明列的海岛及周围海域受损害对象。 -/
@[legal_model, legal_non_action] inductive IslandResourceDamage where
  | topography
  | shoreBeach
  | vegetation
  | surroundingMarineEco
  deriving DecidableEq, Repr

@[legal_model] def art743DamageObjects : LegalModel (List IslandResourceDamage) :=
  ⟨{ source := art743p2
     methods := [.literal]
     conclusion := "第743条第2款明列海岛地形、岸滩、植被、海岛周围海域生态环境四类受损害对象。"
     scopeNote := "仅列明本款四类对象；“损害”的程度与认定标准留待外部核定。" },
   [.topography, .shoreBeach, .vegetation, .surroundingMarineEco]⟩

@[legal_model] def art743DamageMapping :
    LegalModel.EnumerationMapping art743DamageObjects :=
  { entries :=
      [("海岛地形", [.topography]),
       ("岸滩", [.shoreBeach]),
       ("植被", [.vegetation]),
       ("海岛周围海域生态环境", [.surroundingMarineEco])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] structure IslandResourceDamageFacts where
  topography : FactStatus
  shoreBeach : FactStatus
  vegetation : FactStatus
  surroundingMarineEco : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure IslandDevelopmentCase where
  development : FactStatus
  strictMeasures : FactStatus
  damages : IslandResourceDamageFacts
  deriving DecidableEq, Repr

@[legal_model] structure Art743p2Outcome where
  measuresBreach : FactStatus
  damageProhibited : FactStatus
  deriving DecidableEq, Repr

/-- 第743条第2款双轨判断：
- `measuresBreach`：开发行为存在且严格生态保护措施未采取时，义务违反成立；
- `damageProhibited`：开发行为存在且四类损害中任一成立时，损害禁止被触发。
未核定事实不补足为成立，也不推定为合法。 -/
@[legal_model] def evalArt743p2 (c : IslandDevelopmentCase) : Art743p2Outcome :=
  let anyDamage :=
    ((c.damages.topography.or c.damages.shoreBeach).or c.damages.vegetation).or
      c.damages.surroundingMarineEco
  { measuresBreach := c.development.and c.strictMeasures.not
    damageProhibited := c.development.and anyDamage }

@[legal_model] def art743p2Model : LegalModel (IslandDevelopmentCase → Art743p2Outcome) :=
  ⟨{ source := art743p2
     methods := [.literal, .systematic]
     conclusion := "开发海岛及周围海域资源须采取严格生态保护措施，并不得造成海岛地形、岸滩、植被或海岛周围海域生态环境的任一损害。"
     scopeNote := "仅判断第2款义务违反与损害禁止触发；不把四项对象损害解释为必须同时发生，亦不判断修复、赔偿或行政责任。"
     externalFacts := ["开发行为是否存在、是否采取严格生态保护措施、四类对象损害事实是否成立。"] },
   evalArt743p2⟩

/-- 第743条第2款：措施义务违反与损害禁止触发的充要条件。 -/
theorem art743p2_breach_and_damage_iff (c : IslandDevelopmentCase) :
    ((art743p2Model.expected c).measuresBreach = .established ↔
      c.development = .established ∧ c.strictMeasures = .negated) ∧
    ((art743p2Model.expected c).damageProhibited = .established ↔
      c.development = .established ∧
        (c.damages.topography = .established ∨
         c.damages.shoreBeach = .established ∨
         c.damages.vegetation = .established ∨
         c.damages.surroundingMarineEco = .established)) := by
  rcases c with ⟨dev, measures, topo, shore, veg, marine⟩
  simp only [art743p2Model, evalArt743p2]
  constructor
  · cases dev <;> cases measures <;> decide
  · have hor : ∀ a b c d : FactStatus,
        ((a.or b).or c).or d = .established ↔
          a = .established ∨ b = .established ∨ c = .established ∨ d = .established := by
      intro a b c d
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    rw [FactStatus.and_eq_established_iff, hor]

/-! ## 第743条第3款 — 三项海岛特定禁止 -/

@[legal_source] def art743p3 : LawSource.SourceText where
  provision := .fromFamily family .adopted2026 743 "3"
  quotation := "禁止改变自然保护区内海岛的海岸线。禁止砍伐海岛周边海域的红树林；禁止采挖、破坏珊瑚和珊瑚礁。"

/-- 第743条第3款明列的三类禁止行为；珊瑚“采挖、破坏”作为同一禁止项合并建模。 -/
@[legal_model, legal_action] inductive IslandSpecificAct where
  | changeReserveIslandCoastline
  | cutIslandMangroves
  | excavateOrDestroyCoral
  deriving DecidableEq, Repr

@[legal_model] def art743p3Acts : LegalModel (List IslandSpecificAct) :=
  ⟨{ source := art743p3
     methods := [.literal]
     conclusion := "第743条第3款明列改变自然保护区内海岛海岸线、砍伐海岛周边海域红树林、采挖破坏珊瑚和珊瑚礁三项禁止。"
     scopeNote := "珊瑚与珊瑚礁的采挖、破坏同项合并列明，不拆分为不同法律效果。" },
   [.changeReserveIslandCoastline, .cutIslandMangroves, .excavateOrDestroyCoral]⟩

@[legal_model] def art743p3ActMapping :
    LegalModel.EnumerationMapping art743p3Acts :=
  { entries :=
      [("改变自然保护区内海岛的海岸线", [.changeReserveIslandCoastline]),
       ("砍伐海岛周边海域的红树林", [.cutIslandMangroves]),
       ("采挖、破坏珊瑚和珊瑚礁", [.excavateOrDestroyCoral])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

@[legal_model] def islandSpecificActionAdapter :
    LegalModel (IslandSpecificAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := art743p3
     methods := [.literal]
     conclusion := "改变海岸线、砍伐红树林、采挖破坏珊瑚均属改变现状的抽象动作。"
     scopeNote := "仅作共享动作词汇适配，三类行为的法定对象与条件仍由本条区分。" },
   fun
     | .changeReserveIslandCoastline => [.change]
     | .cutIslandMangroves => [.change]
     | .excavateOrDestroyCoral => [.change]⟩

@[legal_model] structure IslandSpecificActFacts where
  islandInNatureReserve : FactStatus
  coastlineChanged : FactStatus
  mangrovesInIslandWaters : FactStatus
  mangrovesCut : FactStatus
  coralOrReefExcavatedOrDestroyed : FactStatus
  deriving DecidableEq, Repr

/-- 第743条第3款逐项触发判断：
- 改变海岸线须对象位于自然保护区内海岛；
- 砍伐红树林须对象位于海岛周边海域；
- 珊瑚/珊瑚礁禁止未附地域条件，仅按采挖、破坏事实判断。 -/
@[legal_model] def islandSpecificActTriggered (act : IslandSpecificAct)
    (f : IslandSpecificActFacts) : FactStatus :=
  match act with
  | .changeReserveIslandCoastline =>
    f.islandInNatureReserve.and f.coastlineChanged
  | .cutIslandMangroves =>
    f.mangrovesInIslandWaters.and f.mangrovesCut
  | .excavateOrDestroyCoral =>
    f.coralOrReefExcavatedOrDestroyed

@[legal_model] def art743p3Model :
    LegalModel (IslandSpecificAct → IslandSpecificActFacts → FactStatus) :=
  ⟨{ source := art743p3
     methods := [.literal]
     conclusion := "第743条第3款禁止改变自然保护区内海岛海岸线、砍伐海岛周边海域红树林以及采挖破坏珊瑚和珊瑚礁；前两项以对象特定地域为条件，珊瑚项未另附地域限定。"
     scopeNote := "仅判断第3款禁止是否触发；不判断自然保护地边界、红树林或珊瑚礁认定等外部事实，也不决定处罚或修复责任。"
     externalFacts := ["海岛是否位于自然保护区、海岸线是否改变、红树林是否位于海岛周边海域并被砍伐、珊瑚或珊瑚礁是否被采挖破坏。"] },
   islandSpecificActTriggered⟩

/-- 第743条第3款三项禁止的充要条件逐项刻画。 -/
theorem art743p3_triggered_iff (f : IslandSpecificActFacts) :
    (art743p3Model.expected .changeReserveIslandCoastline f = .established ↔
      f.islandInNatureReserve = .established ∧ f.coastlineChanged = .established) ∧
    (art743p3Model.expected .cutIslandMangroves f = .established ↔
      f.mangrovesInIslandWaters = .established ∧ f.mangrovesCut = .established) ∧
    (art743p3Model.expected .excavateOrDestroyCoral f = .established ↔
      f.coralOrReefExcavatedOrDestroyed = .established) := by
  rcases f with ⟨reserve, coast, waters, cut, coral⟩
  simp only [art743p3Model, islandSpecificActTriggered]
  constructor
  · cases reserve <;> cases coast <;> decide
  · constructor
    · cases waters <;> cases cut <;> decide
    · cases coral <;> decide

/-! ## 第744条 — 有居民海岛开发建设与无居民海岛利用规则 -/

@[legal_model] structure InhabitedIslandCase where
  inhabitedIslandDevelopment : FactStatus
  compliesWithLaws : FactStatus
  protectsEcosystem : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure InhabitedIslandOutcome where
  lawComplianceBreach : FactStatus
  ecosystemProtectionBreach : FactStatus
  deriving DecidableEq, Repr

/-- 第744条第1款双义务判断：有居民海岛开发建设须遵守本法和有关生态环境法律法规，
并保护海岛及其周边海域生态系统。两项义务分别核查，不因一项合规而免除另一项。 -/
@[legal_model] def evalArt744p1 (c : InhabitedIslandCase) : InhabitedIslandOutcome :=
  { lawComplianceBreach := c.inhabitedIslandDevelopment.and c.compliesWithLaws.not
    ecosystemProtectionBreach := c.inhabitedIslandDevelopment.and c.protectsEcosystem.not }

@[legal_model] def art744p1Model :
    LegalModel (InhabitedIslandCase → InhabitedIslandOutcome) :=
  ⟨{ source := { provision := .fromFamily family .adopted2026 744 "1"
                 quotation := "有居民海岛的开发、建设应当遵守本法和有关生态环境法律法规的规定，保护海岛及其周边海域生态系统。" }
     methods := [.literal]
     conclusion := "有居民海岛开发建设须同时遵守本法和有关生态环境法律法规并保护海岛及周边海域生态系统。"
     scopeNote := "仅判断第1款两项义务是否违反；不具体裁断其他法律法规内容，也不把“保护”标准具体化为某一技术指标。"
     externalFacts := ["是否属于有居民海岛上的开发建设、是否遵守相关法律法规、是否保护海岛及其周边海域生态系统。"] },
   evalArt744p1⟩

/-- 第744条第1款：两项义务违反的充要条件。 -/
theorem art744p1_breach_iff (c : InhabitedIslandCase) :
    ((art744p1Model.expected c).lawComplianceBreach = .established ↔
      c.inhabitedIslandDevelopment = .established ∧ c.compliesWithLaws = .negated) ∧
    ((art744p1Model.expected c).ecosystemProtectionBreach = .established ↔
      c.inhabitedIslandDevelopment = .established ∧ c.protectsEcosystem = .negated) := by
  rcases c with ⟨dev, laws, protect⟩
  simp only [art744p1Model, evalArt744p1]
  constructor
  · cases dev <;> cases laws <;> decide
  · cases dev <;> cases protect <;> decide

@[legal_model] structure UninhabitedIslandCase where
  uninhabitedIsland : FactStatus
  approvedUse : FactStatus
  maintainsStatusQuo : FactStatus
  exploitableDevelopment : FactStatus
  compliesWithSpatialPlan : FactStatus
  strictMeasures : FactStatus
  causesEcosystemDamage : FactStatus
  deriving DecidableEq, Repr

@[legal_model] structure UninhabitedIslandOutcome where
  statusQuoBreach : FactStatus
  developmentBreach : FactStatus
  deriving DecidableEq, Repr

/-- 第744条第2款双轨判断：
- 无居民海岛未经批准利用时须维持现状；批准状态未核定时不得推定未经批准；
- 可利用无居民海岛的开发利用须遵守国土空间规划、采取严格生态保护措施并避免破坏
  海岛及其周边海域生态系统，任一要求违反即构成该项义务违反。 -/
@[legal_model] def evalArt744p2 (c : UninhabitedIslandCase) : UninhabitedIslandOutcome :=
  let developmentOmission :=
    (c.compliesWithSpatialPlan.not.or c.strictMeasures.not).or c.causesEcosystemDamage
  { statusQuoBreach :=
      c.uninhabitedIsland.and (c.approvedUse.not.and c.maintainsStatusQuo.not)
    developmentBreach := c.exploitableDevelopment.and developmentOmission }

@[legal_model] def art744p2Model :
    LegalModel (UninhabitedIslandCase → UninhabitedIslandOutcome) :=
  ⟨{ source := { provision := .fromFamily family .adopted2026 744 "2"
                 quotation := "未经批准利用的无居民海岛，应当维持现状；可利用无居民海岛的开发利用，应当遵守国土空间规划，采取严格的生态保护措施，避免造成海岛及其周边海域生态系统破坏。" }
     methods := [.literal]
     conclusion := "未经批准利用的无居民海岛应维持现状；可利用无居民海岛的开发利用应遵守国土空间规划、采取严格生态保护措施并避免造成海岛及周边海域生态系统破坏。"
     scopeNote := "仅判断第2款两项义务违反；不将“可利用无居民海岛”的规划认定标准具体化，不代替《海岛保护法》审批制度，也不推定批准或违法。"
     externalFacts := ["是否属于无居民海岛、是否经批准利用、是否维持现状、是否属于可利用无居民海岛开发利用、是否遵守国土空间规划、是否采取严格生态保护措施、是否造成生态系统破坏。"] },
   evalArt744p2⟩

/-- 第744条第2款：维持现状义务与可利用无居民海岛开发利用义务违反的充要条件。 -/
theorem art744p2_breach_iff (c : UninhabitedIslandCase) :
    ((art744p2Model.expected c).statusQuoBreach = .established ↔
      c.uninhabitedIsland = .established ∧ c.approvedUse = .negated ∧
        c.maintainsStatusQuo = .negated) ∧
    ((art744p2Model.expected c).developmentBreach = .established ↔
      c.exploitableDevelopment = .established ∧
        (c.compliesWithSpatialPlan = .negated ∨ c.strictMeasures = .negated ∨
         c.causesEcosystemDamage = .established)) := by
  rcases c with ⟨island, approved, maintains, exploitable, plan, measures, damage⟩
  simp only [art744p2Model, evalArt744p2]
  constructor
  · cases island <;> cases approved <;> cases maintains <;> decide
  · cases exploitable <;> cases plan <;> cases measures <;> cases damage <;> decide

/-! ## 第745条 — 涉海洋生态环境保护国际条约的适用与保留条款 -/

@[legal_model] structure TreatyPrecedenceCase where
  concludedOrAcceded : FactStatus
  marineEcologicalRelated : FactStatus
  differsFromCode : FactStatus
  declaredReservation : FactStatus
  deriving DecidableEq, Repr

/-- 第745条条约优先规则：
仅在中华人民共和国缔结或参加、条约与海洋生态环境保护有关、与本法规定不同且
不属于中华人民共和国声明保留的条款时，适用国际条约规定；保留条款不适用。 -/
@[legal_model] def treatyPrecedence (c : TreatyPrecedenceCase) : FactStatus :=
  c.concludedOrAcceded.and (c.marineEcologicalRelated.and
    (c.differsFromCode.and c.declaredReservation.not))

@[legal_model] def art745Model : LegalModel (TreatyPrecedenceCase → FactStatus) :=
  ⟨{ source := { provision := .fromFamily family .adopted2026 745 "1"
                 quotation := "中华人民共和国缔结或者参加的与海洋生态环境保护有关的国际条约与本法有不同规定的，适用国际条约的规定；但是，中华人民共和国声明保留的条款除外。" }
     methods := [.literal, .systematic]
     conclusion := "本法与涉海洋生态环境保护国际条约规定不同时，除中华人民共和国声明保留的条款外，适用国际条约规定。"
     scopeNote := "仅判断第745条条约优先适用条件；不判断条约是否有效、具体条款解释、保留声明的法律效果或与宪法、其他法律的冲突，相关事项由有权机关核定。"
     externalFacts := ["中国是否缔结或参加该条约、条约是否与海洋生态环境保护有关、是否与本法有不同规定、中国是否对该条款声明保留。"] },
   treatyPrecedence⟩

/-- 第745条：条约优先适用的充要条件，声明保留条款排除条约优先。 -/
theorem art745_treaty_precedence_iff (c : TreatyPrecedenceCase) :
    art745Model.expected c = .established ↔
      c.concludedOrAcceded = .established ∧
      c.marineEcologicalRelated = .established ∧
      c.differsFromCode = .established ∧
      c.declaredReservation = .negated := by
  rcases c with ⟨concluded, related, differs, reserved⟩
  simp only [art745Model, treatyPrecedence]
  cases concluded <;> cases related <;> cases differs <;> cases reserved <;> decide

end CnLaw.Semantics.Ecology.EcologicalCode.MarineCoastalProtection
