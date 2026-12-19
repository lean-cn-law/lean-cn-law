import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》森林生态系统保护核心规则

法源与版本：采用 2026-08-15 施行的生态环境法典（全国骨架 `cn_07_001` /
`CnLawNational.S.Ecology.S001`）。逐条原文取自仓库锚定镜像
`lexifina/china-law@8cfb75cfc5`（`法律/生态环境法典/第0XXX条.md`）。

建模范围：
- 第702条：天然林全面保护与严格限制天然林采伐；
- 第704条第3款：公益林采伐的目的限制与法律、行政法规例外；
- 第705条：禁止破坏古树名木及其生存的生态环境；
- 第709条第1款：禁止毁林开垦、采石、采砂、采土及其他毁坏林木、林地行为；
- 第709条第2款：禁止在幼林地砍柴、毁苗、放牧；
- 第709条第3款：禁止擅自移动或者损坏森林保护标志（并列保留两种读法）；
- 第711条第2款：开发利用森林资源不得破坏野生动植物生存环境、损害生态系统功能。

共同口径：事实状态沿用 `FactStatus`，未查明保留 `undetermined`，不作为否定，
也不推定违法。开放概念（天然林、公益林、古树名木、幼林地、毁坏、擅自、严格限制、
生态功能等）均保留外部核定，不自行增设法条没有的禁止或例外。所有定理用于防误报
和待法学复核，不认定为 `legislativeDefect`。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.ForestProtection
open CnLaw CnLaw.Organization

@[legal_auxiliary "三值析取的成立条件，供各条定理复用"]
private theorem either_established (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定的成立条件，供各条定理复用"]
private theorem not_established (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

/-! ## 第702条：天然林全面保护与严格限制采伐 -/

@[legal_source] def art702 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 702, "1"⟩
  quotation := "国家实行天然林全面保护制度，严格限制天然林采伐，加强天然林管护能力建设，科学实施修复措施，保护和修复天然林，逐步提高天然林生态功能。"

@[legal_model] structure NaturalForestFacts where
  /-- 林木属于天然林，由外部核定。 -/
  naturalForest : FactStatus
  /-- 在天然林上实施了采伐。 -/
  logging : FactStatus
  /-- 该采伐已符合法律、行政法规等对“严格限制天然林采伐”的要求，由外部规范核定。 -/
  restrictionSatisfied : FactStatus
  deriving DecidableEq, Repr

/-- 天然林采伐只有同时满足属于天然林、实施采伐且不符合严格限制要求，才落入本条禁止情形。
“严格限制”不是绝对禁止；是否符合限制条件不由本条自行设定。 -/
@[legal_model] def naturalForestRestriction :
    LegalModel (NaturalForestFacts → FactStatus) :=
  ⟨{ source := art702
     methods := [.literal]
     conclusion := "天然林采伐受严格限制而非绝对禁止：只有同时属于天然林、实施采伐且不符合法定严格限制要求时，才确认违反本条的严格限制。"
     scopeNote := "本条不自行设定绝对禁止或具体采伐许可条件；是否符合严格限制由外部规范核定，未查明时保留未定。"
     externalFacts := ["林木是否属于天然林、是否实施采伐，以及该采伐是否符合严格限制要求。"] },
   fun f => f.naturalForest.and (f.logging.and f.restrictionSatisfied.not)⟩

theorem natural_forest_restriction_iff (f : NaturalForestFacts) :
    naturalForestRestriction.expected f = .established ↔
      f.naturalForest = .established ∧ f.logging = .established ∧
        f.restrictionSatisfied = .negated := by
  simp [naturalForestRestriction, FactStatus.and_eq_established_iff, not_established]

/-! ## 第704条第3款：公益林采伐的目的限制与法律、行政法规例外 -/

@[legal_source] def art704p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 704, "1"⟩
  quotation := "国家根据生态保护的需要，将森林生态区位重要或者生态状况脆弱，以发挥生态效益为主要目的的林地和林地上的森林划定为公益林。"

@[legal_source] def art704p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 704, "3"⟩
  quotation := "公益林只能进行抚育、更新和低质低效林改造性质的采伐，法律、行政法规另有规定的除外。"

@[legal_model] structure PublicWelfareLoggingFacts where
  /-- 采伐对象属于公益林（范围依第704条第1款及外部规划核定）。 -/
  publicWelfareForest : FactStatus
  /-- 在公益林上实施了采伐。 -/
  logging : FactStatus
  /-- 采伐属于抚育性质。 -/
  tending : FactStatus
  /-- 采伐属于更新性质。 -/
  renewal : FactStatus
  /-- 采伐属于低质低效林改造性质。 -/
  lowQualityTransformation : FactStatus
  /-- 法律、行政法规另有规定，由外部法源核查。 -/
  statutoryException : FactStatus
  deriving DecidableEq, Repr

/-- 公益林采伐的目的限制：三种法定目的任一成立，或法律、行政法规另有规定，均排除本款禁止；
三项目的均被否定且例外未查明时，不得推定为违反，也不得推定为合法。 -/
@[legal_model] def publicWelfareLogging :
    LegalModel (PublicWelfareLoggingFacts → FactStatus) :=
  ⟨{ source := art704p3
     methods := [.literal, .systematic]
     supporting := [⟨art704p1, .relatedProvision, "第1款界定公益林划定对象，本模型将公益林身份作为外部核定事实，不自行扩缩其范围。"⟩]
     conclusion := "公益林采伐仅在不属于抚育、更新、低质低效林改造性质，且无法律、行政法规另有规定时，才确认违反本款限制。"
     scopeNote := "仅核第704条第3款的采伐目的限制与法定例外，不判断采伐许可程序、公益林划定争议或其他法律责任。"
     assumptions := ["“法律、行政法规另有规定”以有权法律、行政法规的现行有效规定为准，不作扩大解释。"]
     externalFacts := ["采伐对象是否属于公益林、是否实施采伐、采伐目的性质，以及法律、行政法规是否有相反规定。"] },
   fun f =>
     f.publicWelfareForest.and (f.logging.and
       (((f.tending.or f.renewal).or f.lowQualityTransformation).or f.statutoryException).not)⟩

theorem public_welfare_logging_prohibited_iff (f : PublicWelfareLoggingFacts) :
    publicWelfareLogging.expected f = .established ↔
      f.publicWelfareForest = .established ∧ f.logging = .established ∧
      f.tending = .negated ∧ f.renewal = .negated ∧
      f.lowQualityTransformation = .negated ∧ f.statutoryException = .negated := by
  simp only [publicWelfareLogging, FactStatus.and_eq_established_iff,
    not_established, FactStatus.or_eq_negated_iff, and_assoc]

/-- 法定目的或法律、行政法规例外成立时排除本款禁止；三项法定目的均被否定而例外未查明时，
保持未定，既不能确认违反也不能确认合法。 -/
theorem public_welfare_exception_controls (f : PublicWelfareLoggingFacts) :
    (f.publicWelfareForest = .established → f.logging = .established →
      f.statutoryException = .established →
        publicWelfareLogging.expected f = .negated) ∧
    (f.publicWelfareForest = .established → f.logging = .established →
      f.tending = .negated → f.renewal = .negated →
      f.lowQualityTransformation = .negated →
      f.statutoryException = .undetermined →
        publicWelfareLogging.expected f = .undetermined) ∧
    (f.publicWelfareForest = .established → f.logging = .established →
      (f.tending = .established ∨ f.renewal = .established ∨
        f.lowQualityTransformation = .established) →
        publicWelfareLogging.expected f = .negated) := by
  rcases f with ⟨pw, lg, te, re, lo, ex⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hp hl he
    cases hp; cases hl; cases he
    cases te <;> cases re <;> cases lo <;> decide
  · intro hp hl hte hre hlo hex
    cases hp; cases hl
    cases hte; cases hre; cases hlo; cases hex
    decide
  · intro hp hl hpurp
    cases hp; cases hl
    rcases hpurp with hte | hre | hlo
    · cases hte; cases re <;> cases lo <;> cases ex <;> decide
    · cases hre; cases te <;> cases lo <;> cases ex <;> decide
    · cases hlo; cases te <;> cases re <;> cases ex <;> decide

/-! ## 第705条：古树名木及其生存生态环境的绝对保护 -/

@[legal_source] def art705 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 705, "1"⟩
  quotation := "国家保护古树名木，禁止破坏古树名木及其生存的生态环境。"

@[legal_model] structure AncientTreeFacts where
  /-- 对象属于古树名木，由外部核定。 -/
  ancientOrNotable : FactStatus
  /-- 行为破坏古树名木本体。 -/
  destroysTree : FactStatus
  /-- 行为破坏古树名木生存的生态环境。 -/
  destroysHabitat : FactStatus
  deriving DecidableEq, Repr

/-- 破坏古树名木本体与破坏其生存的生态环境，任一成立均落入本条禁止。
本条未设但书；是否另有法律依据不在本条内判断。 -/
@[legal_model] def ancientTreeProhibition :
    LegalModel (AncientTreeFacts → FactStatus) :=
  ⟨{ source := art705
     methods := [.literal]
     conclusion := "对象属于古树名木，且破坏其本体或破坏其生存的生态环境，任一行为即确认违反本条禁止。"
     scopeNote := "本条未设明示例外；古树名木身份、“破坏”及其生存生态环境的范围由外部核定，不自行扩张或限缩。"
     externalFacts := ["对象是否属于古树名木、行为是否破坏其本体或破坏其生存的生态环境。"] },
   fun f => f.ancientOrNotable.and (f.destroysTree.or f.destroysHabitat)⟩

theorem ancient_tree_prohibition_iff (f : AncientTreeFacts) :
    ancientTreeProhibition.expected f = .established ↔
      f.ancientOrNotable = .established ∧
        (f.destroysTree = .established ∨ f.destroysHabitat = .established) := by
  simp [ancientTreeProhibition, FactStatus.and_eq_established_iff, either_established]

/-! ## 第709条：毁坏林木、林地及其他森林保护禁令 -/

@[legal_source] def art709p1 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 709, "1"⟩
  quotation := "禁止毁林开垦、采石、采砂、采土以及其他毁坏林木和林地的行为。"

@[legal_source] def art709p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 709, "2"⟩
  quotation := "禁止在幼林地砍柴、毁苗、放牧。"

@[legal_source] def art709p3 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 709, "3"⟩
  quotation := "禁止擅自移动或者损坏森林保护标志。"

@[legal_model] structure ForestDestructionFacts where
  /-- 毁林开垦（采伐或毁坏林木、林地以开垦）。 -/
  reclaim : FactStatus
  /-- 毁林采石（在林木、林地上采石并毁坏林木、林地）。 -/
  quarry : FactStatus
  /-- 毁林采砂（在林木、林地上采砂并毁坏林木、林地）。 -/
  sandMining : FactStatus
  /-- 毁林采土（在林木、林地上取土并毁坏林木、林地）。 -/
  soilExtraction : FactStatus
  /-- 其他毁坏林木、林地的行为（同类性判断由外部核定）。 -/
  otherHarm : FactStatus
  deriving DecidableEq, Repr

/-- 第1款各项行为并列禁止，包括列明的四类毁林行为与开放的其他毁坏林木、林地行为。
是否毁坏林木、林地以及是否属于“其他”同类行为，均保留外部核定。 -/
@[legal_model] def forestDestructionProhibition :
    LegalModel (ForestDestructionFacts → FactStatus) :=
  ⟨{ source := art709p1
     methods := [.literal]
     conclusion := "毁林开垦、采石、采砂、采土或其他毁坏林木、林地的行为，任一成立即确认违反本款禁止。"
     scopeNote := "仅判断本款禁止行为；不把非毁坏林木、林地的采石、采砂、采土纳入本款，也不自行扩张“其他”的范围。"
     externalFacts := ["各行为是否毁坏林木、林地，以及是否属于其他同类毁坏行为。"] },
   fun f =>
     f.reclaim.or (f.quarry.or (f.sandMining.or
       (f.soilExtraction.or f.otherHarm)))⟩

theorem forest_destruction_prohibition_iff (f : ForestDestructionFacts) :
    forestDestructionProhibition.expected f = .established ↔
      f.reclaim = .established ∨ f.quarry = .established ∨
      f.sandMining = .established ∨ f.soilExtraction = .established ∨
      f.otherHarm = .established := by
  simp only [forestDestructionProhibition, either_established]

@[legal_model] structure YoungForestFacts where
  /-- 行为对象属于幼林地，由外部核定。 -/
  youngForestLand : FactStatus
  /-- 在幼林地砍柴。 -/
  cutFirewood : FactStatus
  /-- 在幼林地毁苗。 -/
  destroySeedlings : FactStatus
  /-- 在幼林地放牧。 -/
  grazing : FactStatus
  deriving DecidableEq, Repr

/-- 第2款禁止以幼林地为空间前提的砍柴、毁苗、放牧；对象不属于幼林地时不落入本款。 -/
@[legal_model] def youngForestProhibition :
    LegalModel (YoungForestFacts → FactStatus) :=
  ⟨{ source := art709p2
     methods := [.literal]
     conclusion := "行为对象属于幼林地，且实施砍柴、毁苗、放牧中任一行为，即确认违反本款禁止。"
     scopeNote := "仅判断第709条第2款；“幼林地”范围由外部核定，不涉及其他条款或非幼林地行为。"
     externalFacts := ["行为对象是否属于幼林地，以及是否实施砍柴、毁苗、放牧。"] },
   fun f => f.youngForestLand.and (f.cutFirewood.or (f.destroySeedlings.or f.grazing))⟩

theorem young_forest_prohibition_iff (f : YoungForestFacts) :
    youngForestProhibition.expected f = .established ↔
      f.youngForestLand = .established ∧
        (f.cutFirewood = .established ∨ f.destroySeedlings = .established ∨
          f.grazing = .established) := by
  simp [youngForestProhibition, FactStatus.and_eq_established_iff, either_established]

@[legal_model] structure ForestSignFacts where
  /-- 对象属于森林保护标志，由外部核定。 -/
  forestProtectionSign : FactStatus
  /-- 移动了森林保护标志。 -/
  moved : FactStatus
  /-- 损坏了森林保护标志。 -/
  damaged : FactStatus
  /-- 取得法定有权主体的同意或授权，由外部核定。 -/
  authorized : FactStatus
  deriving DecidableEq, Repr

/-- 读法一：“擅自”仅修饰“移动”，未经授权移动禁止，损坏标志本身禁止。
与读法二并列保留，不单独选定。 -/
@[legal_model] def forestSignReadingUnauthorizedMove :
    LegalModel (ForestSignFacts → FactStatus) :=
  ⟨{ source := art709p3
     methods := [.literal, .purposive]
     conclusion := "读法一将“擅自”理解为仅限定移动：未经授权移动森林保护标志，或者损坏森林保护标志，均落入禁止。"
     scopeNote := "与把“擅自”同时限定移动和损坏的读法并列保留；本条不判断两种读法的效力优劣。"
     externalFacts := ["对象是否属于森林保护标志、是否移动、是否损坏以及是否获得有权授权。"] },
   fun f => f.forestProtectionSign.and ((f.moved.and f.authorized.not).or f.damaged)⟩

/-- 读法二：“擅自”同时修饰“移动”与“损坏”，未经授权的移动或损坏才落入禁止。 -/
@[legal_model] def forestSignReadingUnauthorizedBoth :
    LegalModel (ForestSignFacts → FactStatus) :=
  ⟨{ source := art709p3
     methods := [.literal, .systematic]
     conclusion := "读法二将“擅自”理解为同时限定移动和损坏：未经授权移动或者损坏森林保护标志，才落入禁止。"
     scopeNote := "与仅限定移动的读法并列保留；本条不判断两种读法的效力优劣。"
     externalFacts := ["对象是否属于森林保护标志、是否移动、是否损坏以及是否获得有权授权。"] },
   fun f => f.forestProtectionSign.and ((f.moved.or f.damaged).and f.authorized.not)⟩

@[legal_auxiliary "将已绑定第709条第3款的读法一投影为候选解释，供分歧证明使用"]
private def signCandidateUnauthorizedMove :
    Interpretation.Candidate ForestSignFacts where
  id := "unauthorized-move-only"
  provisionId := "cn_07_001:709:3"
  methods := forestSignReadingUnauthorizedMove.reading.methods
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国生态环境法典第七百零九条第三款"
             effectiveDate := some 20260815
             scopeNote := forestSignReadingUnauthorizedMove.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun f => forestSignReadingUnauthorizedMove.expected f = .established

@[legal_auxiliary "将已绑定第709条第3款的读法二投影为候选解释，供分歧证明使用"]
private def signCandidateUnauthorizedBoth :
    Interpretation.Candidate ForestSignFacts where
  id := "unauthorized-move-and-damage"
  provisionId := "cn_07_001:709:3"
  methods := forestSignReadingUnauthorizedBoth.reading.methods
  basis := { kind := .statutoryText
             sourceTitle := "中华人民共和国生态环境法典第七百零九条第三款"
             effectiveDate := some 20260815
             scopeNote := forestSignReadingUnauthorizedBoth.reading.scopeNote }
  status := .unverified
  applies := fun _ => True
  holds := fun f => forestSignReadingUnauthorizedBoth.expected f = .established

/-- 第3款两种读法：未经授权时结论一致；已获授权而损坏标志时结论相反，须并列保留并保持未定。 -/
theorem forest_sign_readings_boundary :
    Interpretation.DisagreeOn
      (fun f : ForestSignFacts =>
        f.forestProtectionSign = .established ∧ f.moved = .negated ∧
          f.damaged = .established ∧ f.authorized = .established)
      (signCandidateUnauthorizedMove.holds)
      (signCandidateUnauthorizedBoth.holds) ∧
    (∀ f : ForestSignFacts, f.authorized = .negated →
      (forestSignReadingUnauthorizedMove.expected f = .established ↔
        f.forestProtectionSign = .established ∧
          (f.moved = .established ∨ f.damaged = .established)) ∧
      forestSignReadingUnauthorizedMove.expected f =
        forestSignReadingUnauthorizedBoth.expected f) := by
  constructor
  · refine ⟨⟨.established, .negated, .established, .established⟩,
      ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
    refine Or.inl ⟨?_, ?_⟩
    · show forestSignReadingUnauthorizedMove.expected
          ⟨.established, .negated, .established, .established⟩ = .established
      decide
    · intro h
      have h' : forestSignReadingUnauthorizedBoth.expected
          ⟨.established, .negated, .established, .established⟩ = .established := h
      exact absurd h' (by decide)
  · intro f hf
    rcases f with ⟨sgn, mv, dm, au⟩
    cases hf
    cases sgn <;> cases mv <;> cases dm <;> decide

/-! ## 第711条第2款：开发利用森林资源的生态保护限制 -/

@[legal_source] def art711p2 : LawSource.SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", .ordinary 711, "2"⟩
  quotation := "开发利用森林资源不得破坏森林野生动植物生存环境，不得损害森林生态系统的功能。"

@[legal_model] structure ForestUtilizationFacts where
  /-- 行为属于开发利用森林资源，由外部核定。 -/
  exploitation : FactStatus
  /-- 行为破坏森林野生动植物生存环境。 -/
  destroysHabitat : FactStatus
  /-- 行为损害森林生态系统功能。 -/
  impairsFunction : FactStatus
  deriving DecidableEq, Repr

/-- 第711条第2款以开发利用森林资源为前提，破坏生存环境或损害生态系统功能任一成立即禁止；
非开发利用森林资源的行为不落入本款判断。 -/
@[legal_model] def forestUtilizationProhibition :
    LegalModel (ForestUtilizationFacts → FactStatus) :=
  ⟨{ source := art711p2
     methods := [.literal]
     conclusion := "开发利用森林资源时，破坏森林野生动植物生存环境或者损害森林生态系统功能，任一成立即确认违反本款禁止。"
     scopeNote := "仅判断本款对开发利用森林资源的限制，不把其他活动造成的影响纳入本款；“破坏”“损害”与生态功能由外部核定。"
     externalFacts := ["行为是否属于开发利用森林资源、是否破坏森林野生动植物生存环境、是否损害森林生态系统功能。"] },
   fun f => f.exploitation.and (f.destroysHabitat.or f.impairsFunction)⟩

theorem forest_utilization_prohibition_iff (f : ForestUtilizationFacts) :
    forestUtilizationProhibition.expected f = .established ↔
      f.exploitation = .established ∧
        (f.destroysHabitat = .established ∨ f.impairsFunction = .established) := by
  simp [forestUtilizationProhibition, FactStatus.and_eq_established_iff, either_established]

-- 对照分片登记，防止相邻条款误引。顺序为702、704(1)(3)、705、709(1)(2)(3)、711(2)。
example :
    [naturalForestRestriction.reading.source, publicWelfareLogging.reading.source,
     art704p1, ancientTreeProhibition.reading.source,
     forestDestructionProhibition.reading.source, youngForestProhibition.reading.source,
     forestSignReadingUnauthorizedMove.reading.source,
     forestSignReadingUnauthorizedBoth.reading.source,
     forestUtilizationProhibition.reading.source].map
      (fun src => (src.provision.article, src.provision.paragraph)) =
    [(702, "1"), (704, "3"), (704, "1"), (705, "1"), (709, "1"), (709, "2"),
     (709, "3"), (709, "3"), (711, "2")] := by
  decide

-- 天然林合规采伐与限制未明分别排除和保持未定，不把严格限制当作绝对禁止。
example :
    naturalForestRestriction.expected
      ⟨.established, .established, .established⟩ = .negated ∧
    naturalForestRestriction.expected
      ⟨.established, .established, .undetermined⟩ = .undetermined := by
  decide

-- 公益林采伐：所列目的成立即排除；三项均否定而例外未明时保持未定。
example :
    publicWelfareLogging.expected
      ⟨.established, .established, .negated, .established, .negated, .negated⟩ =
      .negated ∧
    publicWelfareLogging.expected
      ⟨.established, .established, .negated, .negated, .negated, .undetermined⟩ =
      .undetermined := by
  decide

-- 古树名木身份未明时，即使实施破坏也不能确认违反本条；仅破坏生存环境已足以确认。
example :
    ancientTreeProhibition.expected
      ⟨.undetermined, .established, .negated⟩ = .undetermined ∧
    ancientTreeProhibition.expected
      ⟨.established, .negated, .established⟩ = .established := by
  decide

-- 幼林地/非幼林地边界与森林保护标志读法边界。
example :
    youngForestProhibition.expected
      ⟨.negated, .established, .established, .established⟩ = .negated ∧
    forestSignReadingUnauthorizedMove.expected
      ⟨.established, .negated, .established, .established⟩ = .established ∧
    forestSignReadingUnauthorizedBoth.expected
      ⟨.established, .negated, .established, .established⟩ = .negated := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.ForestProtection
