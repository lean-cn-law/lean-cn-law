import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 中华人民共和国生态环境法典：水污染防治分编的核心义务与禁令

2026-08-15 施行，`cn_07_001`。条文逐字取自 lexifina/china-law@8cfb75cfc5
（`法律/生态环境法典/第0XXX条.md`）。本文件只覆盖第266—333条中选定的
入河排污口、饮用水水源保护区、工业与城镇废水、有毒有害水污染物名录、
农业灌溉和船舶污染防治规则，不代替整分编建模。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.WaterPollution
open CnLaw CnLaw.Organization CnLaw.LawSource

/-- 法典现行版别。版别键采用施行日，与全国骨架 `effective_date` 一致。 -/
inductive CodeEdition where
  | code2026
  deriving DecidableEq, Repr

@[legal_edition_family] def codeFamily : Edition.Family CodeEdition where
  instrument := "cn_07_001"
  registered :=
    [(.code2026, ⟨⟨"cn_07_001", "2026-08-15"⟩, "中华人民共和国生态环境法典"⟩)]
  nonempty := by decide
  sameInstrument := by decide
  uniqueKeys := by decide
  uniqueValues := by decide

@[legal_auxiliary "三值逻辑析取成立的通用分解，不单独构成法律判断"]
private theorem or_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑否定成立的通用分解，不单独构成法律判断"]
private theorem not_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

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

/-! ## 一、饮用水水源保护区类型与第318条设置排污口禁令 -/

/-- 第317条第1款区分一级保护区、二级保护区，并在保护区外围另设准保护区。
`outside` 与 `unknown` 不是原文明列类型，分别表示保护区外与位置待核。 -/
@[legal_model, legal_non_action] inductive Zone where
  | primary
  | secondary
  | quasi
  | outside
  | unknown
  deriving DecidableEq, Repr

attribute [legal_auxiliary "不属于饮用水水源保护区的空间状态"] Zone.outside
attribute [legal_auxiliary "保护区位置尚未核定的证据状态"] Zone.unknown

@[legal_model] def zones : LegalModel (List Zone) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 317) "1"
        "国家建立健全饮用水水源保护区制度。饮用水水源保护区分为一级保护区和二级保护区；必要时，可以在饮用水水源保护区外围划定一定的区域作为准保护区。"
     methods := [.literal]
     conclusion := "第317条第1款将饮用水水源保护区分为一级、二级，并在保护区外围另设准保护区。"
     scopeNote := "只登记三类法定区域及保护区外状态，不判断划定、调整程序或边界标志义务。"
     externalFacts := ["具体水域属于一级保护区、二级保护区、准保护区还是保护区外。"] },
   [.primary, .secondary, .quasi]⟩

@[legal_model] def zoneMapping : LegalModel.EnumerationMapping zones :=
  { entries := [("一级保护区", [.primary]), ("二级保护区", [.secondary]),
                ("准保护区", [.quasi])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 仅把已核定区域与指定保护区比较为三值位置条件。 -/
@[legal_auxiliary "把已核定的保护区类型与指定区域比较为三值位置条件，不单独构成法律判断"]
private def zoneIs (z target : Zone) : FactStatus :=
  match z with
  | .unknown => .undetermined
  | z => FactStatus.ofBool (decide (z = target))

/-- 第318条“饮用水水源保护区内”依第317条第1款覆盖一级、二级保护区；
准保护区位于保护区外围，不在其内。位置未定时保留未定。 -/
@[legal_model] def isProtectionZone (z : Zone) : FactStatus :=
  match z with
  | .primary | .secondary => .established
  | .quasi | .outside => .negated
  | .unknown => .undetermined

@[legal_model] def protectionZoneScope : LegalModel (Zone → FactStatus) :=
  ⟨{ source := zones.reading.source
     methods := [.literal, .systematic]
     conclusion := "第317条第1款将一级、二级保护区列入饮用水水源保护区；准保护区在保护区外围，不属该保护区范围。"
     scopeNote := "仅界定第318条“饮用水水源保护区内”的空间范围，不判断准保护区在其他条款下的适用。"
     externalFacts := ["具体水域的保护区类型认定。"] }, isProtectionZone⟩

@[legal_model] def outletBan (z : Zone) : FactStatus := isProtectionZone z

@[legal_model] def outletBanModel : LegalModel (Zone → FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 318) "1"
        "在饮用水水源保护区内，禁止设置排污口。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨zones.reading.source, .relatedProvision,
         "同版第317条第1款界定饮用水水源保护区及外围准保护区。"⟩]
     conclusion := "第318条禁止在饮用水水源保护区内设置排污口；依第317条第1款，一级、二级保护区受禁，准保护区不在该范围。"
     scopeNote := "只判断第318条设置排污口禁令的空间范围，不判断第275条同意程序、第276条严格控制、第329条其他水体保护区禁令或既有排污口处理。"
     externalFacts := ["水域是否属于一级保护区、二级保护区、准保护区或保护区外。"] },
   outletBan⟩

theorem outletBan_iff (z : Zone) :
    outletBanModel.expected z = .established ↔ z = .primary ∨ z = .secondary := by
  change outletBan z = .established ↔ _
  cases z <;> decide

/-! ## 二、饮用水水源保护区建设、拆除关闭与活动规则（第319—321条） -/

/-- 第319条第1款、第320条第1款及第321条明列的建设行为类别。 -/
@[legal_model, legal_non_action] inductive ProjectAction where
  | newBuild
  | alteration
  | expansion
  deriving DecidableEq, Repr

@[legal_model] def projectActions : LegalModel (List ProjectAction) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 319) "1"
        "禁止在饮用水水源一级保护区内新建、改建、扩建与供水设施和保护水源无关的建设项目；已建成的与供水设施和保护水源无关的建设项目，由县级以上人民政府责令拆除或者关闭。"
     methods := [.literal]
     conclusion := "第319条第1款以新建、改建、扩建列举建设行为类别；第320条第1款、第321条沿用相应词项。"
     scopeNote := "只登记建设行为类别，不判断各类项目在特定保护区的禁止、拆除或关闭条件。"
     externalFacts := ["具体建设项目所处阶段是新建、改建还是扩建。"] },
   [.newBuild, .alteration, .expansion]⟩

@[legal_model] def projectActionMapping : LegalModel.EnumerationMapping projectActions :=
  { entries := [("新建", [.newBuild]), ("改建", [.alteration]), ("扩建", [.expansion])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同一建设项目在相应保护区的属性。各事实分别对应不同条款，不互相替代：
`unrelatedToWaterSupply` 对应第319条第1款，`dischargesPollutants` 对应第320条第1款，
`seriouslyPollutes` 与 `increasesDischarge` 对应第321条。 -/
@[legal_model] structure Construction where
  zone : Zone
  action : ProjectAction
  unrelatedToWaterSupply : FactStatus
  dischargesPollutants : FactStatus
  seriouslyPollutes : FactStatus
  increasesDischarge : FactStatus
  alreadyBuilt : FactStatus

/-- 第319条第1款、第320条第1款、第321条禁建条件的并列合成；位置未定时不推定成立。 -/
@[legal_model] def constructionBan (c : Construction) : FactStatus :=
  let primaryBan := (zoneIs c.zone .primary).and c.unrelatedToWaterSupply
  let secondaryBan := (zoneIs c.zone .secondary).and c.dischargesPollutants
  let quasiBan :=
    match c.action with
    | .newBuild => (zoneIs c.zone .quasi).and c.seriouslyPollutes
    | .expansion => (zoneIs c.zone .quasi).and c.seriouslyPollutes
    | .alteration => (zoneIs c.zone .quasi).and c.increasesDischarge
  (primaryBan.or secondaryBan).or quasiBan

/-- 第319条第1款、第320条第1款对已建成项目的拆除或者关闭；第321条未设同款后果。 -/
@[legal_model] def demolitionOrder (c : Construction) : FactStatus :=
  let primary := ((zoneIs c.zone .primary).and c.alreadyBuilt).and c.unrelatedToWaterSupply
  let secondary := ((zoneIs c.zone .secondary).and c.alreadyBuilt).and c.dischargesPollutants
  primary.or secondary

@[legal_model] def constructionModel : LegalModel (Construction → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 319) "1"
        "禁止在饮用水水源一级保护区内新建、改建、扩建与供水设施和保护水源无关的建设项目；已建成的与供水设施和保护水源无关的建设项目，由县级以上人民政府责令拆除或者关闭。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 320) "1"
          "禁止在饮用水水源二级保护区内新建、改建、扩建排放污染物的建设项目；已建成的排放污染物的建设项目，由县级以上人民政府责令拆除或者关闭。",
         .relatedProvision, "同版第320条第1款对二级保护区规定排放污染物项目的禁建与拆除、关闭。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 321) "1"
          "禁止在饮用水水源准保护区内新建、扩建对水体污染严重的建设项目；改建建设项目，不得增加排污量。",
         .relatedProvision, "同版第321条对准保护区区分新建、扩建严重污染项目与改建增加排污量。"⟩]
     conclusion := "一级保护区禁止新建、改建、扩建与供水设施和保护水源无关的项目；二级保护区禁止新建、改建、扩建排放污染物的项目；准保护区禁止新建、扩建严重污染项目，改建不得增加排污量。已建成项目依一级、二级条件触发拆除或关闭。"
     scopeNote := "只核第319条第1款、第320条第1款、第321条的禁建及拆除、关闭条件；不判断项目是否属于民生工程、机关裁量或其他法律许可，也不把第321条读成一律禁止所有排放污染物项目。"
     assumptions := ["同一项目按所处保护区类型分别核定无关性、排污性、严重污染性和排污量变化。"]
     externalFacts := ["保护区类型、建设阶段、与供水设施和保护水源的关系、是否排放污染物、污染严重性、排污量增减及是否已建成。"] },
   fun c => (constructionBan c, demolitionOrder c)⟩

theorem constructionBan_iff (c : Construction) :
    (constructionModel.expected c).1 = .established ↔
      (c.zone = .primary ∧ c.unrelatedToWaterSupply = .established) ∨
      (c.zone = .secondary ∧ c.dischargesPollutants = .established) ∨
      (c.zone = .quasi ∧ c.action ≠ .alteration ∧ c.seriouslyPollutes = .established) ∨
      (c.zone = .quasi ∧ c.action = .alteration ∧ c.increasesDischarge = .established) := by
  rcases c with ⟨z, a, u, d, s, i, b⟩
  change constructionBan ⟨z, a, u, d, s, i, b⟩ = .established ↔ _
  cases z <;> cases a <;>
    simp [constructionBan, zoneIs, FactStatus.and_eq_established_iff,
      or_established_iff, FactStatus.ofBool]

theorem demolitionOrder_iff (c : Construction) :
    (constructionModel.expected c).2 = .established ↔
      c.alreadyBuilt = .established ∧
        ((c.zone = .primary ∧ c.unrelatedToWaterSupply = .established) ∨
         (c.zone = .secondary ∧ c.dischargesPollutants = .established)) := by
  rcases c with ⟨z, a, u, d, s, i, b⟩
  change demolitionOrder ⟨z, a, u, d, s, i, b⟩ = .established ↔ _
  cases z <;>
    simp [demolitionOrder, zoneIs, FactStatus.and_eq_established_iff,
      or_established_iff, FactStatus.ofBool]

/-- 第319条第2款与第320条第2款涉及的活动类别。 -/
@[legal_model, legal_non_action] inductive Activity where
  | cageAquaculture
  | tourism
  | swimming
  | angling
  | other
  deriving DecidableEq, Repr

@[legal_model] def activities : LegalModel (List Activity) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 319) "2"
        "禁止在饮用水水源一级保护区内从事网箱养殖、旅游、游泳、垂钓或者其他可能污染饮用水水体的活动。"
     methods := [.literal]
     conclusion := "第319条第2款列举网箱养殖、旅游、游泳、垂钓，并以其他可能污染饮用水水体的活动兜底。"
     scopeNote := "只登记活动类别，不判断二级保护区“等”的开放范围。"
     externalFacts := ["具体活动属于网箱养殖、旅游、游泳、垂钓还是其他可能污染水体的活动。"] },
   [.cageAquaculture, .tourism, .swimming, .angling, .other]⟩

@[legal_model] def activityMapping : LegalModel.EnumerationMapping activities :=
  { entries :=
      [("网箱养殖", [.cageAquaculture]), ("旅游", [.tourism]), ("游泳", [.swimming]),
       ("垂钓", [.angling]), ("其他可能污染饮用水水体的活动", [.other])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同一活动在相应保护区的状态。`otherLikelyPollutes` 仅对 `.other` 必要；
`unnamedFallsWithin320Scope` 核定未列名活动是否落入第320条第2款“等”的范围。 -/
@[legal_model] structure ZoneActivity where
  zone : Zone
  activity : Activity
  otherLikelyPollutes : FactStatus
  unnamedFallsWithin320Scope : FactStatus
  effectiveMeasures : FactStatus

@[legal_model] def activityProhibition (a : ZoneActivity) : FactStatus :=
  let qualifies :=
    match a.activity with
    | .other => a.otherLikelyPollutes
    | _ => .established
  (zoneIs a.zone .primary).and qualifies

@[legal_model] def activityPreventionDuty (a : ZoneActivity) : FactStatus :=
  let covered :=
    match a.activity with
    | .cageAquaculture => .established
    | .tourism => .established
    | _ => a.unnamedFallsWithin320Scope
  (zoneIs a.zone .secondary).and covered

@[legal_model] def activityBreach (a : ZoneActivity) : FactStatus :=
  (activityPreventionDuty a).and a.effectiveMeasures.not

@[legal_model] def activityModel : LegalModel (ZoneActivity → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 319) "2"
        "禁止在饮用水水源一级保护区内从事网箱养殖、旅游、游泳、垂钓或者其他可能污染饮用水水体的活动。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 320) "2"
          "在饮用水水源二级保护区内从事网箱养殖、旅游等活动的，应当按照规定采取有效措施，防止污染饮用水水体。",
         .relatedProvision, "同版第320条第2款对二级保护区网箱养殖、旅游等活动规定采取措施义务，而非绝对禁止。"⟩]
     conclusion := "一级保护区禁止网箱养殖、旅游、游泳、垂钓及其他可能污染水体的活动；二级保护区对网箱养殖、旅游等活动要求按规定采取有效措施防止污染，未采取有效措施的触发违反。"
     scopeNote := "第320条第2款“等”是否涵盖游泳、垂钓或其他活动作为外部事实核定；不推定二级保护区活动一律许可或一律禁止，也不判断措施是否符合规定之外的处罚。"
     assumptions := ["划为成立表示已采取有效措施，否定表示未采取或措施无效，未定表示待核。"]
     externalFacts := ["保护区类型、活动类型、其他活动是否可能污染饮用水水体、未列名活动是否落入第320条第2款范围及是否采取有效措施。"] },
   fun a => (activityProhibition a, activityBreach a)⟩

theorem activityRules_iff (a : ZoneActivity) :
    ((activityModel.expected a).1 = .established ↔
      a.zone = .primary ∧
        (a.activity = .other → a.otherLikelyPollutes = .established)) ∧
    ((activityModel.expected a).2 = .established ↔
      a.zone = .secondary ∧
        (a.activity = .cageAquaculture ∨ a.activity = .tourism ∨
          a.unnamedFallsWithin320Scope = .established) ∧
        a.effectiveMeasures = .negated) := by
  rcases a with ⟨z, act, other, unnamed, eff⟩
  change (activityProhibition ⟨z, act, other, unnamed, eff⟩ = .established ↔ _) ∧
    (activityBreach ⟨z, act, other, unnamed, eff⟩ = .established ↔ _)
  cases z <;> cases act <;>
    simp [activityProhibition, activityBreach, activityPreventionDuty, zoneIs,
      FactStatus.and_eq_established_iff, not_established_iff,
      FactStatus.ofBool]

/-! ## 三、入河排污口（第275条、第276条、第329条） -/

/-- 第275条第1款的新设、改设、扩大行为类别。 -/
@[legal_model, legal_non_action] inductive OutletAction where
  | newOutlet
  | changeOutlet
  | expandOutlet
  deriving DecidableEq, Repr

@[legal_model] def outletActions : LegalModel (List OutletAction) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 275) "1"
        "新设、改设、扩大入河排污口，应当按照规定报经有管辖权的生态环境主管部门或者国务院生态环境主管部门流域生态环境监督管理机构同意。新设、改设、扩大可能影响防洪、供水、堤防安全、河势稳定的入河排污口的，审批时应当征求地方人民政府水行政主管部门或者有关流域管理机构的意见。入河排污口设置和管理的具体办法由国务院生态环境主管部门制定。"
     methods := [.literal]
     conclusion := "第275条第1款以新设、改设、扩大列举应报经同意的入河排污口行为。"
     scopeNote := "只登记第275条第1款的三类行为，不判断既有排污口或其他设施。"
     externalFacts := ["拟实施行为是新设、改设还是扩大入河排污口。"] },
   [.newOutlet, .changeOutlet, .expandOutlet]⟩

@[legal_model] def outletActionMapping : LegalModel.EnumerationMapping outletActions :=
  { entries := [("新设", [.newOutlet]), ("改设", [.changeOutlet]), ("扩大", [.expandOutlet])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 同一拟设排污口的程序、水功能区、项目属性及特殊水体位置事实。 -/
@[legal_model] structure OutletFacts where
  action : OutletAction
  consentObtained : FactStatus
  mayAffectSafety : FactStatus
  consultationMade : FactStatus
  waterFunctionAttaining : FactStatus
  importantLivelihood : FactStatus
  inSpecialProtectionZone : FactStatus
  nearSpecialProtectionZone : FactStatus
  qualifyingException : FactStatus

@[legal_model] def outletConsultationRequired (f : OutletFacts) : FactStatus :=
  f.mayAffectSafety

@[legal_model] def outletConsentBreach (f : OutletFacts) : FactStatus :=
  f.consentObtained.not

@[legal_model] def outletConsultationBreach (f : OutletFacts) : FactStatus :=
  f.mayAffectSafety.and f.consultationMade.not

/-- 第276条：水质不达标水功能区严格控制，但重要民生工程除外。 -/
@[legal_model] def outletStrictControl (f : OutletFacts) : FactStatus :=
  f.waterFunctionAttaining.not.and f.importantLivelihood.not

/-- 第329条第1款：保护区内禁止新设排污口，法律、行政法规另有规定的除外。
该禁令限“新设”，改设、扩大不在本句射程。 -/
@[legal_model] def outletNewProhibited (f : OutletFacts) : FactStatus :=
  let isNew : FactStatus :=
    match f.action with
    | .newOutlet => .established
    | _ => .negated
  (isNew.and f.inSpecialProtectionZone).and f.qualifyingException.not

/-- 第329条第2款：保护区附近新设排污口的科学论证、方案与有效措施义务触发。 -/
@[legal_model] def outletNearbyDuty (f : OutletFacts) : FactStatus :=
  let isNew : FactStatus :=
    match f.action with
    | .newOutlet => .established
    | _ => .negated
  isNew.and f.nearSpecialProtectionZone

@[legal_model] structure OutletDuties where
  consentRequired : FactStatus
  consultationRequired : FactStatus
  consentBreach : FactStatus
  consultationBreach : FactStatus
  strictControl : FactStatus
  newOutletProhibited : FactStatus
  nearbyNewOutletDuty : FactStatus

@[legal_model] def outletModel : LegalModel (OutletFacts → OutletDuties) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 275) "1"
        "新设、改设、扩大入河排污口，应当按照规定报经有管辖权的生态环境主管部门或者国务院生态环境主管部门流域生态环境监督管理机构同意。新设、改设、扩大可能影响防洪、供水、堤防安全、河势稳定的入河排污口的，审批时应当征求地方人民政府水行政主管部门或者有关流域管理机构的意见。入河排污口设置和管理的具体办法由国务院生态环境主管部门制定。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 276) "1"
          "水生态环境质量不达标的水功能区，除城乡污水集中处理设施等重要民生工程的入河排污口外，应当严格控制新设、改设、扩大入河排污口。",
         .relatedProvision, "同版第276条在不达标水功能区设定严格控制，并列出重要民生工程例外。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 329) "1"
          "在自然保护地水体、重要渔业水体和其他具有特殊经济文化价值的水体的保护区内，禁止新设排污口；法律、行政法规另有规定的除外。在保护区附近新设排污口，应当科学论证，制定水污染防治方案，采取有效措施保证保护区水体不受污染。",
         .relatedProvision, "同版第329条对特殊水体保护区及其附近的新设排污口另设禁令与义务。"⟩]
     conclusion := "第275条第1款要求新设、改设、扩大入河排污口取得有权机关同意；可能影响防洪、供水、堤防安全、河势稳定的还须征求意见。第276条在不达标水功能区设定严格控制但重要民生工程除外；严格控制仅表达适用状态，不等同于禁止成立，该例外只免于第276条严格控制，不免除第329条对特殊水体保护区内新设排污口的禁令。第329条附近新设义务以新设为限。"
     scopeNote := "只判断第275条第1款程序义务、第276条严格控制是否适用、第329条新设禁令及附近义务触发；不把第276条严格控制改写为禁止或违反，不判断“等”范围、何为重要民生工程、机关裁量、其他法律行政法规例外或既有排污口处理。"
     assumptions := ["同一拟设排污口按行为阶段、水功能区达标情况、项目属性及所处水体保护区域分别核定。"]
     externalFacts := ["新设、改设或扩大行为；是否取得同意、是否可能影响防洪等安全事项、是否征求意见；水功能区是否达标；是否属于城乡污水集中处理设施等重要民生工程；是否处于特殊水体保护区内或附近；法律、行政法规是否另有规定。"] },
   fun f =>
     { consentRequired := .established
       consultationRequired := outletConsultationRequired f
       consentBreach := outletConsentBreach f
       consultationBreach := outletConsultationBreach f
       strictControl := outletStrictControl f
       newOutletProhibited := outletNewProhibited f
       nearbyNewOutletDuty := outletNearbyDuty f }⟩

theorem outletProcedure_iff (f : OutletFacts) :
    let d := outletModel.expected f
    d.consentRequired = .established ∧
      (d.consultationRequired = .established ↔ f.mayAffectSafety = .established) ∧
      (d.consentBreach = .established ↔ f.consentObtained = .negated) ∧
      (d.consultationBreach = .established ↔
        f.mayAffectSafety = .established ∧ f.consultationMade = .negated) := by
  simp [outletModel, outletConsultationRequired, outletConsentBreach,
    outletConsultationBreach, FactStatus.and_eq_established_iff, not_established_iff]

theorem strictControl_iff (f : OutletFacts) :
    (outletModel.expected f).strictControl = .established ↔
      f.waterFunctionAttaining = .negated ∧ f.importantLivelihood = .negated := by
  simp [outletModel, outletStrictControl, FactStatus.and_eq_established_iff,
    not_established_iff]

theorem newOutletBan_iff (f : OutletFacts) :
    let d := outletModel.expected f
    (d.newOutletProhibited = .established ↔
      f.action = .newOutlet ∧ f.inSpecialProtectionZone = .established ∧
        f.qualifyingException = .negated) ∧
    (d.nearbyNewOutletDuty = .established ↔
      f.action = .newOutlet ∧ f.nearSpecialProtectionZone = .established) := by
  rcases f with ⟨action, consent, safety, consulted, attaining, livelihood,
    inZone, nearZone, exception⟩
  cases action <;> cases inZone <;> cases exception <;> cases nearZone <;>
    simp [outletModel, outletNewProhibited, outletNearbyDuty,
      FactStatus.and_eq_established_iff] <;> decide

/-- 第276条重要民生工程例外不豁免第329条特殊水体保护区内的新设禁令。 -/
theorem livelihood_exception_scope (f : OutletFacts)
    (hAction : f.action = .newOutlet)
    (hZone : f.inSpecialProtectionZone = .established)
    (hNoException : f.qualifyingException = .negated)
    (hLivelihood : f.importantLivelihood = .established)
    (hNonattaining : f.waterFunctionAttaining = .negated) :
    let d := outletModel.expected f
    d.strictControl = .negated ∧ d.newOutletProhibited = .established := by
  simp [outletModel, outletStrictControl, outletNewProhibited,
    hAction, hZone, hNoException, hLivelihood, hNonattaining,
    FactStatus.and, FactStatus.not]

/-! ## 四、有毒有害水污染物名录义务与工业废水（第274条、第298条） -/

/-- 同一排污单位的五项第274条第2款义务履行事实；成立表示履行，否定表示未履行。 -/
@[legal_model] structure ToxicDischarge where
  subjectScope : FactStatus
  dischargesListed : FactStatus
  monitored : FactStatus
  riskAssessed : FactStatus
  hazardsChecked : FactStatus
  disclosed : FactStatus
  measuresTaken : FactStatus

@[legal_model] def toxicApplies (x : ToxicDischarge) : FactStatus :=
  x.subjectScope.and x.dischargesListed

@[legal_model] def toxicBreach (x : ToxicDischarge) : FactStatus :=
  (toxicApplies x).and
    (x.monitored.not.or (x.riskAssessed.not.or (x.hazardsChecked.not.or
      (x.disclosed.not.or x.measuresTaken.not))))

@[legal_model] def toxicModel : LegalModel (ToxicDischarge → FactStatus × FactStatus) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 274) "2"
        "排放前款规定名录中所列有毒有害水污染物的企业事业单位和其他生产经营者，应当对排污口和周边环境进行监测，评估环境风险，排查环境安全隐患，并向社会公开有毒有害水污染物信息，采取有效措施防范环境风险。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 274) "1"
          "国务院生态环境主管部门会同国务院卫生健康主管部门，根据对公众健康、生态环境的危害和影响程度，制定公布有毒有害水污染物名录并适时更新，实行风险管理。",
         .relatedProvision, "同版第274条第1款授权制定公布名录，第2款义务以排放名录所列污染物为条件。"⟩]
     conclusion := "第274条第2款义务以主体为企业事业单位或其他生产经营者且排放前款名录所列有毒有害水污染物为前提；监测、评估、排查、公开、防范五项并列，任一已确定未履行即构成违反。"
     scopeNote := "只核第2款排污单位义务；不判断名录制定更新程序、具体风险等级、处罚或未列入名录污染物的其他法律适用。名录或排放事实未定时保留未定。"
     assumptions := ["五项履行事实成立表示履行，否定表示未履行，未定表示待核。"]
     externalFacts := ["主体是否属于企业事业单位或其他生产经营者；是否排放名录所列有毒有害水污染物；五项义务各自履行情况。"] },
   fun x => (toxicApplies x, toxicBreach x)⟩

theorem toxicListObligations_iff (x : ToxicDischarge) :
    let r := toxicModel.expected x
    (r.1 = .established ↔
      x.subjectScope = .established ∧ x.dischargesListed = .established) ∧
    (r.2 = .established ↔
      x.subjectScope = .established ∧ x.dischargesListed = .established ∧
        (x.monitored = .negated ∨ x.riskAssessed = .negated ∨
          x.hazardsChecked = .negated ∨ x.disclosed = .negated ∨
          x.measuresTaken = .negated)) := by
  simp [toxicModel, toxicApplies, toxicBreach, FactStatus.and_eq_established_iff,
    or_established_iff, not_established_iff, and_assoc]

/-- 同一工业废水排放场景的事实。履行类事实成立表示已经履行；`dilutedDischarge`
成立表示存在稀释排放行为。 -/
@[legal_model] structure IndustrialFacts where
  dischargesIndustrialWastewater : FactStatus
  containsToxicHarmful : FactStatus
  allWastewaterCollectedTreated : FactStatus
  categorizedLeakPrevented : FactStatus
  dilutedDischarge : FactStatus
  dischargesToCentralized : FactStatus
  pretreatedToProcessRequirement : FactStatus
  parkArea : FactStatus
  parkFacilityBuilt : FactStatus
  parkMonitoringInstalledNetworked : FactStatus
  parkMonitoringNormal : FactStatus

@[legal_model] def industrialGeneralBreach (x : IndustrialFacts) : FactStatus :=
  x.dischargesIndustrialWastewater.and x.allWastewaterCollectedTreated.not

@[legal_model] def industrialToxicBreach (x : IndustrialFacts) : FactStatus :=
  (x.dischargesIndustrialWastewater.and x.containsToxicHarmful).and
    (x.categorizedLeakPrevented.not.or x.dilutedDischarge)

@[legal_model] def industrialPretreatmentBreach (x : IndustrialFacts) : FactStatus :=
  (x.dischargesIndustrialWastewater.and x.dischargesToCentralized).and
    x.pretreatedToProcessRequirement.not

@[legal_model] def industrialParkBreach (x : IndustrialFacts) : FactStatus :=
  x.parkArea.and
    (x.parkFacilityBuilt.not.or
      (x.parkMonitoringInstalledNetworked.not.or x.parkMonitoringNormal.not))

@[legal_model] structure IndustrialResult where
  generalBreach : FactStatus
  toxicBreach : FactStatus
  pretreatmentBreach : FactStatus
  parkBreach : FactStatus

@[legal_model] def industrialModel : LegalModel (IndustrialFacts → IndustrialResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 298) "1"
        "排放工业废水的企业应当采取有效措施，收集和处理产生的全部废水，防止污染环境。含有毒有害水污染物的工业废水应当分类收集和处理，防止渗漏、流失，不得稀释排放。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 298) "2"
          "工业园区等区域应当配套建设相应的污水集中处理设施，按照规定安装自动监测设备，与生态环境主管部门的监控设备联网，并保证监测设备正常运行。",
         .relatedProvision, "同版第298条第2款对工业园区等区域设建设、安装联网及正常运行义务。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 298) "3"
          "向污水集中处理设施排放工业废水的，应当按照国家规定进行预处理，达到集中处理设施处理工艺要求后，方可排放。",
         .relatedProvision, "同版第298条第3款对向污水集中处理设施排放工业废水的预处理义务。"⟩]
     conclusion := "第298条第1款一般义务以排放工业废水为前提；含有毒有害水污染物的分支另需分类收集处理、防止渗漏流失且不得稀释排放。第3款预处理义务另以向污水集中处理设施排放为前提；第2款义务主体为工业园区等区域。"
     scopeNote := "只核第298条企业及工业园区等区域义务的触发与违反条件；不把稀释排放禁令扩及不含毒有害水污染物的工业废水，不判断集中处理设施运营单位、城镇污水排放标准或处罚。"
     assumptions := ["履行类事实成立表示已履行，否定表示未履行；稀释排放事实成立表示存在稀释排放行为。"]
     externalFacts := ["是否排放工业废水、是否含有毒有害水污染物、是否分类收集处理并防止渗漏流失、是否稀释排放、是否排入污水集中处理设施并达到处理工艺要求、工业园区等区域设施与监测运行情况。"] },
   fun x =>
     { generalBreach := industrialGeneralBreach x
       toxicBreach := industrialToxicBreach x
       pretreatmentBreach := industrialPretreatmentBreach x
       parkBreach := industrialParkBreach x }⟩

theorem industrialWastewater_iff (x : IndustrialFacts) :
    let r := industrialModel.expected x
    (r.generalBreach = .established ↔
      x.dischargesIndustrialWastewater = .established ∧
        x.allWastewaterCollectedTreated = .negated) ∧
    (r.toxicBreach = .established ↔
      x.dischargesIndustrialWastewater = .established ∧
        x.containsToxicHarmful = .established ∧
        (x.categorizedLeakPrevented = .negated ∨ x.dilutedDischarge = .established)) ∧
    (r.pretreatmentBreach = .established ↔
      x.dischargesIndustrialWastewater = .established ∧
        x.dischargesToCentralized = .established ∧
        x.pretreatedToProcessRequirement = .negated) ∧
    (r.parkBreach = .established ↔
      x.parkArea = .established ∧
        (x.parkFacilityBuilt = .negated ∨
          x.parkMonitoringInstalledNetworked = .negated ∨
          x.parkMonitoringNormal = .negated)) := by
  simp [industrialModel, industrialGeneralBreach, industrialToxicBreach,
    industrialPretreatmentBreach, industrialParkBreach,
    FactStatus.and_eq_established_iff, or_established_iff, not_established_iff,
    and_assoc]

/-! ## 五、城镇污水集中处理设施（第303条） -/

/-- 同一排放场景的第303条事实。`influentMeetsStandard` 对应第1款向设施排放水污染物
符合水污染物排放标准；第2款未写明具体标准，`effluentMeetsExternalQualityRequirement`
仅用于并列候选解释“负责＝保证出水达标”的外部核定，不移植第1款标准。 -/
@[legal_model] structure UrbanSewageFacts where
  dischargesToUrbanFacility : FactStatus
  influentMeetsStandard : FactStatus
  isFacilityOperator : FactStatus
  effluentMeetsExternalQualityRequirement : FactStatus

@[legal_model] def urbanInfluentBreach (x : UrbanSewageFacts) : FactStatus :=
  x.dischargesToUrbanFacility.and x.influentMeetsStandard.not

/-- 第303条第2款字面责任归属：运营单位身份触发对出水水质负责的责任状态；
不以出水是否达标改写成违反，也不移植第1款排放标准。 -/
@[legal_model] def urbanOperatorResponsible (x : UrbanSewageFacts) : FactStatus :=
  x.isFacilityOperator

/-- 并列候选解释：把“对出水水质负责”理解为保证出水达到某一外部核定要求；
仅在采用该候选解释且出水不满足外部要求时触发违反，标准内容与后果待复核。 -/
@[legal_model] def urbanOperatorGuaranteeBreach (x : UrbanSewageFacts) : FactStatus :=
  x.isFacilityOperator.and x.effluentMeetsExternalQualityRequirement.not

/-- 字面责任归属不因出水不达标而直接认定违反；与“负责＝保证达标”候选解释
并列，二者结论不同或未定时默认未定，不单选任何一方。 -/
@[legal_model] def urbanOperatorViolationConsensus (x : UrbanSewageFacts) : FactStatus :=
  consensus FactStatus.negated (urbanOperatorGuaranteeBreach x)

@[legal_model] structure UrbanSewageResult where
  influentBreach : FactStatus
  operatorResponsible : FactStatus
  operatorGuaranteeBreach : FactStatus
  operatorViolationConsensus : FactStatus

@[legal_model] def urbanModel : LegalModel (UrbanSewageFacts → UrbanSewageResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 303) "1"
        "向城镇污水集中处理设施排放水污染物，应当符合水污染物排放标准。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 303) "2"
          "城镇污水集中处理设施的运营单位，应当对城镇污水集中处理设施的出水水质负责。",
         .relatedProvision, "同版第303条第2款将出水水质责任分配给城镇污水集中处理设施运营单位。"⟩]
     conclusion := "第303条第1款要求向城镇污水集中处理设施排放水污染物符合排放标准；第2款只将出水水质责任归于运营单位，未写明具体标准。字面读法只触发责任状态；将负责理解为保证达标仅为并列候选解释，二者冲突时违反结论默认未定。"
     scopeNote := "只核第303条第1款进水达标义务、第2款责任归属及并列候选解释的共识状态；不把第1款排放标准移植给第2款，不判断出水是否达标的具体标准、责任内容、超标原因、免责事由、第303条第3款监督检查或处罚。"
     assumptions := ["第1款事实成立表示排放或进水达标；身份类事实成立表示属于运营单位，否定表示不属于，未定表示待核；第2款并列候选的外部出水要求仅作比较。"]
     externalFacts := ["是否向城镇污水集中处理设施排放水污染物及进水水质；是否属于设施运营单位；候选解释下出水是否满足外部核定的水质要求及该要求内容。"] },
   fun x =>
     { influentBreach := urbanInfluentBreach x
       operatorResponsible := urbanOperatorResponsible x
       operatorGuaranteeBreach := urbanOperatorGuaranteeBreach x
       operatorViolationConsensus := urbanOperatorViolationConsensus x }⟩

theorem urbanSewage_iff (x : UrbanSewageFacts) :
    let r := urbanModel.expected x
    (r.influentBreach = .established ↔
      x.dischargesToUrbanFacility = .established ∧
        x.influentMeetsStandard = .negated) ∧
    (r.operatorResponsible = .established ↔
      x.isFacilityOperator = .established) ∧
    (r.operatorGuaranteeBreach = .established ↔
      x.isFacilityOperator = .established ∧
        x.effluentMeetsExternalQualityRequirement = .negated) ∧
    (r.operatorViolationConsensus = .undetermined ↔
      x.isFacilityOperator ≠ .negated ∧
        x.effluentMeetsExternalQualityRequirement ≠ .established) := by
  rcases x with ⟨dis, inf, op, eff⟩
  dsimp only [urbanModel, urbanInfluentBreach, urbanOperatorResponsible,
    urbanOperatorGuaranteeBreach, urbanOperatorViolationConsensus]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [FactStatus.and_eq_established_iff, not_established_iff]
  · rfl
  · simp [FactStatus.and_eq_established_iff, not_established_iff]
  · cases op <;> cases eff <;> simp [consensus, FactStatus.and, FactStatus.not]

/-! ## 六、农田灌溉渠道排放（第311条第2款） -/

/-- 第311条第2款明列的排放物类别；`other` 表示未列入该款的污染物或废水。 -/
@[legal_model, legal_non_action] inductive IrrigationDischargeKind where
  | industrial
  | medical
  | urbanSewage
  | livestockManure
  | aquacultureTailwater
  | agroProcessing
  | other
  deriving DecidableEq, Repr

attribute [legal_auxiliary "未列入第311条第2款明列类别的排放物"] IrrigationDischargeKind.other

@[legal_model] def irrigationKinds : LegalModel (List IrrigationDischargeKind) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 311) "2"
        "禁止向农田灌溉渠道排放工业废水或者医疗污水。向农田灌溉渠道排放城镇污水以及未综合利用的畜禽养殖粪污、水产养殖尾水、农产品加工废水的，应当保证其下游最近的灌溉取水点的水质符合农田灌溉用水水质标准。"
     methods := [.literal]
     conclusion := "第311条第2款明列工业废水、医疗污水、城镇污水、畜禽养殖粪污、水产养殖尾水、农产品加工废水。"
     scopeNote := "只登记本款明列类别；其他排放物不据此登记为明列项。"
     externalFacts := ["排入农田灌溉渠道的废水或粪污属于哪一类别。"] },
   [.industrial, .medical, .urbanSewage, .livestockManure,
     .aquacultureTailwater, .agroProcessing]⟩

@[legal_model] def irrigationKindMapping :
    LegalModel.EnumerationMapping irrigationKinds :=
  { entries :=
      [("工业废水", [.industrial]), ("医疗污水", [.medical]), ("城镇污水", [.urbanSewage]),
       ("畜禽养殖粪污", [.livestockManure]), ("水产养殖尾水", [.aquacultureTailwater]),
       ("农产品加工废水", [.agroProcessing])]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- `notUtilized` 成立表示未综合利用。第311条第2款将“未综合利用的”置于
畜禽养殖粪污、水产养殖尾水、农产品加工废水之前；修饰范围有并列读法：
读法A修饰其后三类，读法B只修饰畜禽养殖粪污。模型不选择其一。 -/
@[legal_model] structure IrrigationFacts where
  kind : IrrigationDischargeKind
  notUtilized : FactStatus
  downstreamIntakeMeetsStandard : FactStatus

@[legal_model] def irrigationProhibited (x : IrrigationFacts) : FactStatus :=
  match x.kind with
  | .industrial | .medical => .established
  | _ => .negated

/-- 读法A：“未综合利用的”修饰畜禽养殖粪污、水产养殖尾水、农产品加工废水三类。 -/
@[legal_model] def irrigationStandardDutyA (x : IrrigationFacts) : FactStatus :=
  match x.kind with
  | .urbanSewage => .established
  | .livestockManure | .aquacultureTailwater | .agroProcessing => x.notUtilized
  | _ => .negated

/-- 读法B：“未综合利用的”只修饰畜禽养殖粪污；水产养殖尾水、农产品加工废水
无论是否综合利用均负下游达标义务。 -/
@[legal_model] def irrigationStandardDutyB (x : IrrigationFacts) : FactStatus :=
  match x.kind with
  | .urbanSewage | .aquacultureTailwater | .agroProcessing => .established
  | .livestockManure => x.notUtilized
  | _ => .negated

@[legal_model] def irrigationBreachA (x : IrrigationFacts) : FactStatus :=
  (irrigationStandardDutyA x).and x.downstreamIntakeMeetsStandard.not

@[legal_model] def irrigationBreachB (x : IrrigationFacts) : FactStatus :=
  (irrigationStandardDutyB x).and x.downstreamIntakeMeetsStandard.not

@[legal_model] def irrigationStandardDutyConsensus (x : IrrigationFacts) : FactStatus :=
  consensus (irrigationStandardDutyA x) (irrigationStandardDutyB x)

@[legal_model] def irrigationBreachConsensus (x : IrrigationFacts) : FactStatus :=
  consensus (irrigationBreachA x) (irrigationBreachB x)

@[legal_model] structure IrrigationResult where
  prohibited : FactStatus
  standardDuty : FactStatus
  standardBreach : FactStatus

@[legal_model] def irrigationReadingAModel : LegalModel (IrrigationFacts → IrrigationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 311) "2"
        "禁止向农田灌溉渠道排放工业废水或者医疗污水。向农田灌溉渠道排放城镇污水以及未综合利用的畜禽养殖粪污、水产养殖尾水、农产品加工废水的，应当保证其下游最近的灌溉取水点的水质符合农田灌溉用水水质标准。"
     methods := [.literal]
     conclusion := "读法A：“未综合利用的”修饰畜禽养殖粪污、水产养殖尾水、农产品加工废水三类；工业废水、医疗污水仍绝对禁止。"
     scopeNote := "与读法B并列，不预设优先；只核第311条第2款，不判断第311条第1款灌溉用水水质。"
     assumptions := ["未综合利用事实成立表示该粪污或尾水未综合利用；下游达标事实成立表示达标，否定表示不达标。"]
     externalFacts := ["排放物类别、是否未综合利用、下游最近灌溉取水点水质是否达标。"] },
   fun x =>
     { prohibited := irrigationProhibited x
       standardDuty := irrigationStandardDutyA x
       standardBreach := irrigationBreachA x }⟩

@[legal_model] def irrigationReadingBModel : LegalModel (IrrigationFacts → IrrigationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 311) "2"
        "禁止向农田灌溉渠道排放工业废水或者医疗污水。向农田灌溉渠道排放城镇污水以及未综合利用的畜禽养殖粪污、水产养殖尾水、农产品加工废水的，应当保证其下游最近的灌溉取水点的水质符合农田灌溉用水水质标准。"
     methods := [.literal, .systematic]
     conclusion := "读法B：“未综合利用的”只修饰畜禽养殖粪污；水产养殖尾水、农产品加工废水无论是否综合利用均负下游达标义务。"
     scopeNote := "与读法A并列，不预设优先；只核第311条第2款，不判断第311条第1款灌溉用水水质。"
     assumptions := ["未综合利用事实仅对畜禽养殖粪污分支起作用；下游达标事实成立表示达标，否定表示不达标。"]
     externalFacts := ["排放物类别、畜禽养殖粪污是否未综合利用、下游最近灌溉取水点水质是否达标。"] },
   fun x =>
     { prohibited := irrigationProhibited x
       standardDuty := irrigationStandardDutyB x
       standardBreach := irrigationBreachB x }⟩

@[legal_model] def irrigationConsensusModel :
    LegalModel (IrrigationFacts → IrrigationResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 311) "2"
        "禁止向农田灌溉渠道排放工业废水或者医疗污水。向农田灌溉渠道排放城镇污水以及未综合利用的畜禽养殖粪污、水产养殖尾水、农产品加工废水的，应当保证其下游最近的灌溉取水点的水质符合农田灌溉用水水质标准。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨irrigationReadingAModel.reading.source, .relatedProvision,
         "读法A：未综合利用修饰三类农业废水。"⟩,
        ⟨irrigationReadingBModel.reading.source, .relatedProvision,
         "读法B：未综合利用只修饰畜禽养殖粪污。"⟩]
     conclusion := "第311条第2款“未综合利用的”修饰范围存在读法A与读法B；两种读法均并列保留，只有结论一致时保留，分歧或未定时默认未定。"
     scopeNote := "不判断第311条第1款灌溉用水水质；不将修饰范围分歧定性为立法漏洞，仅呈列解释与适用争点。"
     assumptions := ["读法A与读法B对同一事实分别计算；共识合并仅在二者同取成立或同取否定时保留确定结论。"]
     externalFacts := ["排放物类别、是否未综合利用、下游最近灌溉取水点水质是否达标。"] },
   fun x =>
     { prohibited := irrigationProhibited x
       standardDuty := irrigationStandardDutyConsensus x
       standardBreach := irrigationBreachConsensus x }⟩

theorem irrigation_readingA_iff (x : IrrigationFacts) :
    let r := irrigationReadingAModel.expected x
    (r.prohibited = .established ↔ x.kind = .industrial ∨ x.kind = .medical) ∧
    (r.standardDuty = .established ↔
      x.kind = .urbanSewage ∨
        ((x.kind = .livestockManure ∨ x.kind = .aquacultureTailwater ∨
          x.kind = .agroProcessing) ∧ x.notUtilized = .established)) ∧
    (r.standardBreach = .established ↔
      (x.kind = .urbanSewage ∨
        ((x.kind = .livestockManure ∨ x.kind = .aquacultureTailwater ∨
          x.kind = .agroProcessing) ∧ x.notUtilized = .established)) ∧
        x.downstreamIntakeMeetsStandard = .negated) := by
  simp [irrigationReadingAModel, irrigationProhibited, irrigationStandardDutyA,
    irrigationBreachA,
    FactStatus.and_eq_established_iff, not_established_iff]
  cases x.kind <;> simp

theorem irrigation_readingB_iff (x : IrrigationFacts) :
    let r := irrigationReadingBModel.expected x
    (r.prohibited = .established ↔ x.kind = .industrial ∨ x.kind = .medical) ∧
    (r.standardDuty = .established ↔
      x.kind = .urbanSewage ∨
        (x.kind = .livestockManure ∧ x.notUtilized = .established) ∨
        x.kind = .aquacultureTailwater ∨ x.kind = .agroProcessing) ∧
    (r.standardBreach = .established ↔
      (x.kind = .urbanSewage ∨
        (x.kind = .livestockManure ∧ x.notUtilized = .established) ∨
        x.kind = .aquacultureTailwater ∨ x.kind = .agroProcessing) ∧
        x.downstreamIntakeMeetsStandard = .negated) := by
  simp [irrigationReadingBModel, irrigationProhibited, irrigationStandardDutyB,
    irrigationBreachB,
    FactStatus.and_eq_established_iff, not_established_iff]
  cases x.kind <;> simp

theorem irrigation_consensus_iff (x : IrrigationFacts) :
    let r := irrigationConsensusModel.expected x
    (r.prohibited = .established ↔ x.kind = .industrial ∨ x.kind = .medical) ∧
    (r.standardDuty = .established ↔
      (x.kind = .urbanSewage ∨
        ((x.kind = .livestockManure ∨ x.kind = .aquacultureTailwater ∨
          x.kind = .agroProcessing) ∧ x.notUtilized = .established)) ∧
      (x.kind = .urbanSewage ∨
        (x.kind = .livestockManure ∧ x.notUtilized = .established) ∨
        x.kind = .aquacultureTailwater ∨ x.kind = .agroProcessing)) ∧
    (r.standardBreach = .established ↔
      ((x.kind = .urbanSewage ∨
        ((x.kind = .livestockManure ∨ x.kind = .aquacultureTailwater ∨
          x.kind = .agroProcessing) ∧ x.notUtilized = .established)) ∧
        x.downstreamIntakeMeetsStandard = .negated) ∧
      ((x.kind = .urbanSewage ∨
        (x.kind = .livestockManure ∧ x.notUtilized = .established) ∨
        x.kind = .aquacultureTailwater ∨ x.kind = .agroProcessing) ∧
        x.downstreamIntakeMeetsStandard = .negated)) := by
  rcases x with ⟨kind, notUtil, meets⟩
  cases kind <;> cases notUtil <;> cases meets <;> decide

theorem irrigation_consensus_undetermined_on_conflict (x : IrrigationFacts)
    (h : (irrigationReadingAModel.expected x).standardBreach ≠
      (irrigationReadingBModel.expected x).standardBreach) :
    (irrigationConsensusModel.expected x).standardBreach = .undetermined := by
  dsimp only [irrigationReadingAModel, irrigationReadingBModel,
    irrigationConsensusModel] at h ⊢
  exact consensus_undetermined_of_ne (irrigationBreachA x) (irrigationBreachB x) h

example :
    let x : IrrigationFacts :=
      { kind := .aquacultureTailwater, notUtilized := .negated,
        downstreamIntakeMeetsStandard := .negated }
    (irrigationReadingAModel.expected x).standardBreach = .negated ∧
      (irrigationReadingBModel.expected x).standardBreach = .established ∧
      (irrigationConsensusModel.expected x).standardBreach = .undetermined := by
  decide

/-! ## 七、船舶水污染（第312条第2至4款、第313条） -/

@[legal_model] structure VesselFacts where
  hasResidualOil : FactStatus
  residualOilRecovered : FactStatus
  residualOilDischarged : FactStatus
  garbageDumped : FactStatus
  loadsOilOrToxicCargo : FactStatus
  overflowLeakPrevention : FactStatus
  internationalRouteInland : FactStatus
  dischargesBallastWater : FactStatus
  ballastTreatedOrEquivalent : FactStatus
  /-- 第313条第二句未限定主体；按字面理解为所有船舶排放不符合规定压载水。
  存在仅限第一句国际航线内河船舶的限缩读法，留待法学复核。 -/
  dischargedNonCompliantBallast : FactStatus

@[legal_model] def vesselRecoveryBreach (x : VesselFacts) : FactStatus :=
  x.hasResidualOil.and x.residualOilRecovered.not

@[legal_model] def vesselOilDischargeBreach (x : VesselFacts) : FactStatus :=
  x.residualOilDischarged

@[legal_model] def vesselGarbageBreach (x : VesselFacts) : FactStatus :=
  x.garbageDumped

@[legal_model] def vesselCargoPreventionBreach (x : VesselFacts) : FactStatus :=
  x.loadsOilOrToxicCargo.and x.overflowLeakPrevention.not

@[legal_model] def vesselBallastTreatmentBreach (x : VesselFacts) : FactStatus :=
  (x.internationalRouteInland.and x.dischargesBallastWater).and
    x.ballastTreatedOrEquivalent.not

@[legal_model] def vesselNonCompliantBallastBreach (x : VesselFacts) : FactStatus :=
  x.dischargedNonCompliantBallast

@[legal_model] structure VesselResult where
  recoveryBreach : FactStatus
  oilDischargeBreach : FactStatus
  garbageDumpBreach : FactStatus
  cargoPreventionBreach : FactStatus
  ballastTreatmentBreach : FactStatus
  nonCompliantBallastBreach : FactStatus

@[legal_model] def vesselModel : LegalModel (VesselFacts → VesselResult) :=
  ⟨{ source := SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 312) "2"
        "船舶的残油、废油应当回收，禁止排入水体。"
     methods := [.literal, .systematic]
     supporting :=
       [⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 312) "3"
          "禁止向水体倾倒船舶垃圾。",
         .relatedProvision, "同版第312条第3款禁止向水体倾倒船舶垃圾。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 312) "4"
          "船舶装载运输油类、有毒有害货物，应当采取防止溢流和渗漏的措施，防止货物落水造成水污染。",
         .relatedProvision, "同版第312条第4款对装载运输油类、有毒有害货物设防溢流渗漏义务。"⟩,
        ⟨SourceText.fromFamily codeFamily .code2026 (ArticleId.ordinary 313) "1"
          "进入中华人民共和国内河的国际航线船舶排放压载水的，应当采用压载水处理装置或者采取其他等效措施，对压载水进行灭活等处理。禁止排放不符合规定的船舶压载水。",
         .relatedProvision, "同版第313条对进入内河的国际航线船舶压载水处理及不符合规定压载水排放设规则。"⟩]
     conclusion := "第312条第2至4款分别规定残油废油回收与禁排、禁止倾倒船舶垃圾、装载油类或有毒有害货物的防溢流渗漏义务；第313条第一句对进入内河的国际航线船舶设压载水处理义务，第二句按字面普遍禁止排放不符合规定的船舶压载水。"
     scopeNote := "只判断第312条第2至4款及第313条的违反触发；第313条第二句按字面适用于所有船舶，是否应限缩为仅第一句的国际航线内河船舶留待法学复核；不判断第312条第1款排放标准、第314条设备证书、第316条过驳审批与冲滩拆解禁令或第296条海洋污染排除。"
     assumptions := ["回收、防溢流渗漏、压载水处理等履行事实成立表示已履行，否定表示未履行；排放、倾倒、排放不符合规定压载水事实成立表示行为发生。"]
     externalFacts := ["是否存在残油废油及是否回收、是否排入水体；是否倾倒船舶垃圾；是否装载运输油类或有毒有害货物及是否采取防溢流渗漏措施；是否属于进入内河的国际航线船舶、是否排放压载水及是否处理或采取等效措施；是否排放不符合规定的压载水。"] },
   fun x =>
     { recoveryBreach := vesselRecoveryBreach x
       oilDischargeBreach := vesselOilDischargeBreach x
       garbageDumpBreach := vesselGarbageBreach x
       cargoPreventionBreach := vesselCargoPreventionBreach x
       ballastTreatmentBreach := vesselBallastTreatmentBreach x
       nonCompliantBallastBreach := vesselNonCompliantBallastBreach x }⟩

theorem vessel_iff (x : VesselFacts) :
    let r := vesselModel.expected x
    (r.recoveryBreach = .established ↔
      x.hasResidualOil = .established ∧ x.residualOilRecovered = .negated) ∧
    (r.oilDischargeBreach = .established ↔ x.residualOilDischarged = .established) ∧
    (r.garbageDumpBreach = .established ↔ x.garbageDumped = .established) ∧
    (r.cargoPreventionBreach = .established ↔
      x.loadsOilOrToxicCargo = .established ∧
        x.overflowLeakPrevention = .negated) ∧
    (r.ballastTreatmentBreach = .established ↔
      x.internationalRouteInland = .established ∧
        x.dischargesBallastWater = .established ∧
        x.ballastTreatedOrEquivalent = .negated) ∧
    (r.nonCompliantBallastBreach = .established ↔
      x.dischargedNonCompliantBallast = .established) := by
  simp [vesselModel, vesselRecoveryBreach, vesselOilDischargeBreach,
    vesselGarbageBreach, vesselCargoPreventionBreach, vesselBallastTreatmentBreach,
    vesselNonCompliantBallastBreach, FactStatus.and_eq_established_iff,
    not_established_iff, and_assoc]

end CnLaw.Semantics.Ecology.EcologicalCode.WaterPollution
