import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国领海及毗连区法》第2、3、4、5、7、11、12、13条 · 海域划分、主权范围与管制门控

1992-02-25 通过、公布，依第17条自公布之日起施行。全国目录按施行日定位
cn_02_022。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Constitutional.S022）。

本专题只核第2条内水定义、第3条领海宽度十二海里与外部界限、第4条
毗连区宽度十二海里与外部界限二十四海里、第5条主权及于上空海床底土、
第7条外国潜水艇和其他潜水器的海面航行与展示旗帜义务、第11条领海内
科学研究海洋作业的批准与非法进入处理、第12条外国航空器进入领海上空
的条件，以及第13条毗连区五类法律管制权。第6、8、10条外国船舶通过
与第14条紧追已有既有专题登记（TerritorialSea.Passage 及全国审计），
本专题不重证。点位与领海基线最近点的距离（海里，有理数）及各事实
认定作为外部核定输入；距离分类以基线向海一侧为前提，基线向陆一侧
的水域按第2条另行判断。
-/

namespace CnLaw.Semantics.Constitutional.TerritorialSea.ZonesAndControl
open CnLaw CnLaw.Organization

/-- 内水地位（第2条第3款）：领海基线向陆地一侧的水域为内水。
向陆一侧与水域两要件以强克莱尼逻辑组合：任一被否定即不成立，
无被否定而有未定则未定。 -/
@[legal_model] def internalWatersStatus :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 2, "3"⟩,
        "中华人民共和国领海基线向陆地一侧的水域为中华人民共和国的内水。"⟩
     methods := [.literal]
     conclusion := "基线向陆地一侧且为水域者为内水；任一要件被否定即不按本款成立。"
     scopeNote := "点位在基线哪一侧、是否为水域由外部测绘事实核定；陆地领土本身不因在基线向陆一侧而成为内水。"
     externalFacts := ["点位是否在领海基线向陆地一侧", "点位是否为水域"] },
   fun landward water => landward.and water⟩

theorem internalWaters_iff (a b : FactStatus) :
    internalWatersStatus.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem internalWaters_negated_of_land (a : FactStatus) :
    internalWatersStatus.expected a .negated = .negated := by
  cases a <;> rfl

theorem internalWaters_undetermined_propagates :
    internalWatersStatus.expected .established .undetermined =
        .undetermined ∧
      internalWatersStatus.expected .undetermined .established =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 基线向海一侧点位的海域类别（第3、4条）：领海与毗连区两类。 -/
@[legal_model, legal_non_action] inductive SeaZone where
  | territorialSea
  | contiguousZone
  deriving DecidableEq, Repr

@[legal_model] def seaZones : LegalModel (List SeaZone) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 4, "1"⟩,
        "中华人民共和国毗连区为领海以外邻接领海的一带海域。毗连区的宽度为十二海里。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_02_022", "1992-02-25", 3, "1"⟩,
          "中华人民共和国领海的宽度从领海基线量起为十二海里。"⟩,
         .relatedProvision, "领海宽度从领海基线量起为十二海里。"⟩]
     methods := [.literal]
     conclusion := "基线向海一侧依次为领海与领海以外邻接领海的毗连区。"
     scopeNote := "毗连区以外不属于本法划分的两类海域，其法律地位按其他法律核定。" },
   [.territorialSea, .contiguousZone]⟩

@[legal_model] def seaZonesMapping :
    LegalModel.EnumerationMapping seaZones where
  entries := [("领海", [.territorialSea]), ("毗连区", [.contiguousZone])]

/-- 按与领海基线最近点的距离划分海域（第3、4条）：距离以海里计为
有理数，点位在基线向海一侧。领海外部界限为距基线最近点等于十二
海里的线，毗连区外部界限为等于二十四海里的线；本模型把界限线本身
计入其内侧海域。距离为负属非法输入，返回外层 `none`；毗连区以外返回 `some none`。 -/
@[legal_model] def zoneOfDistance : LegalModel (Rat → Option (Option SeaZone)) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 3, "3"⟩,
        "中华人民共和国领海的外部界限为一条其每一点与领海基线的最近点距离等于十二海里的线。"⟩
     supporting :=
       [⟨⟨⟨.registered "cn_02_022", "1992-02-25", 4, "2"⟩,
          "中华人民共和国毗连区的外部界限为一条其每一点与领海基线的最近点距离等于二十四海里的线。"⟩,
         .relatedProvision, "毗连区外部界限距领海基线最近点等于二十四海里。"⟩,
        ⟨⟨⟨.registered "cn_02_022", "1992-02-25", 3, "2"⟩,
          "中华人民共和国领海基线采用直线基线法划定，由各相邻基点之间的直线连线组成。"⟩,
         .relatedProvision, "领海基线采用直线基线法划定。"⟩]
     methods := [.literal]
     conclusion := "距基线最近点不超过十二海里为领海，超过十二海里而不超过二十四海里为毗连区，超过二十四海里在毗连区以外（返回外层有值、内层无值，与非法输入的外层无值相区别）。"
     scopeNote := "距离为点位与基线最近点的距离，由外部测绘核定；点位在基线向海一侧为前提，基线本身（距离为零）计入领海一侧，界限线归属待法学复核。"
     externalFacts := ["点位与领海基线最近点的距离（海里）", "点位在领海基线向海一侧"] },
   fun d =>
     if d < 0 then none
     else if d ≤ 12 then some (some .territorialSea)
     else if d ≤ 24 then some (some .contiguousZone)
     else some none⟩

theorem zoneOfDistance_none_iff (d : Rat) :
    zoneOfDistance.expected d = none ↔ d < 0 := by
  by_cases h : d < 0
  · simp [zoneOfDistance, h]
  · by_cases h2 : d ≤ 12 <;> by_cases h3 : d ≤ 24 <;>
      simp [zoneOfDistance, h, h2, h3]

theorem zoneOfDistance_territorial_iff (d : Rat) :
    zoneOfDistance.expected d = some (some .territorialSea) ↔ 0 ≤ d ∧ d ≤ 12 := by
  by_cases h1 : d < 0 <;> by_cases h2 : d ≤ 12 <;>
    simp [zoneOfDistance, h1, h2] <;> grind

theorem zoneOfDistance_contiguous_iff (d : Rat) :
    zoneOfDistance.expected d = some (some .contiguousZone) ↔ 12 < d ∧ d ≤ 24 := by
  by_cases h1 : d < 0 <;> by_cases h2 : d ≤ 12 <;> by_cases h3 : d ≤ 24 <;>
    simp [zoneOfDistance, h1, h2, h3] <;> grind

theorem zoneOfDistance_beyond_iff (d : Rat) :
    zoneOfDistance.expected d = some none ↔ 24 < d := by
  by_cases h1 : d < 0 <;> by_cases h2 : d ≤ 12 <;> by_cases h3 : d ≤ 24 <;>
    simp [zoneOfDistance, h1, h2, h3] <;> grind

theorem zoneOfDistance_boundaries :
    zoneOfDistance.expected 0 = some (some .territorialSea) ∧
    zoneOfDistance.expected (23 / 2) = some (some .territorialSea) ∧
    zoneOfDistance.expected 12 = some (some .territorialSea) ∧
    zoneOfDistance.expected (25 / 2) = some (some .contiguousZone) ∧
    zoneOfDistance.expected (47 / 2) = some (some .contiguousZone) ∧
    zoneOfDistance.expected 24 = some (some .contiguousZone) ∧
    zoneOfDistance.expected (49 / 2) = some none ∧
    zoneOfDistance.expected (-1 / 2) = none := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (zoneOfDistance_territorial_iff 0).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_territorial_iff _).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_territorial_iff 12).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_contiguous_iff _).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_contiguous_iff _).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_contiguous_iff 24).mpr ⟨by grind, by grind⟩
  · exact (zoneOfDistance_beyond_iff _).mpr (by grind)
  · exact (zoneOfDistance_none_iff _).mpr (by grind)

theorem zoneOfDistance_partition (d : Rat) (hd : 0 ≤ d) :
    zoneOfDistance.expected d = some (some .territorialSea) ∨
    zoneOfDistance.expected d = some (some .contiguousZone) ∨
    zoneOfDistance.expected d = some none := by
  by_cases h2 : d ≤ 12
  · exact Or.inl ((zoneOfDistance_territorial_iff d).mpr ⟨hd, h2⟩)
  · by_cases h3 : d ≤ 24
    · exact Or.inr (Or.inl
        ((zoneOfDistance_contiguous_iff d).mpr ⟨by grind, h3⟩))
    · exact Or.inr (Or.inr
        ((zoneOfDistance_beyond_iff d).mpr (by grind)))

theorem zoneOfDistance_territorial_monotone (d₁ d₂ : Rat)
    (h : d₁ ≤ d₂) (hd : 0 ≤ d₁)
    (hz : zoneOfDistance.expected d₂ = some (some .territorialSea)) :
    zoneOfDistance.expected d₁ = some (some .territorialSea) := by
  rw [zoneOfDistance_territorial_iff] at hz ⊢
  exact ⟨hd, by grind⟩

theorem zoneOfDistance_contiguous_width :
    (24 : Rat) - 12 = 12 ∧
    zoneOfDistance.expected (12 + 12) = some (some .contiguousZone) := by
  exact ⟨by grind, (zoneOfDistance_contiguous_iff _).mpr ⟨by grind, by grind⟩⟩

/-- 领海主权范围（第5条）：对领海的主权及于领海上空、领海的海床
及底土。点位在领海内成立时三者同时成立；不在领海时本条不给出结论
（点位可能在内水或陆地领土，主权可依其他依据成立），三者均保留
未定，不把不适用编码成无主权；是否在领海未定时同样未定。 -/
@[legal_model] def sovereigntyScope :
    LegalModel (FactStatus → FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 5, "1"⟩,
        "中华人民共和国对领海的主权及于领海上空、领海的海床及底土。"⟩
     methods := [.literal]
     conclusion := "领海主权同时及于领海上空、领海的海床及底土。"
     scopeNote := "仅核领海主权及于的空间范围；点位不在领海时本条无结论，不推出空域、海床或底土无主权，内水与陆地领土主权依其他依据另核。"
     externalFacts := ["点位是否在中华人民共和国领海内"] },
   fun inTerritorialSea => match inTerritorialSea with
     | .established => (.established, .established, .established)
     | _ => (.undetermined, .undetermined, .undetermined)⟩

theorem sovereigntyScope_established_iff (s : FactStatus) :
    sovereigntyScope.expected s = (.established, .established, .established) ↔
      s = .established := by
  cases s <;> decide

theorem sovereigntyScope_undetermined_propagates :
    sovereigntyScope.expected .undetermined =
      (.undetermined, .undetermined, .undetermined) ∧
    sovereigntyScope.expected .negated =
      (.undetermined, .undetermined, .undetermined) := by
  exact ⟨rfl, rfl⟩

/-- 外国潜水艇和其他潜水器通过领海的义务（第7条）：必须在海面航行
并展示其旗帜。义务适用与违反分开判断：主体与通过均成立时义务成立，
义务成立而海面航行、展示旗帜未同时履行时违反本条。 -/
@[legal_model] def submarineDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 7, "1"⟩,
        "外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。"⟩
     methods := [.literal]
     conclusion := "外国潜水艇和其他潜水器通过领海时，必须在海面航行并展示其旗帜。"
     scopeNote := "主体类别与通过事实由外部核定；无害通过的一般条件按第6、8条另核。"
     externalFacts := ["是否为外国潜水艇或者其他潜水器", "是否通过中华人民共和国领海"] },
   fun subject passing => subject.and passing⟩

theorem submarineDuty_iff (a b : FactStatus) :
    submarineDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_model] def submarineBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 7, "1"⟩,
        "外国潜水艇和其他潜水器通过中华人民共和国领海，必须在海面航行，并展示其旗帜。"⟩
     methods := [.literal]
     conclusion := "义务适用而未在海面航行或者未展示旗帜者，违反第7条。"
     scopeNote := "首参取同一航次的义务适用结果；海面航行与展示旗帜须同时履行。"
     externalFacts := ["义务是否适用", "是否在海面航行", "是否展示其旗帜"] },
   fun duty surfaced flag => duty.and (surfaced.and flag).not⟩

theorem submarineBreach_iff (d s f : FactStatus) :
    submarineBreach.expected d s f = .established ↔
      d = .established ∧ (s = .negated ∨ f = .negated) := by
  cases d <;> cases s <;> cases f <;> decide

theorem submarineBreach_negated_of_compliant (d : FactStatus) :
    submarineBreach.expected d .established .established = .negated := by
  cases d <;> rfl

theorem submarineBreach_undetermined_propagates :
    submarineBreach.expected .established .undetermined .established =
        .undetermined ∧
      submarineBreach.expected .undetermined .negated .established =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 领海内科学研究、海洋作业的批准要求（第11条第1款）：任何国际
组织、外国的组织或者个人在领海内进行此类活动，须经批准并遵守
中华人民共和国法律、法规。 -/
@[legal_model] def researchApprovalDuty :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 11, "1"⟩,
        "任何国际组织、外国的组织或者个人，在中华人民共和国领海内进行科学研究、海洋作业等活动，须经中华人民共和国政府或者其有关主管部门批准，遵守中华人民共和国法律、法规。"⟩
     methods := [.literal]
     conclusion := "国际组织、外国的组织或者个人在领海内进行科学研究、海洋作业等活动，须经批准并遵守中华人民共和国法律、法规。"
     scopeNote := "主体类别与活动地点、性质由外部核定；批准的具体机关与程序按有关规定另核。"
     externalFacts := ["是否为国际组织、外国的组织或者个人",
       "是否在领海内进行科学研究、海洋作业等活动"] },
   fun actor activity => actor.and activity⟩

theorem researchApprovalDuty_iff (a b : FactStatus) :
    researchApprovalDuty.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

/-- 非法进入领海进行科学研究、海洋作业的处理门控（第11条第2款）：
国际组织、外国的组织或者个人已进入并进行此类活动而未经批准者，
由有关机关依法处理；主体不属于前款范围或未进入时不触发本款处理，
主体、进入或批准未定且其他要件无已知反证时处理地位未定，不把未定
当作未经批准；任一确定反证（主体不属于前款范围、未进入或已批准）
即不触发本款处理，未定不能覆盖确定反证。 -/
@[legal_model] def researchHandling :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 11, "2"⟩,
        "违反前款规定，非法进入中华人民共和国领海进行科学研究、海洋作业等活动的，由中华人民共和国有关机关依法处理。"⟩
     methods := [.literal]
     conclusion := "非法进入领海进行科学研究、海洋作业等活动的，由有关机关依法处理。"
     scopeNote := "主体限于前款的国际组织、外国的组织或者个人；未定保留以其他要件无已知反证为限，任一确定反证即不触发；处理的具体方式依法另核。"
     externalFacts := ["是否为国际组织、外国的组织或者个人",
       "是否已进入领海进行科学研究、海洋作业等活动", "是否经批准"] },
   fun actor entered approved => (actor.and entered).and approved.not⟩

theorem researchHandling_iff (actor e a : FactStatus) :
    researchHandling.expected actor e a = .established ↔
      actor = .established ∧ e = .established ∧ a = .negated := by
  cases actor <;> cases e <;> cases a <;> decide

theorem researchHandling_negated_iff (actor e a : FactStatus) :
    researchHandling.expected actor e a = .negated ↔
      actor = .negated ∨ e = .negated ∨ a = .established := by
  cases actor <;> cases e <;> cases a <;> decide

theorem researchHandling_undetermined_iff (actor e a : FactStatus) :
    researchHandling.expected actor e a = .undetermined ↔
      actor ≠ .negated ∧ e ≠ .negated ∧ a ≠ .established ∧
        (actor = .undetermined ∨ e = .undetermined ∨
          a = .undetermined) := by
  cases actor <;> cases e <;> cases a <;> decide

theorem researchHandling_not_entered (actor a : FactStatus) :
    researchHandling.expected actor .negated a = .negated ∧
      researchHandling.expected .negated .established a = .negated := by
  cases actor <;> cases a <;> exact ⟨rfl, rfl⟩

theorem researchHandling_undetermined_propagates :
    researchHandling.expected .established .established .undetermined =
        .undetermined ∧
      researchHandling.expected .undetermined .established .negated =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 外国航空器进入领海上空的条件（第12条）：只有根据协定、协议，
或者经批准或者接受，方可进入。两条路径任一成立即满足本条条件，
两者均被否定才不满足，有未定而无成立则未定。 -/
@[legal_model] def aircraftEntryPermitted :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 12, "1"⟩,
        "外国航空器只有根据该国政府与中华人民共和国政府签订的协定、协议，或者经中华人民共和国政府或者其授权的机关批准或者接受，方可进入中华人民共和国领海上空。"⟩
     methods := [.literal]
     conclusion := "外国航空器进入领海上空，须有协定、协议依据，或者经批准或者接受。"
     scopeNote := "协定、协议与批准、接受的具体范围由外部核定；本条条件满足不排除其他法律的要求。"
     externalFacts := ["是否有协定、协议依据", "是否经批准或者接受"] },
   fun agreement approved => agreement.or approved⟩

theorem aircraftEntryPermitted_iff (a b : FactStatus) :
    aircraftEntryPermitted.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

theorem aircraftEntryPermitted_negated_iff (a b : FactStatus) :
    aircraftEntryPermitted.expected a b = .negated ↔
      a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

theorem aircraftEntryPermitted_undetermined_propagates :
    aircraftEntryPermitted.expected .negated .undetermined = .undetermined ∧
      aircraftEntryPermitted.expected .undetermined .undetermined =
        .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 第13条毗连区管制涉及的五类法律、法规。 -/
@[legal_model, legal_non_action] inductive ControlCategory where
  | security
  | customs
  | finance
  | sanitation
  | entryExit
  deriving DecidableEq, Repr

@[legal_model] def controlCategories : LegalModel (List ControlCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 13, "1"⟩,
        "中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。"⟩
     methods := [.literal]
     conclusion := "毗连区管制限于安全、海关、财政、卫生、入境出境管理五类法律、法规。"
     scopeNote := "行为是否属于该五类、违反发生地是否在陆地领土、内水或者领海内，由外部核定。" },
   [.security, .customs, .finance, .sanitation, .entryExit]⟩

@[legal_model] def controlCategoriesMapping :
    LegalModel.EnumerationMapping controlCategories where
  entries := [("安全", [.security]), ("海关", [.customs]),
    ("财政", [.finance]), ("卫生", [.sanitation]),
    ("入境出境管理", [.entryExit])]

theorem controlCategories_count :
    controlCategories.expected.length = 5 := rfl

/-- 毗连区管制权门控（第13条）：在毗连区内，为防止和惩处在其陆地
领土、内水或者领海内违反安全、海关、财政、卫生或者入境出境管理
法律、法规的行为，有权行使管制权。距离落入毗连区本身不单独充分：
次参所含的地域与五类限定同样须成立。 -/
@[legal_model] def contiguousControl :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_022", "1992-02-25", 13, "1"⟩,
        "中华人民共和国有权在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反有关安全、海关、财政、卫生或者入境出境管理的法律、法规的行为行使管制权。"⟩
     methods := [.literal]
     conclusion := "在毗连区内，为防止和惩处在其陆地领土、内水或者领海内违反安全、海关、财政、卫生或者入境出境管理法律、法规的行为，有权行使管制权；仅凭距离落入毗连区不能判定管制权，次参的地域与五类限定须同时成立。"
     scopeNote := "次参为行为属于五类且违反发生地在陆地领土、内水或者领海内的整体事实；管制的具体措施依法另核。"
     externalFacts := ["是否在毗连区内",
       "行为是否属于五类法律、法规且违反发生地在陆地领土、内水或者领海内"] },
   fun inZone listed => inZone.and listed⟩

theorem contiguousControl_iff (a b : FactStatus) :
    contiguousControl.expected a b = .established ↔
      a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

theorem contiguousControl_negated_iff (a b : FactStatus) :
    contiguousControl.expected a b = .negated ↔
      a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

theorem contiguousControl_undetermined_iff (a b : FactStatus) :
    contiguousControl.expected a b = .undetermined ↔
      a ≠ .negated ∧ b ≠ .negated ∧
        (a = .undetermined ∨ b = .undetermined) := by
  cases a <;> cases b <;> decide

theorem contiguousControl_undetermined_propagates :
    contiguousControl.expected .established .undetermined = .undetermined ∧
      contiguousControl.expected .undetermined .established = .undetermined ∧
      contiguousControl.expected .negated .undetermined = .negated := by
  exact ⟨rfl, rfl, rfl⟩

/-- 距离与管制的衔接（第4、13条）：距基线最近点超过十二海里而不
超过二十四海里只是行使地点的界限条件；本定理另把次参固定为成立，
即为防止和惩处在其陆地领土、内水或者领海内违反安全、海关、财政、
卫生或者入境出境管理法律、法规的行为时，毗连区管制权才成立，不能
只凭海里数判定。距离不超过十二海里时不在毗连区，本条管制不触发。 -/
theorem contiguousControl_of_distance (d : Rat)
    (hd : 12 < d ∧ d ≤ 24) :
    contiguousControl.expected
        (if zoneOfDistance.expected d = some (some .contiguousZone)
         then .established else .negated) .established = .established := by
  simp only [(zoneOfDistance_contiguous_iff d).mpr hd, ite_true]
  rfl

theorem contiguousControl_distance_examples :
    contiguousControl.expected
        (if zoneOfDistance.expected 18 = some (some .contiguousZone)
         then .established else .negated) .established = .established ∧
      contiguousControl.expected
        (if zoneOfDistance.expected 18 = some (some .contiguousZone)
         then .established else .negated) .negated = .negated ∧
      contiguousControl.expected
        (if zoneOfDistance.expected 18 = some (some .contiguousZone)
         then .established else .negated) .undetermined = .undetermined := by
  have h : zoneOfDistance.expected 18 = some (some .contiguousZone) :=
    (zoneOfDistance_contiguous_iff 18).mpr ⟨by grind, by grind⟩
  simp only [h, ite_true]
  exact ⟨rfl, rfl, rfl⟩

theorem contiguousControl_not_in_territorial (d : Rat)
    (hd : 0 ≤ d ∧ d ≤ 12) (listed : FactStatus) :
    contiguousControl.expected
        (if zoneOfDistance.expected d = some (some .contiguousZone)
         then .established else .negated) listed = .negated := by
  have h : zoneOfDistance.expected d ≠ some (some .contiguousZone) := by
    intro hz
    rw [zoneOfDistance_contiguous_iff] at hz
    grind
  simp only [h, ite_false]
  cases listed <;> rfl

end CnLaw.Semantics.Constitutional.TerritorialSea.ZonesAndControl
