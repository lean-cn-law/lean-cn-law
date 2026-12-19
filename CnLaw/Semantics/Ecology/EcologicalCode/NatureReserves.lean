import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》自然保护地核心规则

《中华人民共和国生态环境法典》自 2026-08-15 施行（编号 `cn_07_001`）。本模块按
仓内全国骨架 `CnLawNational/S/Ecology/S001/Part007.lean` 及来源锚点
`lexifina/china-law@8cfb75cfc5` 的逐条原文，建模第 859、861、864、867、868 条中
可判定的分类、分区、授权与禁止规则。

阅读导航：
- 第 859 条：自然保护地三类分类顺序与“范围不得交叉重叠”禁令；
- 第 861 条：国家公园、自然保护区的核心保护区划定条件，自然公园按一般控制区管理
  及“法律法规另有规定的，依照其规定”但书；
- 第 864 条：一般控制区辅助设施设备的授权条件，以及“与保护目标不一致的参观、旅游
  等项目”禁令；对“可以”只作授权性前提判断，不作义务或无禁止推定；
- 第 867 条第 2 款：国家公园界线标志禁令；“擅自”按文义限定拆除、移动；
- 第 868 条：国家公园、自然保护区季节性差别管控的授权条件（自然公园不在本款范围）。

三值 `FactStatus.established` 表示所命名的条件成立，`negated` 表示否定，`undetermined`
表示未核定。禁止类模型的成立表示“禁止条件被触发”（不是合法），授权类模型的成立表示
“本条授权前提已具备”（不是必须实施，也不因条件欠缺直接推出禁止）。条文未规定的事项、
开放概念与外部法内容均留作外部输入；模型不判断个案处罚、管辖或跨法责任。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.NatureReserves

open CnLaw CnLaw.Organization

/-! ## 第 859 条：分类与范围不得交叉重叠 -/

@[legal_model, legal_non_action] inductive ReserveCategory where
  | nationalPark | natureReserve | naturePark
  deriving DecidableEq

@[legal_model] def categories : LegalModel (List ReserveCategory) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 859, "1"⟩,
        "国家实行自然保护地分类分级管理。自然保护地按生态价值和保护强度高低依次分为国家公园、自然保护区和自然公园。自然保护区和自然公园分为国家级和省级。"⟩
     methods := [.literal]
     conclusion := "国家公园、自然保护区、自然公园依次对应由高到低的分类序列。"
     scopeNote := "只列明三类名称及其顺序，不另行决定国家级、省级分级个案，也不将自然公园解释为无保护要求。"
     externalFacts := ["具体保护地所属类别。"] },
   [ReserveCategory.nationalPark, ReserveCategory.natureReserve, ReserveCategory.naturePark]⟩

@[legal_model] def categoriesMap : LegalModel.EnumerationMapping categories where
  entries := [("国家公园", [.nationalPark]), ("自然保护区", [.natureReserve]),
    ("自然公园", [.naturePark])]

/-- 成立表示两个自然保护地范围交叉重叠，触发第 859 条第 3 款禁令。 -/
@[legal_model] def overlapBan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 859, "3"⟩,
        "各类自然保护地范围不得交叉重叠。"⟩
     methods := [.literal]
     conclusion := "两个自然保护地均存在且范围交叉重叠时，本款禁止条件成立；对类别不作例外。"
     scopeNote := "只判断范围交叉重叠禁令是否触发，不判断重叠成因、面积比例或整改方式。"
     externalFacts := ["两个范围是否分别属于自然保护地、范围是否交叉重叠。"] },
   fun left right overlaps => (left.and right).and overlaps⟩

/-- 三类分类顺序及类别完备性。 -/
theorem classification_order :
    categories.expected = [ReserveCategory.nationalPark,
      ReserveCategory.natureReserve, ReserveCategory.naturePark] ∧
    (∀ c : ReserveCategory, c ∈ categories.expected) := by
  constructor
  · rfl
  · intro c
    cases c <;> simp [categories]

/-- 范围重叠禁令的成立条件；任一保护地不存在或未重叠即不触发。 -/
theorem overlap_prohibition_iff (left right overlap : FactStatus) :
    overlapBan.expected left right overlap = .established ↔
      left = .established ∧ right = .established ∧ overlap = .established := by
  simp [overlapBan, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第 861 条：分区管控与自然公园但书 -/

/-- 国家公园核心保护区条件：保存完整、代表性强且核心资源集中分布，
或者生态脆弱需要休养生息。结果成立表示划为核心保护区的条件成立。 -/
@[legal_model] def nationalParkCore :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 861, "2"⟩,
        "国家公园区域内生态系统保存完整、代表性强，核心资源集中分布，或者生态脆弱需要休养生息的区域划为核心保护区，核心保护区以外的区域划为一般控制区。"⟩
     methods := [.literal]
     conclusion := "两类条件择一成立即符合划分核心保护区的条件；成立与否否定时，核心保护区以外区域划为一般控制区。"
     scopeNote := "只判断核心保护区条件；条件被否定时按本款落入一般控制区，未核定时两区均不推定。"
     externalFacts := ["生态系统保存完整、代表性强且核心资源集中分布的事实，以及生态脆弱需要休养生息的事实。"] },
   fun intactRepresentative fragileNeedsRest => intactRepresentative.or fragileNeedsRest⟩

/-- 自然保护区核心保护区条件：自然生态系统完整或脆弱需休养、珍稀濒危野生动植物
关键分布区、生态廊道重要节点、重要自然遗迹集中分布区，或者其他需要重点保护区域，
择一成立即可。 -/
@[legal_model] def natureReserveCore :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 861, "3"⟩,
        "自然保护区区域内自然生态系统保存完整或者生态脆弱需要休养生息的区域、珍稀濒危野生动植物物种的关键分布区域以及生态廊道重要节点、重要自然遗迹的集中分布区域，以及其他需要重点保护的区域划为核心保护区，核心保护区以外的区域划为一般控制区。"⟩
     methods := [.literal]
     conclusion := "六类情形任一成立即符合自然保护区划为核心保护区的条件；均被否定时其余区域划为一般控制区。"
     scopeNote := "‘其他需要重点保护的区域’留作外部认定；不将自然公园套入本款六类核心区条件。"
     externalFacts := ["自然生态系统保存完整、生态脆弱需休养生息、珍稀濒危物种关键分布、生态廊道重要节点、重要自然遗迹集中分布以及经认定的其他重点保护区域。"] },
   fun intact fragile rareKey corridorNode heritageCluster otherKey =>
     intact.or (fragile.or (rareKey.or (corridorNode.or (heritageCluster.or otherKey))))⟩

/-- 自然公园管理规则；第一分量表示默认按一般控制区管理，第二分量表示
法律法规另有规定时转由该规定管理。两者互补而非同时成立，未知时均未定。 -/
@[legal_model] def natureParkManagement :
    LegalModel (FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 861, "4"⟩,
        "自然公园按一般控制区管理，法律法规另有规定的，依照其规定管理。"⟩
     methods := [.literal, .systematic]
     conclusion := "无另有规定时自然公园按一般控制区管理；法律法规另有规定时适用该规定，本款不判断其具体内容。"
     scopeNote := "只输出默认规则与但书规则的适用状态，不判断其他法律法规是否存在、有效或要求何种分区。"
     externalFacts := ["是否存在适用于该自然公园并另有规定的法律法规及其具体内容。"] },
   fun otherProvision => (otherProvision.not, otherProvision)⟩

/-- 国家公园与自然保护区核心保护区条件的精确析取关系。 -/
theorem core_area_conditions (parkIntact parkFragile : FactStatus)
    (reserveIntact reserveFragile rareKey corridorNode heritageCluster otherKey : FactStatus) :
    (nationalParkCore.expected parkIntact parkFragile = .established ↔
      parkIntact = .established ∨ parkFragile = .established) ∧
    (natureReserveCore.expected reserveIntact reserveFragile rareKey corridorNode
        heritageCluster otherKey = .established ↔
      reserveIntact = .established ∨ reserveFragile = .established ∨
        rareKey = .established ∨ corridorNode = .established ∨
        heritageCluster = .established ∨ otherKey = .established) := by
  have disj (x y : FactStatus) :
      x.or y = .established ↔ x = .established ∨ y = .established := by
    cases x <;> cases y <;> decide
  constructor
  · simp [nationalParkCore, disj]
  · simp [natureReserveCore, disj]

/-- 自然公园默认规则与但书的适用边界。 -/
theorem nature_park_management (otherProvision : FactStatus) :
    ((natureParkManagement.expected otherProvision).1 = .established ↔
        otherProvision = .negated) ∧
    ((natureParkManagement.expected otherProvision).2 = .established ↔
        otherProvision = .established) ∧
    ((natureParkManagement.expected otherProvision).1 = .undetermined ↔
        otherProvision = .undetermined) ∧
    ((natureParkManagement.expected otherProvision).2 = .negated ↔
        otherProvision = .negated) := by
  cases otherProvision <;> decide

/-! ## 第 864 条：一般控制区辅助设施授权与不一致项目禁令 -/

/-- 第 2 款授权条件：一般控制区、按照规定、划定适当区域、设置必要辅助设施设备
并用于所列公共服务活动。成立仅表示授权前提具备；不表示应当设置。 -/
@[legal_model] def facilityPermission :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 864, "2"⟩,
        "自然保护地一般控制区可以按照规定划定适当区域，设置必要的辅助设施设备，为开展相关科学研究、科普宣传、生态旅游、教育文化体育等公共服务活动提供支持。"⟩
     methods := [.literal]
     conclusion := "一般控制区依法定条件和用途可设置必要辅助设施设备，属授权性裁量而非设置义务。"
     scopeNote := "未列目的、未按规定或非必要设施不满足本款授权条件；不因此直接推出禁止，‘等’字所及公共服务由有权认定补充。"
     assumptions := ["‘可以’按授权性裁量处理，不模型化为义务。"]
     externalFacts := ["是否位于一般控制区、是否符合规定、是否划定适当区域并设置必要设施、用途是否属所列公共服务活动范围。"] },
   fun generalControl according designated necessary publicService =>
     ((((generalControl.and according).and designated).and necessary).and publicService)⟩

/-- 第 3 款禁令：自然保护地区域内开设与保护目标不一致的参观、旅游等项目时，
禁止条件成立。 -/
@[legal_model] def projectBan : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 864, "3"⟩,
        "自然保护地区域内不得开设与保护目标不一致的参观、旅游等项目。"⟩
     methods := [.literal]
     conclusion := "位于自然保护地区域内、属于参观旅游等项目且与保护目标不一致时，禁止条件成立。"
     scopeNote := "‘与保护目标不一致’为开放评价概念，‘等’所指项目范围亦须核定；未核定保持未定，不将未获第 2 款授权直接等同于本款禁止。"
     externalFacts := ["项目是否位于自然保护地区域内、是否属参观旅游等项目、是否与保护目标不一致。"] },
   fun inProtectedArea coveredProject inconsistent =>
     (inProtectedArea.and coveredProject).and inconsistent⟩

/-- 辅助设施授权条件的精确合取式。 -/
theorem facility_authorization_iff (generalControl according designated necessary
    publicService : FactStatus) :
    facilityPermission.expected generalControl according designated necessary publicService =
        .established ↔
      generalControl = .established ∧ according = .established ∧
        designated = .established ∧ necessary = .established ∧
        publicService = .established := by
  simp [facilityPermission, FactStatus.and_eq_established_iff, and_assoc]

/-- 不一致参观、旅游等项目禁令的成立条件。 -/
theorem inconsistent_project_prohibition (inProtectedArea coveredProject
    inconsistent : FactStatus) :
    projectBan.expected inProtectedArea coveredProject inconsistent = .established ↔
      inProtectedArea = .established ∧ coveredProject = .established ∧
        inconsistent = .established := by
  simp [projectBan, FactStatus.and_eq_established_iff, and_assoc]

/-! ## 第 867 条第 2 款：国家公园界线标志禁令 -/

/-- 第 867 条第 2 款所列五项行为：损毁、涂改、遮挡、拆除、移动。 -/
@[legal_model, legal_action] inductive MarkerAct where
  | damage | alter | cover | remove | move
  deriving DecidableEq

@[legal_model] def markerActs : LegalModel (List MarkerAct) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 867, "2"⟩,
        "禁止损毁、涂改、遮挡或者擅自拆除、移动国家公园界线标志。"⟩
     methods := [.literal]
     conclusion := "五项行为分别列出，损毁、涂改、遮挡与拆除、移动以‘或者’并列；‘擅自’位于拆除、移动之前。"
     scopeNote := "仅列本款五项行为；不决定行为后果或行政责任。按文义将‘擅自’限于拆除、移动，待法学复核。"
     assumptions := ["按文义读法，‘擅自’限定拆除、移动，不及于前三项。"] },
   [.damage, .alter, .cover, .remove, .move]⟩

@[legal_model] def markerActsMap : LegalModel.EnumerationMapping markerActs where
  entries := [("损毁", [.damage]), ("涂改", [.alter]), ("遮挡", [.cover]),
    ("拆除", [.remove]), ("移动", [.move])]

@[legal_model] def markerActConcepts :
    LegalModel (MarkerAct → List Shared.ActionVocabulary.Action) :=
  ⟨{ source := markerActs.reading.source
     methods := [.literal]
     conclusion := "五项均为针对界线标志实施的作为，共享词汇只记录实施行为这一上位概念。"
     scopeNote := "不表示授权、不区分行为轻重，具体行为由 MarkerAct 保留。" },
   fun _ => [Shared.ActionVocabulary.Action.conduct]⟩

/-- 第 867 条第 2 款禁止条件。前三项不要求未经授权；拆除、移动以未经授权
（擅自）为条件。成立表示禁令被触发。 -/
@[legal_model] def boundaryBan :
    LegalModel (MarkerAct → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 867, "2"⟩,
        "禁止损毁、涂改、遮挡或者擅自拆除、移动国家公园界线标志。"⟩
     methods := [.literal, .systematic]
     conclusion := "国家公园界线标志存在且行为发生时，损毁、涂改、遮挡即触发禁止；拆除、移动还须未经授权。"
     scopeNote := "不将‘擅自’扩张至损毁、涂改、遮挡；授权状态仅对拆除、移动计算。未核定保持未定，不推定已授权或未授权。"
     assumptions := ["‘擅自’限于拆除、移动，按未经授权理解。"]
     externalFacts := ["行为是否实施、对象是否为国家公园界线标志、拆除或移动是否获得授权。"] },
   fun act marker occurred authorized =>
     match act with
     | .damage | .alter | .cover => marker.and occurred
     | .remove | .move => (marker.and occurred).and authorized.not⟩

/-- 界线标志禁令的成立条件；授权仅对拆除、移动起作用。 -/
theorem boundary_marker_prohibition (act : MarkerAct) (marker occurred authorized : FactStatus) :
    boundaryBan.expected act marker occurred authorized = .established ↔
      marker = .established ∧ occurred = .established ∧
        (match act with
         | .damage | .alter | .cover => True
         | .remove | .move => authorized = .negated) := by
  cases act <;> cases marker <;> cases occurred <;> cases authorized <;>
    simp [boundaryBan, FactStatus.and_eq_established_iff, FactStatus.not]

/-! ## 第 868 条：季节性差别管控授权 -/

/-- 第 868 条授权条件：国家公园或自然保护区范围内具有明显季节性变化规律，
经科学论证且不损害生态功能。成立表示授权前提具备，不表示必须实行；自然公园
不属本款授权范围。 -/
@[legal_model] def seasonalControl :
    LegalModel (ReserveCategory → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", 868, "1"⟩,
        "对国家公园、自然保护区内自然生态过程、保护对象生息繁衍具有明显季节性变化规律的区域，经科学论证，在不损害生态功能的前提下，可以实行季节性差别管控措施。"⟩
     methods := [.literal]
     conclusion := "国家公园、自然保护区同时满足季节性规律、科学论证和不损害生态功能时，本条授权可实行季节性差别管控；‘可以’不构成应当实行。"
     scopeNote := "自然公园不在本款列举范围，仅表示本条不授权，不表示禁止其他依法管控；‘明显季节性变化规律’等开放概念留作外部认定。"
     assumptions := ["‘可以’按授权性裁量处理，不模型化为义务。"]
     externalFacts := ["保护地类别、区域是否具有明显季节性变化规律、是否经科学论证、是否不损害生态功能。"] },
   fun kind seasonal demonstrated noHarm =>
     match kind with
     | .nationalPark | .natureReserve =>
        seasonal.and (demonstrated.and noHarm)
     | .naturePark => .negated⟩

/-- 季节性差别管控授权条件的成立边界；自然公园被排除于本条授权。 -/
theorem seasonal_control_permission (kind : ReserveCategory)
    (seasonal demonstrated noHarm : FactStatus) :
    seasonalControl.expected kind seasonal demonstrated noHarm = .established ↔
      (kind = .nationalPark ∨ kind = .natureReserve) ∧
        seasonal = .established ∧ demonstrated = .established ∧ noHarm = .established := by
  cases kind <;> cases seasonal <;> cases demonstrated <;> cases noHarm <;>
    simp [seasonalControl, FactStatus.and_eq_established_iff]

/-! ## 边界算例（非公开定理，供复核与回归） -/

example :
    overlapBan.expected .established .undetermined .established = .undetermined ∧
    overlapBan.expected .established .negated .established = .negated := by
  decide

example :
    natureParkManagement.expected .undetermined = (.undetermined, .undetermined) ∧
    natureParkManagement.expected .established = (.negated, .established) := by
  decide

example :
    facilityPermission.expected .established .established .established .established
        .established = .established ∧
    facilityPermission.expected .negated .established .established .established
        .established = .negated := by
  decide

example :
    boundaryBan.expected .damage .established .established .established = .established ∧
    boundaryBan.expected .remove .established .established .established = .negated ∧
    boundaryBan.expected .remove .established .established .undetermined = .undetermined ∧
    boundaryBan.expected .move .established .established .negated = .established := by
  decide

example :
    seasonalControl.expected .naturePark .established .established .established = .negated ∧
    seasonalControl.expected .nationalPark .established .established .undetermined =
      .undetermined ∧
    seasonalControl.expected .natureReserve .negated .undetermined .undetermined =
      .negated := by
  decide

end CnLaw.Semantics.Ecology.EcologicalCode.NatureReserves
