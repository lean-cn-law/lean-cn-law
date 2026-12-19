import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》防沙治沙核心规则

《中华人民共和国生态环境法典》（全国目录 `cn_07_001`，2026-08-15 施行）第906、911—914、
917、918条。逐条引文取自仓库锚点 `lexifina/china-law@8cfb75cfc5f3fb8a27e225d57c8d5203f5c9c90f`
的 `法律/生态环境法典/第0XXX条.md`；各项事实与开放概念由外部核定，不推定成立或违法。

本批按可判定规则组织：
- 第906条第2款：沙化土地包括已经沙化的土地和具有明显沙化趋势的土地，作为第912、918条范围基础；
- 第911条第2款：防风固沙林网、林带采伐批准限制与抚育更新采伐前预先形成接替林网林带的义务；
- 第912条第1款：禁止在沙化土地上砍挖固沙植物及法律、行政法规另有规定的但书；
- 第913条第2款：对批准开垦耕地的公权力限制与已开垦不良影响土地的有计划退耕还林还草义务；
- 第914条第2款：封禁保护区内的三项禁止，批准仅作用于建设活动一项；
- 第917条第1款：使用权人与承包经营权人的治理义务，以读法A（“已经沙化的”同时限定两类土地）与
  读法B（仅限定国有土地）两项未核验候选解释并列建模，并按共同结果或冲突未定给出共识；
- 第918条：沙化土地范围内生产经营活动防止土地沙化义务。

`FactStatus` 沿用三值强 Kleene 运算：已否定的条件不因其他不明事实转为成立；
证据不足保持未定；否定结论只排除所问法定条件，不推出许可。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.DesertificationControl

open CnLaw CnLaw.LawSource CnLaw.Organization

@[legal_auxiliary "三值析取为真的真值表，供多条边界证明复用"]
private theorem or_eq_established_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值强 Kleene 否定为真的真值表，供但书与未经批准条件复用"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "强 Kleene 合取右侧已否定即整体否定，供已履行义务的边界证明复用"]
private theorem and_right_negated (a : FactStatus) : a.and .negated = .negated := by
  cases a <;> rfl

@[legal_auxiliary "强 Kleene 合取左侧已否定即整体否定，供区外行为边界证明复用"]
private theorem and_left_negated (a : FactStatus) : FactStatus.negated.and a = .negated := by
  cases a <;> rfl

@[legal_auxiliary "列表析取为真当且仅当存在成立元素，供地点和活动范围证明复用"]
private theorem fold_or_established_iff {α : Type} (f : α → FactStatus)
    (xs : List α) :
    (xs.map f).foldr FactStatus.or .negated = .established ↔
      ∃ x ∈ xs, f x = .established := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.map_cons, List.foldr_cons, or_eq_established_iff, List.mem_cons,
        exists_eq_or_imp, ih]

/-! ## 第906条第2款：沙化土地范围 -/

@[legal_model] def sandifiedLand : LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 906 "2"
       "本法所称沙化土地，包括已经沙化的土地和具有明显沙化趋势的土地。"
     methods := [.literal]
     conclusion := "沙化土地包括已经沙化的土地和具有明显沙化趋势的土地；两者有一成立即属于沙化土地。"
     scopeNote := "仅界定第906条第2款的沙化土地范围，不判断具体地块是否已经沙化或具有明显沙化趋势；“明显沙化趋势”由外部核定。"
     externalFacts := ["具体地块是否已经沙化、是否具有明显沙化趋势。"] },
   fun already tendency => already.or tendency⟩

/-- 任一法定类型成立即为沙化土地。 -/
theorem sandified_iff (already tendency : FactStatus) :
    sandifiedLand.expected already tendency = .established ↔
      already = .established ∨ tendency = .established := by
  simp [sandifiedLand, or_eq_established_iff]

/-- 尚未实际沙化但具有明显沙化趋势的土地仍属于沙化土地。 -/
theorem tendency_alone_is_sandified :
    sandifiedLand.expected .negated .established = .established := rfl

/-- 两类均不成立才排除沙化土地。 -/
theorem neither_sandified_nor_tendency (already tendency : FactStatus)
    (ha : already = .negated) (ht : tendency = .negated) :
    sandifiedLand.expected already tendency = .negated := by
  simp [sandifiedLand, ha, ht, FactStatus.or]

/-- 趋势认定未定时，不得仅凭未实际沙化确认或排除沙化土地。 -/
theorem tendency_unknown_stays_undetermined :
    sandifiedLand.expected .negated .undetermined = .undetermined := rfl

/-! ## 第911条第2款：防风固沙林网、林带采伐批准与预先接替义务 -/

@[legal_model] def fellingApproval :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 911 "2"
       "除了抚育更新性质的采伐外，不得批准对防风固沙林网、林带进行采伐。在对防风固沙林网、林带进行抚育更新性质的采伐之前，应当在其附近预先形成接替林网和林带。对林木更新困难地区已有的防风固沙林网、林带，不得批准采伐。"
     methods := [.literal]
     conclusion := "非抚育更新性质的采伐一律不得批准；即便属于抚育更新性质，林木更新困难地区已有的防风固沙林网、林带也不得批准采伐。"
     scopeNote := "仅核第911条第2款对采伐批准的限制；不判断采伐是否已获批准、批准程序是否合法，也不将预先形成接替林网林带作为本批准限制的条件。"
     externalFacts := ["本次采伐是否属于抚育更新性质、是否位于林木更新困难地区、是否为已有的防风固沙林网或林带。"] },
   fun tending difficult existing =>
     (tending.not).or (difficult.and existing)⟩

/-- 批准受禁当且仅当非抚育更新采伐，或对象为林木更新困难地区已有的林网林带。 -/
theorem felling_approval_prohibited_iff (tending difficult existing : FactStatus) :
    fellingApproval.expected tending difficult existing = .established ↔
      tending = .negated ∨ (difficult = .established ∧ existing = .established) := by
  simp [fellingApproval, or_eq_established_iff, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 非抚育更新性质的采伐，不论是否位于更新困难地区，均不得批准。 -/
theorem non_tending_felling_never_approved (difficult existing : FactStatus) :
    fellingApproval.expected .negated difficult existing = .established :=
  (felling_approval_prohibited_iff .negated difficult existing).2 (Or.inl rfl)

/-- 林木更新困难地区已有的林网林带，不论采伐是否抚育更新性质，均不得批准。 -/
theorem difficult_existing_belt_never_approved (tending : FactStatus) :
    fellingApproval.expected tending .established .established = .established :=
  (felling_approval_prohibited_iff tending .established .established).2
    (Or.inr ⟨rfl, rfl⟩)

/-- 性质不明且无更新困难地区已有林网林带障碍时，批准限制保持未定。 -/
theorem unknown_felling_kind_pending :
    fellingApproval.expected .undetermined .negated .negated = .undetermined := rfl

/-- 抚育更新采伐前应在附近预先形成接替林网和林带；以形成和采伐在同一事件序列中的先后判断。 -/
@[legal_model] def replacementRequirement :
    LegalModel (FactStatus → Option Nat → Option Nat → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 911 "2"
       "除了抚育更新性质的采伐外，不得批准对防风固沙林网、林带进行采伐。在对防风固沙林网、林带进行抚育更新性质的采伐之前，应当在其附近预先形成接替林网和林带。对林木更新困难地区已有的防风固沙林网、林带，不得批准采伐。"
     methods := [.literal]
     conclusion := "抚育更新性质的采伐，须在采伐之前于其附近形成接替林网和林带；同一事件序列中形成序位必须严格早于采伐序位。"
     scopeNote := "仅核采伐前预先形成的义务，不判断采伐批准限制或批准效力；接替林网林带是否位于附近、面积质量是否相当由外部核定。"
     assumptions := ["形成与采伐的序位取自同一事件序列，相同序位表示确证同时；缺少序位时保持未定。"]
     externalFacts := ["采伐是否属于抚育更新性质，接替林网和林带实际形成的序位、采伐的序位，以及是否位于附近。"] },
   fun tending formed felling =>
     let before : FactStatus := match formed, felling with
       | some f, some d => .ofBool (decide (f < d))
       | _, _ => .undetermined
     tending.and before.not⟩

/-- 未预先形成接替林网林带的违反成立，当且仅当采伐属抚育更新性质且形成不早于采伐。 -/
theorem replacement_breach_iff (tending : FactStatus) (formed felling : Option Nat) :
    replacementRequirement.expected tending formed felling = .established ↔
      tending = .established ∧
        ∃ f d, formed = some f ∧ felling = some d ∧ d ≤ f := by
  cases tending <;> cases formed with
  | none => cases felling <;> simp [replacementRequirement, FactStatus.and, FactStatus.not]
  | some f => cases felling with
    | none => simp [replacementRequirement, FactStatus.and, FactStatus.not]
    | some d =>
        by_cases h : f < d
        · simp [replacementRequirement, FactStatus.and, FactStatus.not,
            FactStatus.ofBool, h]
        · have hle : d ≤ f := Nat.le_of_not_lt h
          simp [replacementRequirement, FactStatus.and, FactStatus.not,
            FactStatus.ofBool, h, hle]

/-- 紧前一日形成满足预先形成要求。 -/
theorem immediate_prior_formation_satisfies :
    replacementRequirement.expected .established (some 3) (some 4) = .negated := by
  simp [replacementRequirement, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 与采伐同时形成不满足“之前”的预先要求。 -/
theorem simultaneous_formation_breaches :
    replacementRequirement.expected .established (some 4) (some 4) = .established := by
  simp [replacementRequirement, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 采伐后才形成接替林网林带的，违反预先形成义务。 -/
theorem later_formation_breaches :
    replacementRequirement.expected .established (some 5) (some 4) = .established := by
  simp [replacementRequirement, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-- 先后序位无法查明时，不推定为已预先形成，也不推定为违反。 -/
theorem unknown_formation_order_pending :
    replacementRequirement.expected .established none (some 4) = .undetermined ∧
    replacementRequirement.expected .established (some 4) none = .undetermined := by
  exact ⟨rfl, rfl⟩

/-- 非抚育更新性质的采伐不适用预先形成接替林网林带义务（但批准已被第911条第2款禁止）。 -/
theorem non_tending_no_replacement_breach (formed felling : Option Nat) :
    replacementRequirement.expected .negated formed felling = .negated := by
  cases formed <;> cases felling <;> rfl

/-- 已预先形成接替林网林带不能解除更新困难地区已有林网林带的绝对采伐批准禁止。 -/
theorem preformation_does_not_cure_difficult_area_ban :
    fellingApproval.expected .established .established .established = .established ∧
    replacementRequirement.expected .established (some 0) (some 1) = .negated := by
  refine ⟨(felling_approval_prohibited_iff .established .established .established).2
    (Or.inr ⟨rfl, rfl⟩), ?_⟩
  simp [replacementRequirement, FactStatus.and, FactStatus.not, FactStatus.ofBool]

/-! ## 第912条第1款：禁止砍挖固沙植物与法律、行政法规但书 -/

@[legal_model, legal_non_action] inductive SandPlant where
  | shrub | medicinal | otherSandFixing
  deriving DecidableEq, Repr

@[legal_model] def sandPlants : LegalModel (List SandPlant) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 912 "1"
       "禁止在沙化土地上砍挖灌木、药材及其他固沙植物，法律、行政法规另有规定的除外。"
     methods := [.literal]
     conclusion := "第912条第1款明列灌木、药材及其他固沙植物三类；第三类为开放的其余固沙植物。"
     scopeNote := "仅列本条禁止砍挖的植物类别；具体植物是否属于其他固沙植物由外部核定。"
     externalFacts := ["个案植物是否属于灌木、药材或其他固沙植物。"] },
   [.shrub, .medicinal, .otherSandFixing]⟩

@[legal_model] def sandPlantTerms : LegalModel.EnumerationMapping sandPlants where
  entries := [("灌木", [.shrub]), ("药材", [.medicinal]), ("其他固沙植物", [.otherSandFixing])]

@[legal_model, legal_non_action] inductive NormTier where
  | law | administrativeRegulation
  deriving DecidableEq, Repr

@[legal_model] def normTiers : LegalModel (List NormTier) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 912 "1"
       "禁止在沙化土地上砍挖灌木、药材及其他固沙植物，法律、行政法规另有规定的除外。"
     methods := [.literal]
     conclusion := "但书限于法律和行政法规两类规范；地方性法规、规章等不在本款明列范围。"
     scopeNote := "仅列但书两类规范层级，不核定具体规范是否另有规定或是否有效。"
     externalFacts := ["具体规定是否属于法律或行政法规，以及是否构成另有规定。"] },
   [.law, .administrativeRegulation]⟩

@[legal_model] def normTierTerms : LegalModel.EnumerationMapping normTiers where
  entries := [("法律", [.law]), ("行政法规", [.administrativeRegulation])]

/-- 第912条第1款禁止及但书：法律或行政法规另有规定成立时解除本款禁止。 -/
@[legal_model] def cutDigProhibition :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 912 "1"
       "禁止在沙化土地上砍挖灌木、药材及其他固沙植物，法律、行政法规另有规定的除外。"
     methods := [.literal, .systematic]
     conclusion := "在沙化土地上砍挖灌木、药材或其他固沙植物的，除法律、行政法规另有规定外，禁止；法律或行政法规但书任一成立即不落入本款禁止。"
     scopeNote := "仅核第912条第1款禁止及但书；不判断行为是否构成其他违法或应否处罚，也不把地方性法规、规章作为本款但书。"
     supporting := [⟨sandifiedLand.reading.source, .relatedProvision, "第906条第2款界定沙化土地包括已经沙化的土地和具有明显沙化趋势的土地。"⟩]
     externalFacts := ["地块是否已经沙化或具有明显沙化趋势、砍挖行为是否发生、是否存在法律或行政法规另有规定。"] },
   fun already tendency acted lawException regulationException =>
     let onSand := sandifiedLand.expected already tendency
     let excepted := lawException.or regulationException
     onSand.and (acted.and excepted.not)⟩

/-- 禁止成立当且仅当土地属于沙化土地、发生砍挖且法律行政法规但书不成立。 -/
theorem cut_dig_prohibited_iff (already tendency acted lawException regulationException :
    FactStatus) :
    cutDigProhibition.expected already tendency acted lawException regulationException =
        .established ↔
      (already = .established ∨ tendency = .established) ∧
        acted = .established ∧
        lawException = .negated ∧ regulationException = .negated := by
  simp only [cutDigProhibition, sandifiedLand, FactStatus.and_eq_established_iff,
    or_eq_established_iff, not_eq_established_iff, FactStatus.or_eq_negated_iff]

/-- 法律或行政法规另有规定成立的，本款禁止不成立。 -/
theorem statutory_exception_defeats_ban (already tendency acted : FactStatus) :
    cutDigProhibition.expected already tendency acted .established .negated = .negated := by
  simp [cutDigProhibition, sandifiedLand, FactStatus.or, FactStatus.not, and_right_negated]

/-- 法律另有规定已成立时，即便行政法规是否另有规定未明，但书仍成立，本款禁止不成立。 -/
theorem law_exception_defeats_ban_with_unknown_regulation
    (already tendency acted : FactStatus) :
    cutDigProhibition.expected already tendency acted .established .undetermined = .negated := by
  simp [cutDigProhibition, sandifiedLand, FactStatus.or, FactStatus.not, and_right_negated]

/-- 但书依据是否成立未定时，不得径认违反禁止。 -/
theorem unknown_exception_not_established :
    cutDigProhibition.expected .established .negated .established .undetermined .negated =
      .undetermined := by
  simp [cutDigProhibition, sandifiedLand, FactStatus.and, FactStatus.not, FactStatus.or]

/-- 具有明显沙化趋势的土地同样落入第912条第1款的沙化土地范围。 -/
theorem tendency_land_triggers_cut_dig_ban :
    cutDigProhibition.expected .negated .established .established .negated .negated =
      .established := by
  simp [cutDigProhibition, sandifiedLand, FactStatus.and, FactStatus.not, FactStatus.or]

/-! ## 第913条第2款：开垦耕地批准禁止与退耕还林还草义务 -/

@[legal_model, legal_non_action] inductive ReclamationSite where
  | desertEdge | forest | grassland
  deriving DecidableEq, Repr

@[legal_model] def reclamationSites : LegalModel (List ReclamationSite) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 913 "2"
       "沙化土地所在地区的县级以上地方人民政府，不得批准在沙漠边缘地带和林地、草原开垦耕地；已经开垦并对生态产生不良影响的，应当有计划地组织退耕还林还草。"
     methods := [.literal]
     conclusion := "沙漠边缘地带、林地、草原为并列地点，任一地点开垦耕地均属不得批准范围。"
     scopeNote := "仅列本款禁止批准开垦耕地的三类地点，不判断地块实际属性或既有开垦行为效力。"
     externalFacts := ["拟开垦耕地是否位于沙漠边缘地带、林地或草原。"] },
   [.desertEdge, .forest, .grassland]⟩

@[legal_model] def reclamationSiteTerms : LegalModel.EnumerationMapping reclamationSites where
  entries := [("沙漠边缘地带", [.desertEdge]), ("林地", [.forest]), ("草原", [.grassland])]

/-- 对公权力批准开垦耕地的限制：三类地点任一成立即不得批准。 -/
@[legal_model] def reclamationApprovalBan :
    LegalModel ((ReclamationSite → FactStatus) → FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 913 "2"
       "沙化土地所在地区的县级以上地方人民政府，不得批准在沙漠边缘地带和林地、草原开垦耕地；已经开垦并对生态产生不良影响的，应当有计划地组织退耕还林还草。"
     methods := [.literal]
     conclusion := "在沙漠边缘地带、林地或草原任一地点批准开垦耕地的，均落入本款禁止；三地点分别核定，不因仅见其一即排除其余。"
     scopeNote := "仅核本款对批准行为的禁止，按法无授权不可为审查；不判断既有开垦的效力、处罚或是否另有其他法定审批依据。"
     externalFacts := ["拟开垦耕地是否分别位于沙漠边缘地带、林地或草原。"] },
   fun site => (reclamationSites.expected.map site).foldr FactStatus.or .negated⟩

/-- 批准禁止成立当且仅当三类法定地点中至少一类成立。 -/
theorem reclamation_approval_banned_iff (site : ReclamationSite → FactStatus) :
    reclamationApprovalBan.expected site = .established ↔
      site .desertEdge = .established ∨ site .forest = .established ∨
        site .grassland = .established := by
  simp [reclamationApprovalBan, reclamationSites, or_eq_established_iff]

/-- 三类地点均不成立的，不落入本款批准禁止。 -/
theorem no_listed_site_no_approval_ban :
    reclamationApprovalBan.expected (fun _ => .negated) = .negated := rfl

/-- 地点属性证据不足时，不得径认属于或不属于批准禁止范围。 -/
theorem unknown_site_pending :
    reclamationApprovalBan.expected
        (fun s => match s with
          | .desertEdge => .undetermined
          | .forest => .negated
          | .grassland => .negated) = .undetermined := by
  simp [reclamationApprovalBan, reclamationSites, FactStatus.or]

/-- 已经开垦且对生态产生不良影响的，应当有计划地组织退耕还林还草；同时输出触发义务与履行欠缺。 -/
@[legal_model] def farmlandReturnDuty :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 913 "2"
       "沙化土地所在地区的县级以上地方人民政府，不得批准在沙漠边缘地带和林地、草原开垦耕地；已经开垦并对生态产生不良影响的，应当有计划地组织退耕还林还草。"
     methods := [.literal, .systematic]
     conclusion := "退耕还林还草义务须同时具备已经开垦和对生态产生不良影响两项条件；履行须有计划地组织。"
     scopeNote := "仅核本款退耕还林还草义务的触发与履行欠缺；不把既有的未经批准开垦自动视为已产生不良影响，也不把未履行退耕等同于其他责任。"
     supporting := [⟨reclamationApprovalBan.reading.source, .relatedProvision, "同款前段限制批准在沙漠边缘地带、林地、草原开垦耕地。"⟩]
     externalFacts := ["是否已经开垦、是否对生态产生不良影响、是否已实际有计划地组织退耕还林还草。"] },
   fun reclaimed adverse returned =>
     let triggered := reclaimed.and adverse
     (triggered, triggered.and returned.not)⟩

/-- 退耕还林还草义务成立当且仅当已经开垦且产生生态不良影响。 -/
theorem return_duty_iff (reclaimed adverse returned : FactStatus) :
    (farmlandReturnDuty.expected reclaimed adverse returned).1 = .established ↔
      reclaimed = .established ∧ adverse = .established := by
  simp [farmlandReturnDuty, FactStatus.and_eq_established_iff]

/-- 退耕义务履行欠缺成立当且仅当义务触发且未履行。 -/
theorem return_breach_iff (reclaimed adverse returned : FactStatus) :
    (farmlandReturnDuty.expected reclaimed adverse returned).2 = .established ↔
      reclaimed = .established ∧ adverse = .established ∧ returned = .negated := by
  simp [farmlandReturnDuty, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_assoc]

/-- 已开垦但未产生生态不良影响的，不触发本款退耕还林还草义务。 -/
theorem reclaimed_without_adverse_impact_no_return_duty :
    (farmlandReturnDuty.expected .established .negated .negated) =
      (.negated, .negated) := by
  simp [farmlandReturnDuty, FactStatus.and, FactStatus.not]

/-- 生态不良影响未定时，退耕义务与履行欠缺均保持未定，不推定义务成立。 -/
theorem unknown_adverse_impact_pending :
    (farmlandReturnDuty.expected .established .undetermined .negated).1 = .undetermined ∧
    (farmlandReturnDuty.expected .established .undetermined .negated).2 = .undetermined := by
  simp [farmlandReturnDuty, FactStatus.and, FactStatus.not]

/-- 已实际履行退耕还林还草的，不构成本款履行欠缺。 -/
theorem performed_return_no_breach (reclaimed adverse : FactStatus) :
    (farmlandReturnDuty.expected reclaimed adverse .established).2 = .negated := by
  simp [farmlandReturnDuty, FactStatus.not, and_right_negated]

/-- 批准禁止本身不等于要求既有开垦必须退耕；缺少生态不良影响时退耕义务不成立。 -/
theorem approval_ban_does_not_by_itself_require_return :
    reclamationApprovalBan.expected
        (fun s => match s with
          | .desertEdge => .established
          | .forest => .negated
          | .grassland => .negated) = .established ∧
    (farmlandReturnDuty.expected .established .negated .negated).2 = .negated := by
  refine ⟨(reclamation_approval_banned_iff _).2 (Or.inl rfl), ?_⟩
  simp [farmlandReturnDuty, FactStatus.and, FactStatus.not]

/-! ## 第914条第2款：封禁保护区内三项禁止 -/

/-- 分别输出破坏植被禁止、安置移民禁止、未经批准建设活动禁止。 -/
@[legal_model] def closureAreaProhibitions :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus × FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 914 "2"
       "在沙化土地封禁保护区范围内，禁止破坏植被的活动。禁止在沙化土地封禁保护区范围内安置移民。未经批准，不得在沙化土地封禁保护区范围进行修建铁路、公路等建设活动。"
     methods := [.literal]
     conclusion := "封禁保护区范围内绝对禁止破坏植被和安置移民；铁路、公路等建设活动仅在未经批准时禁止。三项禁止分别判断，批准只排除建设活动的未经批准要件。"
     scopeNote := "仅核第914条第2款三项禁止，不判断封禁保护区划定程序或批准本身效力；批准不解除破坏植被与安置移民两项禁止。"
     externalFacts := ["是否位于封禁保护区范围内、活动是否破坏植被、是否安置移民、是否进行铁路公路等建设活动、建设活动是否批准。"] },
   fun inArea damages resettles construction approved =>
     let vegetation := inArea.and damages
     let resettlement := inArea.and resettles
     let building := (inArea.and construction).and approved.not
     (vegetation, resettlement, building)⟩

/-- 破坏植被禁止成立当且仅当在区内且存在破坏植被活动。 -/
theorem closure_vegetation_ban_iff (inArea damages resettles construction approved :
    FactStatus) :
    (closureAreaProhibitions.expected inArea damages resettles construction approved).1 =
        .established ↔
      inArea = .established ∧ damages = .established := by
  simp [closureAreaProhibitions, FactStatus.and_eq_established_iff]

/-- 安置移民禁止成立当且仅当在区内且实施安置移民。 -/
theorem closure_resettlement_ban_iff (inArea damages resettles construction approved :
    FactStatus) :
    (closureAreaProhibitions.expected inArea damages resettles construction approved).2.1 =
        .established ↔
      inArea = .established ∧ resettles = .established := by
  simp [closureAreaProhibitions, FactStatus.and_eq_established_iff]

/-- 未经批准建设活动禁止成立当且仅当在区内、实施建设活动且未获批准。 -/
theorem closure_unapproved_construction_ban_iff
    (inArea damages resettles construction approved : FactStatus) :
    (closureAreaProhibitions.expected inArea damages resettles construction approved).2.2 =
        .established ↔
      inArea = .established ∧ construction = .established ∧ approved = .negated := by
  simp [closureAreaProhibitions, FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_assoc]

/-- 区外行为不触发三项禁止。 -/
theorem outside_closure_area_no_prohibition (damages resettles construction approved :
    FactStatus) :
    let out := closureAreaProhibitions.expected .negated damages resettles construction approved
    out.1 = .negated ∧ out.2.1 = .negated ∧ out.2.2 = .negated := by
  simp [closureAreaProhibitions, FactStatus.and, FactStatus.not]

/-- 建设活动已获批准不能解除破坏植被的禁止。 -/
theorem approval_does_not_license_vegetation_damage :
    let out := closureAreaProhibitions.expected .established .established .negated .established
      .established
    out.1 = .established ∧ out.2.2 = .negated := by
  simp [closureAreaProhibitions, FactStatus.and, FactStatus.not]

/-- 批准状态未定时，该建设活动是否属于“未经批准”保持未定。 -/
theorem unknown_construction_approval_pending :
    (closureAreaProhibitions.expected .established .negated .negated .established
      .undetermined).2.2 = .undetermined := by
  simp [closureAreaProhibitions, FactStatus.and, FactStatus.not]

/-- 建设活动未获批准的，落入未经批准建设禁止。 -/
theorem unapproved_construction_in_area_prohibited :
    (closureAreaProhibitions.expected .established .negated .negated .established
      .negated).2.2 = .established := by
  simp [closureAreaProhibitions, FactStatus.and, FactStatus.not]

/-! ## 第917条第1款：使用权人与承包经营权人的治理义务 -/

@[legal_model, legal_non_action] inductive RightHolder where
  | stateOwnedUser | collectiveContractor
  deriving DecidableEq, Repr

@[legal_model] def rightHolders : LegalModel (List RightHolder) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 917 "1"
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，应当采取治理措施，改善土地质量。"
     methods := [.literal]
     conclusion := "第917条第1款列明使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人两类义务主体。"
     scopeNote := "仅列本款明示两类主体；“已经沙化的”是否同时限定农民集体所有土地由并列候选解释与共识模型处理，不单独选定。"
     externalFacts := ["主体是否属于国有土地使用权人或农民集体所有土地承包经营权人。"] },
   [.stateOwnedUser, .collectiveContractor]⟩

@[legal_model] def rightHolderTerms : LegalModel.EnumerationMapping rightHolders where
  entries := [("使用已经沙化的国有土地的使用权人", [.stateOwnedUser]),
              ("农民集体所有土地的承包经营权人", [.collectiveContractor])]

@[legal_auxiliary "并列候选读法一致时取共同三值结果，冲突或未定时保持未定"]
private def consensusStatus : FactStatus → FactStatus → FactStatus
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "第917条第1款修改范围两种读法的未核验候选解释投影"]
private def governanceCandidate (id : String)
    (reading : LegalModel (RightHolder → FactStatus → FactStatus → FactStatus × FactStatus))
    (methods : List Interpretation.Method) (scope : String) :
    Interpretation.Candidate (RightHolder × FactStatus × FactStatus) where
  id := id
  provisionId := "cn_07_001:2026-08-15:917.1"
  methods := methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第九百一十七条第一款",
             effectiveDate := some 20260815, scopeNote := scope }
  status := .unverified
  applies := fun _ => True
  holds := fun f => (reading.expected f.1 f.2.1 f.2.2).1 = .established

/-- 读法A：'已经沙化的'同时修饰国有土地与农民集体所有土地，两类主体均以土地已经沙化为义务触发条件。候选解释，未经有权解释确认。 -/
@[legal_model] def governanceReadingA :
    LegalModel (RightHolder → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 917 "1"
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，应当采取治理措施，改善土地质量。"
     methods := [.literal]
     conclusion := "读法A将“已经沙化的”理解为同时限定国有土地和农民集体所有土地；两类主体都只在土地已经沙化时承担治理义务。"
     scopeNote := "并列候选读法之一，status 为 unverified，不作现行唯一规则；治理措施标准与土地质量改善程度由外部核定。"
     supporting := [⟨sandifiedLand.reading.source, .relatedProvision, "第906条界定土地沙化；本读法将已经沙化作为两类土地共同前提。"⟩]
     externalFacts := ["国有土地或农民集体所有土地是否已经沙化、主体身份、是否采取治理措施改善土地质量。"] },
   fun _holder sandified taken =>
     let required := sandified
     (required, required.and taken.not)⟩

/-- 读法B：'已经沙化的'只直接限定国有土地，农民集体所有土地的承包经营权人依文义直接列入义务主体。候选解释，未经有权解释确认。 -/
@[legal_model] def governanceReadingB :
    LegalModel (RightHolder → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 917 "1"
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，应当采取治理措施，改善土地质量。"
     methods := [.literal, .systematic]
     conclusion := "读法B认为“已经沙化的”仅直接限定国有土地；农民集体所有土地的承包经营权人直接属于本款义务主体，不再重复该限定语。"
     scopeNote := "并列候选读法之一，status 为 unverified，不作现行唯一规则；不代表在土地未沙化时即可认定承包经营权人义务成立。"
     supporting := [⟨sandifiedLand.reading.source, .relatedProvision, "第906条界定土地沙化；本读法只将已经沙化限定于国有土地。"⟩]
     externalFacts := ["国有土地是否已经沙化、主体身份、是否采取治理措施改善土地质量。"] },
   fun holder sandified taken =>
     let required : FactStatus := match holder with
       | .stateOwnedUser => sandified
       | .collectiveContractor => .established
     (required, required.and taken.not)⟩

/-- 两种读法并列作为未核验候选解释，不选定其中任何一种为现行规则。 -/
@[legal_model] def governanceCandidates :
    LegalModel (Interpretation.Candidate (RightHolder × FactStatus × FactStatus) ×
      Interpretation.Candidate (RightHolder × FactStatus × FactStatus)) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 917 "1"
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，应当采取治理措施，改善土地质量。"
     methods := [.literal, .systematic]
     conclusion := "第917条第1款“已经沙化的”修饰范围存在两种并列候选读法；两者均未经有权解释确认，不单独选定当前规则。"
     scopeNote := "仅列读法A与读法B，二者 status 均为 unverified；两读法一致时由共识模型取共同结果，冲突或未定时保持未定，不将争点定性为立法缺陷。"
     externalFacts := ["国有土地或农民集体所有土地是否已经沙化、主体身份、是否采取治理措施改善土地质量。"] },
   (governanceCandidate "917.1.modifier-both" governanceReadingA [.literal]
      "已经沙化的同时限定国有土地与农民集体所有土地。",
    governanceCandidate "917.1.modifier-state-only" governanceReadingB [.literal, .systematic]
      "已经沙化的仅限定国有土地，承包经营权人直接列入义务主体。")⟩

/-- 共识模型：两读法一致时取共同三值结果，冲突或未定时保持未定。 -/
@[legal_model] def governanceConsensus :
    LegalModel (RightHolder → FactStatus → FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 917 "1"
       "使用已经沙化的国有土地的使用权人和农民集体所有土地的承包经营权人，应当采取治理措施，改善土地质量。"
     methods := [.literal, .systematic]
     conclusion := "读法A与读法B并列且均未核验时：只有两读法共同成立的结果才成立；土地未沙化且主体为承包经营权人时两读法冲突，义务与相应履行欠缺保持未定。"
     scopeNote := "共享结论取两候选读法的共同三值结果，不选定读法B为唯一现行规则，不将范围争点定性为立法缺陷；治理措施标准与改善程度由外部核定。"
     supporting := [⟨sandifiedLand.reading.source, .relatedProvision, "第906条界定土地沙化及沙化土地；本款以已经沙化为限定。"⟩]
     externalFacts := ["国有土地或农民集体所有土地是否已经沙化、主体身份、是否采取治理措施改善土地质量。"] },
   fun holder sandified taken =>
     let a := governanceReadingA.expected holder sandified taken
     let b := governanceReadingB.expected holder sandified taken
     (consensusStatus a.1 b.1, consensusStatus a.2 b.2)⟩

/-- 读法A下，两类主体的治理义务均以土地已经沙化为触发条件。 -/
theorem governance_readingA_duty_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceReadingA.expected holder sandified taken).1 = .established ↔
      sandified = .established := by
  cases holder <;> cases sandified <;> simp [governanceReadingA]

/-- 读法A下，治理义务履行欠缺成立当且仅当土地已经沙化且未采取治理措施。 -/
theorem governance_readingA_breach_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceReadingA.expected holder sandified taken).2 = .established ↔
      sandified = .established ∧ taken = .negated := by
  cases holder <;> cases sandified <;> cases taken <;>
    simp [governanceReadingA, FactStatus.and, FactStatus.not]

/-- 读法B下，治理义务成立当且仅当主体为承包经营权人，或为国有土地使用权人且土地已经沙化。 -/
theorem governance_readingB_duty_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceReadingB.expected holder sandified taken).1 = .established ↔
      holder = .collectiveContractor ∨ sandified = .established := by
  cases holder <;> simp [governanceReadingB]

/-- 读法B下，治理义务履行欠缺成立当且仅当义务触发且未采取治理措施。 -/
theorem governance_readingB_breach_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceReadingB.expected holder sandified taken).2 = .established ↔
      (holder = .collectiveContractor ∨ sandified = .established) ∧
        taken = .negated := by
  cases holder <;> simp [governanceReadingB, FactStatus.and_eq_established_iff,
    not_eq_established_iff]

/-- 两项候选解释 status 均为 unverified，均不属于现行可接受规则集。 -/
theorem governance_candidates_unverified :
    governanceCandidates.expected.1.status = .unverified ∧
    governanceCandidates.expected.2.status = .unverified ∧
    governanceCandidates.expected.1.isCurrent = false ∧
    governanceCandidates.expected.2.isCurrent = false := by
  simp [governanceCandidates, governanceCandidate, Interpretation.Candidate.isCurrent,
    Interpretation.CandidateStatus.inCurrentRuleSet]

/-- 土地未沙化时的承包经营权人：读法A否定义务，读法B肯定义务，两候选读法在共同事实上分歧。 -/
theorem governance_readings_disagree :
    Interpretation.DisagreeOn
      (fun f => f = (.collectiveContractor, .negated, .negated))
      governanceCandidates.expected.1.holds
      governanceCandidates.expected.2.holds := by
  refine ⟨(.collectiveContractor, .negated, .negated), rfl, Or.inr ⟨?_, ?_⟩⟩
  · simp [governanceCandidates, governanceCandidate, governanceReadingB]
  · intro h
    simp [governanceCandidates, governanceCandidate, governanceReadingA] at h

/-- 共识下治理义务成立当且仅当土地已经沙化；两读法只在土地已沙化时一致确认义务。 -/
theorem governance_consensus_duty_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceConsensus.expected holder sandified taken).1 = .established ↔
      sandified = .established := by
  cases holder <;> cases sandified <;> cases taken <;>
    simp [governanceConsensus, governanceReadingA, governanceReadingB, consensusStatus]

/-- 共识下治理义务履行欠缺成立当且仅当土地已经沙化且未采取治理措施。 -/
theorem governance_consensus_breach_iff (holder : RightHolder) (sandified taken : FactStatus) :
    (governanceConsensus.expected holder sandified taken).2 = .established ↔
      sandified = .established ∧ taken = .negated := by
  cases holder <;> cases sandified <;> cases taken <;>
    simp [governanceConsensus, governanceReadingA, governanceReadingB, consensusStatus,
      FactStatus.and, FactStatus.not]

/-- 共识下仅在国有土地使用权人且土地未沙化时一致否定治理义务。 -/
theorem governance_consensus_duty_negated_iff (holder : RightHolder)
    (sandified taken : FactStatus) :
    (governanceConsensus.expected holder sandified taken).1 = .negated ↔
      holder = .stateOwnedUser ∧ sandified = .negated := by
  cases holder <;> cases sandified <;> cases taken <;>
    simp [governanceConsensus, governanceReadingA, governanceReadingB, consensusStatus,
      FactStatus.and, FactStatus.not]

/-- 国有土地使用权人在土地未沙化时不触发本款治理义务。 -/
theorem state_owned_user_without_sandification_no_duty (taken : FactStatus) :
    (governanceConsensus.expected .stateOwnedUser .negated taken) = (.negated, .negated) := by
  cases taken <;> simp [governanceConsensus, governanceReadingA, governanceReadingB,
    consensusStatus, FactStatus.and, FactStatus.not]

/-- 国有土地沙化状态未定时，不得径认治理义务成立。 -/
theorem state_owned_user_unknown_sandification_pending (taken : FactStatus) :
    (governanceConsensus.expected .stateOwnedUser .undetermined taken).1 = .undetermined := by
  cases taken <;> simp [governanceConsensus, governanceReadingA, governanceReadingB,
    consensusStatus]

/-- 承包经营权人在土地未沙化时：两读法冲突，义务与未采取措施的履行欠缺均保持未定；已采取措施时仅履行欠缺一致否定。 -/
theorem collective_unsandified_consensus_results :
    (governanceConsensus.expected .collectiveContractor .negated .negated) =
        (.undetermined, .undetermined) ∧
    (governanceConsensus.expected .collectiveContractor .negated .established) =
        (.undetermined, .negated) := by
  simp [governanceConsensus, governanceReadingA, governanceReadingB, consensusStatus,
    FactStatus.and, FactStatus.not]

/-- 承包经营权人在土地已经沙化时：两读法一致确认义务；未采取措施构成履行欠缺，已采取措施则不构成。 -/
theorem collective_contractor_sandified_consensus :
    (governanceConsensus.expected .collectiveContractor .established .negated) =
        (.established, .established) ∧
    (governanceConsensus.expected .collectiveContractor .established .established) =
        (.established, .negated) := by
  simp [governanceConsensus, governanceReadingA, governanceReadingB, consensusStatus,
    FactStatus.and, FactStatus.not]

/-! ## 第918条：沙化土地范围内生产经营活动防止土地沙化义务 -/

@[legal_model, legal_action] inductive ProductionActivity where
  | planting | breeding | tourism | wind | solar | other
  deriving DecidableEq, Repr

@[legal_model] def productionActivities : LegalModel (List ProductionActivity) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 918 "1"
       "在沙化土地范围内从事种植、养殖、旅游、风电、光伏发电等生产经营活动，应当采取措施防止土地沙化。"
     methods := [.literal]
     conclusion := "明列种植、养殖、旅游、风电、光伏发电五类，并以“等生产经营活动”兜住其余生产经营活动。"
     scopeNote := "仅列第918条生产经营活动范围；第六项代表开放尾部，具体活动是否属于其他生产经营活动由外部核定。"
     externalFacts := ["个案活动是否属于明列活动或等字所兜住的其他生产经营活动。"] },
   [.planting, .breeding, .tourism, .wind, .solar, .other]⟩

@[legal_model] def productionActivityTerms : LegalModel.EnumerationMapping productionActivities where
  entries := [("种植", [.planting]), ("养殖", [.breeding]), ("旅游", [.tourism]),
              ("风电", [.wind]), ("光伏发电", [.solar]),
              ("等生产经营活动", [.other])]

@[legal_model] def productionActivityActions :
    LegalModel (ProductionActivity → List CnLaw.Semantics.Shared.ActionVocabulary.Action) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 918 "1"
       "在沙化土地范围内从事种植、养殖、旅游、风电、光伏发电等生产经营活动，应当采取措施防止土地沙化。"
     methods := [.literal]
     conclusion := "六类均为从事生产经营活动，统一归入共享的 conduct 行为概念。"
     scopeNote := "仅作跨专题动作概念归类，不表示许可、授权或处罚。" },
   fun _ => [CnLaw.Semantics.Shared.ActionVocabulary.Action.conduct]⟩

/-- 分别输出防止土地沙化义务是否触发与未采取措施的履行欠缺。 -/
@[legal_model] def sandPreventionDuty :
    LegalModel (FactStatus → FactStatus → (ProductionActivity → FactStatus) →
      FactStatus → FactStatus × FactStatus) :=
  ⟨{ source := .inEdition ⟨"cn_07_001", "2026-08-15"⟩ 918 "1"
       "在沙化土地范围内从事种植、养殖、旅游、风电、光伏发电等生产经营活动，应当采取措施防止土地沙化。"
     methods := [.literal, .systematic]
     conclusion := "在沙化土地范围内从事任一明列或其他生产经营活动的，应当采取措施防止土地沙化；义务内容为采取措施，不以实际发生土地沙化为成立要件。"
     scopeNote := "仅核第918条防止土地沙化义务；沙化土地范围依第906条第2款包括已经沙化的土地和具有明显沙化趋势的土地。是否属于沙化土地范围及措施是否充分由外部核定。"
     supporting := [⟨sandifiedLand.reading.source, .relatedProvision, "第906条第2款界定沙化土地包括已经沙化的土地和具有明显沙化趋势的土地。"⟩]
     externalFacts := ["地块是否已经沙化或具有明显沙化趋势、各类生产经营活动是否实际从事、是否采取措施防止土地沙化。"] },
   fun already tendency active measures =>
     let onSand := sandifiedLand.expected already tendency
     let operating := (productionActivities.expected.map active).foldr FactStatus.or .negated
     let duty := onSand.and operating
     (duty, duty.and measures.not)⟩

/-- 第918条明列活动与开放尾部覆盖生产经营活动全部构造子，供范围证明复用。
不标注 legal_auxiliary：定理引用已绑定的 legal_model 定义。 -/
private theorem mem_productionActivities (x : ProductionActivity) :
    x ∈ productionActivities.expected := by
  cases x <;> decide

/-- 防止土地沙化义务触发当且仅当土地属于沙化土地且从事任一明列或其他生产经营活动。 -/
theorem prevention_duty_iff (already tendency : FactStatus)
    (active : ProductionActivity → FactStatus) (measures : FactStatus) :
    (sandPreventionDuty.expected already tendency active measures).1 = .established ↔
      (already = .established ∨ tendency = .established) ∧
        ∃ a, active a = .established := by
  change (sandifiedLand.expected already tendency).and
      ((productionActivities.expected.map active).foldr FactStatus.or .negated) = .established ↔ _
  rw [FactStatus.and_eq_established_iff, fold_or_established_iff active
    productionActivities.expected, sandified_iff]
  constructor
  · rintro ⟨h1, x, _, hx⟩
    exact ⟨h1, x, hx⟩
  · rintro ⟨h1, x, hx⟩
    exact ⟨h1, x, mem_productionActivities x, hx⟩

/-- 履行欠缺成立当且仅当义务触发且未采取措施防止土地沙化。 -/
theorem prevention_breach_iff (already tendency : FactStatus)
    (active : ProductionActivity → FactStatus) (measures : FactStatus) :
    (sandPreventionDuty.expected already tendency active measures).2 = .established ↔
      (already = .established ∨ tendency = .established) ∧
        (∃ a, active a = .established) ∧ measures = .negated := by
  change ((sandifiedLand.expected already tendency).and
      ((productionActivities.expected.map active).foldr FactStatus.or .negated)).and
        measures.not = .established ↔ _
  rw [FactStatus.and_eq_established_iff, not_eq_established_iff,
    FactStatus.and_eq_established_iff, fold_or_established_iff active
      productionActivities.expected, sandified_iff]
  constructor
  · rintro ⟨⟨h1, x, _, hx⟩, h3⟩
    exact ⟨h1, ⟨x, hx⟩, h3⟩
  · rintro ⟨h1, ⟨x, hx⟩, h3⟩
    exact ⟨⟨h1, x, mem_productionActivities x, hx⟩, h3⟩

/-- 尚未实际沙化但具有明显沙化趋势的土地，从事生产经营活动同样触发防止土地沙化义务。 -/
theorem tendency_area_production_triggers_prevention :
    (sandPreventionDuty.expected .negated .established
      (fun a => match a with
        | .planting => .established
        | _ => .negated) .negated).2 = .established := by
  simp [sandPreventionDuty, sandifiedLand, productionActivities, FactStatus.and,
    FactStatus.or, FactStatus.not]

/-- 已采取措施的，不构成防止土地沙化义务的履行欠缺。 -/
theorem measures_taken_no_breach (already tendency : FactStatus)
    (active : ProductionActivity → FactStatus) :
    (sandPreventionDuty.expected already tendency active .established).2 = .negated := by
  simp [sandPreventionDuty, FactStatus.not, and_right_negated]

/-- “等生产经营活动”的开放尾部成立时，同样触发防止土地沙化义务。 -/
theorem other_production_activity_counts :
    (sandPreventionDuty.expected .established .negated
      (fun a => match a with
        | .other => .established
        | _ => .negated) .negated).2 = .established := by
  simp [sandPreventionDuty, sandifiedLand, productionActivities, FactStatus.and,
    FactStatus.or, FactStatus.not]

/-- 是否采取措施证据不足时，不径认履行欠缺。 -/
theorem unknown_prevention_measures_pending :
    (sandPreventionDuty.expected .established .negated
      (fun a => match a with
        | .tourism => .established
        | _ => .negated) .undetermined).2 = .undetermined := by
  simp [sandPreventionDuty, sandifiedLand, productionActivities, FactStatus.and,
    FactStatus.or, FactStatus.not]

/-- 不在沙化土地范围内的，不触发本款防止土地沙化义务。 -/
theorem outside_sandified_land_no_prevention_duty
    (active : ProductionActivity → FactStatus) (measures : FactStatus) :
    (sandPreventionDuty.expected .negated .negated active measures).1 = .negated := by
  simp [sandPreventionDuty, sandifiedLand, FactStatus.and, FactStatus.not, FactStatus.or]

end CnLaw.Semantics.Ecology.EcologicalCode.DesertificationControl
