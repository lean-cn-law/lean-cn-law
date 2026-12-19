import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization
import CnLaw.Semantics.Shared.ActionVocabulary

/-!
# 《中华人民共和国生态环境法典》第802–808条 · 林木、草原、野生动物和海洋资源等其他自然资源开发利用

- **正式法名**：《中华人民共和国生态环境法典》（全国目录 `cn_07_001`）
- **版本与施行日**：2026-08-15 施行，现行有效；仓库固定镜像 `lexifina/china-law@8cfb75cfc5`。
- **建模条款**：第803条（林地采伐许可、非林地更新采伐管理）、第804条第3–4款（核定载畜量上限、牧区划区轮牧）、第805条第1–2款（人工繁育野生动物的许可或备案、种源与三项记录）、第806条第1款与第4款（海洋资源开发与建设活动的保护义务、海域用途改变、海域使用权终止后拆除设施）、第807条（专属经济区和大陆架主管机关授权框架）、第808条（深海海底区域资源勘探开发的转致义务）。
- **未单独建模**：第802条为原则性国家任务条款；第804条第1–2款为鼓励、支持与规划建设条款；第806条第2款（新建、改建、扩建项目的开放保护义务）与第3款（填海、围海等用海活动严格管理与沿海地方政府职责）留待后续批次，不作为本批可判定规则；第807条第1句为管理宣示，不单独建模。
- **共用口径**：`FactStatus` 表示事实成立、否定或未核定（含证据冲突）；未核定事实不推定为违规，也不推定为合规。开放概念（合理利用、有效措施、科学合理布局、损害、可能造成、及时等）保留外部核定，不自行设阈值。转致《海域使用管理法》《野生动物保护法》《专属经济区和大陆架法》《深海海底区域资源勘探开发法》的条款只核本条适用入口与被转致法合规状态，不替被转致法律作实体判断。各项结果只判断相应条文义务或禁令，不判断行政处罚、刑事责任或程序处理。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.NaturalResourceUse

open CnLaw CnLaw.Organization
open CnLaw.LawSource (SourceText)
open CnLaw.Semantics.Shared.ActionVocabulary

/-! ### 共用三值逻辑辅助 -/

@[legal_auxiliary "三值逻辑辅助：析取成立条件"]
private theorem or_est_iff (a b : FactStatus) :
    a.or b = .established ↔ a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑辅助：有限析取的成立条件"]
private theorem or_est_iff_foldr (xs : List FactStatus) :
    xs.foldr FactStatus.or .negated = .established ↔
      ∃ x ∈ xs, x = .established := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldr_cons]
      rw [or_est_iff, ih]
      constructor
      · rintro (hx | ⟨y, hy, hye⟩)
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp [hy], hye⟩
      · rintro ⟨y, hy, hye⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inl hye
        · exact Or.inr ⟨y, hy, hye⟩

@[legal_auxiliary "三值逻辑辅助：否定成立条件"]
private theorem not_est_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值逻辑辅助：合取否定成立条件"]
private theorem and_neg_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值逻辑辅助：有限合取的否定成立条件"]
private theorem all_negated_iff (xs : List FactStatus) :
    FactStatus.all xs = .negated ↔ ∃ x ∈ xs, x = .negated := by
  induction xs with
  | nil => simp [FactStatus.all]
  | cons x xs ih =>
      simp only [FactStatus.all]
      rw [and_neg_iff, ih]
      constructor
      · rintro (hx | ⟨y, hy, hye⟩)
        · exact ⟨x, by simp, hx⟩
        · exact ⟨y, by simp [hy], hye⟩
      · rintro ⟨y, hy, hye⟩
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact Or.inl hye
        · exact Or.inr ⟨y, hy, hye⟩

@[legal_auxiliary "三值逻辑辅助：三项合取的否定成立条件"]
private theorem and3_not_est_iff (a b c : FactStatus) :
    (a.and (b.and c)).not = .established ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  cases a <;> cases b <;> cases c <;> decide

/-! ## 第803条：林木采伐许可与非林地更新采伐 -/

@[legal_source] def art803 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 803, "1"⟩
  quotation := "国家实行林木采伐许可制度。采伐林地上的林木应当依法申请采伐许可证，并按照采伐许可证的规定进行采伐。非林地上的农田防护林、防风固沙林、护路林、护岸护堤林和城镇林木等的更新采伐，由有关主管部门按照规定管理。"

@[legal_model, legal_non_action] inductive NonForestTreeKind where
  | farmlandShelter | windSand | road | embankment | urban | other
  deriving DecidableEq

@[legal_model] def nonForestTreeKinds : LegalModel (List NonForestTreeKind) :=
  ⟨{ source := art803
     methods := [.literal, .systematic]
     conclusion := "非林地更新采伐句明列农田防护林、防风固沙林、护路林、护岸护堤林、城镇林木五类，并以“等”保留同类其他林木。"
     scopeNote := "仅将本句所列非林地林木类型化，不扩张至林地上的林木；“等”所指同类林木由外部核定。"
     externalFacts := ["涉案林木是否属于非林地相应类型，以及“等”所指同类林木的认定。"] },
   [.farmlandShelter, .windSand, .road, .embankment, .urban, .other]⟩

@[legal_model] def nonForestTreeKindsMapping :
    LegalModel.EnumerationMapping nonForestTreeKinds :=
  { entries := [("农田防护林", [.farmlandShelter]),
                ("防风固沙林", [.windSand]),
                ("护路林", [.road]),
                ("护岸护堤林", [.embankment]),
                ("城镇林木", [.urban]),
                ("等", [.other])] }

/-- 林地上的林木采伐须依法申请、取得许可证并按照许可证规定采伐。 -/
@[legal_model] def forestLandLoggingBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art803
     methods := [.literal, .systematic]
     conclusion := "林地上的林木采伐以在林地、依法申请采伐许可证、取得许可证并按照许可证规定采伐为要件；任一要件确定不满足即违反本句。"
     scopeNote := "限林地上的林木采伐；非林地更新采伐另按本条第1款后段管理。许可条件、审批权限和具体罚则另核。"
     assumptions := ["将“国家实行林木采伐许可制度”与“按照采伐许可证的规定”合读为采伐须取得许可证并受其约束。"]
     externalFacts := ["采伐对象是否位于林地；是否依法提出申请；是否取得采伐许可证；采伐是否按照许可证规定进行。"] },
   fun land applied licensed accord =>
     land.and ((applied.and (licensed.and accord)).not)⟩

theorem forest_logging_breach_iff (land applied licensed accord : FactStatus) :
    forestLandLoggingBreach.expected land applied licensed accord = .established ↔
      land = .established ∧
        (applied = .negated ∨ licensed = .negated ∨ accord = .negated) := by
  have h : (applied.and (licensed.and accord)).not = .established ↔
      applied = .negated ∨ licensed = .negated ∨ accord = .negated :=
    and3_not_est_iff applied licensed accord
  simp [forestLandLoggingBreach, FactStatus.and_eq_established_iff, h]

/-- 非林地明列及同类林木更新采伐的管理范围。 -/
@[legal_model] def nonForestUpdateScope :
    LegalModel ((NonForestTreeKind → FactStatus) → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art803
     methods := [.literal, .systematic]
     conclusion := "非林地上的明列林木及同类林木的更新采伐，不适用林地采伐许可句，而由有关主管部门按照规定管理；非更新采伐及林地采伐均不在本句射程。"
     scopeNote := "只判断本句管理范围是否适用；“按照规定管理”的具体要求、是否禁止或者需要审批由外部规范核定，不将管理读作禁止或一般许可。非更新采伐未被本句禁止，其合法性保持未定。"
     externalFacts := ["是否位于非林地、是否属于更新采伐、是否属于明列五类或“等”所指同类林木。"] },
   fun kind onForestLand update =>
     if update = .negated then .negated
     else if onForestLand = .established then .negated
     else if onForestLand = .negated then
       update.and ((nonForestTreeKinds.expected.map kind).foldr FactStatus.or .negated)
     else .undetermined⟩

theorem non_forest_scope_iff (kind : NonForestTreeKind → FactStatus)
    (land update : FactStatus) :
    nonForestUpdateScope.expected kind land update = .established ↔
      update = .established ∧ land = .negated ∧
        (kind .farmlandShelter = .established ∨ kind .windSand = .established ∨
         kind .road = .established ∨ kind .embankment = .established ∨
         kind .urban = .established ∨ kind .other = .established) := by
  have hfold : (nonForestTreeKinds.expected.map kind).foldr FactStatus.or .negated = .established ↔
      ∃ k ∈ nonForestTreeKinds.expected, kind k = .established := by
    rw [or_est_iff_foldr]
    simp [List.mem_map]
  have hany : (∃ k ∈ nonForestTreeKinds.expected, kind k = .established) ↔
      kind .farmlandShelter = .established ∨ kind .windSand = .established ∨
        kind .road = .established ∨ kind .embankment = .established ∨
        kind .urban = .established ∨ kind .other = .established := by
    simp [nonForestTreeKinds]
  have hfold' : (nonForestTreeKinds.expected.map kind).foldr FactStatus.or .negated = .established ↔
      kind .farmlandShelter = .established ∨ kind .windSand = .established ∨
        kind .road = .established ∨ kind .embankment = .established ∨
        kind .urban = .established ∨ kind .other = .established :=
    hfold.trans hany
  cases update <;> cases land <;>
    simp [nonForestUpdateScope, hfold', FactStatus.and_eq_established_iff]

/-! ## 第804条第3款：核定载畜量上限与草畜平衡 -/

@[legal_model] def grasslandDutyBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → Nat → Option Nat → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 804, "3"⟩,
        "草原承包经营者应当合理利用草原，不得超过林业草原主管部门核定的载畜量，采取有效措施保持草畜平衡。"⟩
     methods := [.literal, .systematic]
     conclusion := "草原承包经营者负有三项并列义务：合理利用草原、不超过林业草原主管部门核定的载畜量、采取有效措施保持草畜平衡；任一项确定不满足即违反本款。"
     scopeNote := "仅判断第3款草原承包经营者的义务违反；合理利用、有效措施及草畜平衡属开放概念，须外部核定。核定载畜量未查明时不得推定超载或合规。不处理行政处罚、承包合同责任或其他主体义务。"
     externalFacts := ["是否草原承包经营者；是否合理利用草原；是否采取有效措施保持草畜平衡；实际载畜量与林业草原主管部门核定的载畜量。"] },
   fun contractor reasonable measures actual approved =>
     let capacityOk : FactStatus :=
       match approved with
       | none => .undetermined
       | some cap => if actual ≤ cap then .established else .negated
     contractor.and ((reasonable.and (measures.and capacityOk)).not)⟩

theorem grassland_breach_iff (contractor reasonable measures : FactStatus)
    (actual cap : Nat) :
    grasslandDutyBreach.expected contractor reasonable measures actual (some cap) = .established ↔
      contractor = .established ∧
        (reasonable = .negated ∨ measures = .negated ∨ cap < actual) := by
  by_cases h : actual ≤ cap
  · have hlt : ¬ cap < actual := by omega
    cases contractor <;> cases reasonable <;> cases measures <;>
      simp [grasslandDutyBreach, h, hlt, FactStatus.and_eq_established_iff,
        and3_not_est_iff]
  · have hgt : cap < actual := by omega
    cases contractor <;> cases reasonable <;> cases measures <;>
      simp [grasslandDutyBreach, h, hgt, FactStatus.and_eq_established_iff,
        and3_not_est_iff]

theorem grassland_capacity_boundaries (cap : Nat) :
    grasslandDutyBreach.expected .established .established .established cap (some cap) = .negated ∧
    grasslandDutyBreach.expected .established .established .established (cap + 1) (some cap) = .established ∧
    grasslandDutyBreach.expected .established .established .established cap none = .undetermined ∧
    grasslandDutyBreach.expected .established .established .negated cap (some cap) = .established := by
  have hnot : ¬ cap + 1 ≤ cap := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [grasslandDutyBreach, FactStatus.and, FactStatus.not]
  · simp [grasslandDutyBreach, hnot, FactStatus.and, FactStatus.not]
  · rfl
  · simp [grasslandDutyBreach, FactStatus.and, FactStatus.not]

/-! ## 第804条第4款：牧区划区轮牧 -/

@[legal_model] def pastoralRotationalBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 804, "4"⟩,
        "牧区的草原承包经营者应当实行划区轮牧，合理配置畜群，均衡利用草原。"⟩
     methods := [.literal]
     conclusion := "牧区的草原承包经营者应当实行划区轮牧、合理配置畜群、均衡利用草原；三项义务并存，任一确定未履行且主体范围成立即违反本款。"
     scopeNote := "以“牧区”和“草原承包经营者”双重范围为限；非牧区或者非承包经营者不适用本款。合理配置畜群、均衡利用草原为开放概念，须外部核定。"
     externalFacts := ["是否位于牧区；是否草原承包经营者；是否实行划区轮牧；是否合理配置畜群；是否均衡利用草原。"] },
   fun area contractor rotational herd balanced =>
     if area = .negated ∨ contractor = .negated then .negated
     else (area.and contractor).and ((rotational.and (herd.and balanced)).not)⟩

theorem pastoral_breach_iff (area contractor rotational herd balanced : FactStatus) :
    pastoralRotationalBreach.expected area contractor rotational herd balanced = .established ↔
      area = .established ∧ contractor = .established ∧
        (rotational = .negated ∨ herd = .negated ∨ balanced = .negated) := by
  cases area <;> cases contractor <;>
    simp [pastoralRotationalBreach, FactStatus.and_eq_established_iff, and3_not_est_iff]

theorem pastoral_subject_boundary (rotational herd balanced : FactStatus) :
    pastoralRotationalBreach.expected .negated .established rotational herd balanced = .negated ∧
    pastoralRotationalBreach.expected .established .negated rotational herd balanced = .negated := by
  constructor <;> rfl

/-! ## 第805条第1款：人工繁育野生动物的许可或备案 -/

@[legal_source] def art805p1 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 805, "1"⟩
  quotation := "人工繁育野生动物，实行分类分级管理，严格保护和科学利用野生动物资源，并依法办理许可或者备案。"

@[legal_model, legal_non_action] inductive BreedingInstrument where
  | permit | filing
  deriving DecidableEq

@[legal_model] def breedingInstruments : LegalModel (List BreedingInstrument) :=
  ⟨{ source := art805p1
     methods := [.literal, .systematic]
     conclusion := "人工繁育野生动物实行分类分级管理，须依法办理该类别对应的许可或者备案。"
     scopeNote := "仅类型化本款两种法定手续；分类分级目录、许可条件与备案程序由配套规定核定。"
     externalFacts := ["人工繁育对象的分类分级及对应手续种类。"] },
   [.permit, .filing]⟩

@[legal_model] def breedingInstrumentsMapping :
    LegalModel.EnumerationMapping breedingInstruments :=
  { entries := [("许可", [.permit]), ("备案", [.filing])] }

@[legal_model] def artificialBreedingBreach :
    LegalModel (FactStatus → Option BreedingInstrument → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art805p1
     methods := [.literal, .systematic]
     conclusion := "人工繁育野生动物实行分类分级管理，须依法办理该类别对应的许可或者备案；相应手续确定未办理即违反本款，分类未明时保持未定。"
     scopeNote := "仅判断须办理的许可或者备案是否缺失；分类分级目录、许可条件和备案程序由配套规定核定。"
     assumptions := ["结合“分类分级管理”，将“许可或者备案”读为按物种类别对应办理许可或者备案，而非任一手续可替代另一手续。"]
     externalFacts := ["是否从事人工繁育野生动物；该类别依法要求许可还是备案；相应许可或者备案是否已依法办理。"] },
   fun breeding required hasPermit hasFiling =>
     match required with
     | none => if breeding = .negated then .negated else .undetermined
     | some .permit => breeding.and hasPermit.not
     | some .filing => breeding.and hasFiling.not⟩

theorem breeding_breach_iff (breeding : FactStatus) (required : Option BreedingInstrument)
    (hasPermit hasFiling : FactStatus) :
    artificialBreedingBreach.expected breeding required hasPermit hasFiling = .established ↔
      match required with
      | none => False
      | some .permit => breeding = .established ∧ hasPermit = .negated
      | some .filing => breeding = .established ∧ hasFiling = .negated := by
  cases required with
  | none => cases breeding <;> simp [artificialBreedingBreach]
  | some instrument =>
      cases instrument <;> cases breeding <;> cases hasPermit <;> cases hasFiling <;>
        simp [artificialBreedingBreach, FactStatus.and, FactStatus.not]

theorem breeding_classification_boundaries :
    artificialBreedingBreach.expected .established none .negated .negated = .undetermined ∧
    artificialBreedingBreach.expected .established none .established .established = .undetermined ∧
    artificialBreedingBreach.expected .established (some .permit) .negated .established = .established ∧
    artificialBreedingBreach.expected .established (some .permit) .established .negated = .negated ∧
    artificialBreedingBreach.expected .established (some .filing) .negated .established = .negated := by
  decide

/-! ## 第805条第2款：种源、繁育记录与野外种源但书 -/

@[legal_source] def art805p2 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 805, "2"⟩
  quotation := "人工繁育野生动物应当使用人工繁育子代种源，建立物种系谱、繁育档案和个体数据。因物种保护目的确需采用野外种源的，应当遵守本法和《中华人民共和国野生动物保护法》有关猎捕野生动物的规定。"

@[legal_model, legal_non_action] inductive BreedingRecord where
  | pedigree | archive | individualData
  deriving DecidableEq

@[legal_model] def breedingRecords : LegalModel (List BreedingRecord) :=
  ⟨{ source := art805p2
     methods := [.literal]
     conclusion := "人工繁育野生动物应当建立物种系谱、繁育档案和个体数据三项记录。"
     scopeNote := "仅类型化本句三项法定记录；记录内容、载体和保存期限另核。" },
   [.pedigree, .archive, .individualData]⟩

@[legal_model] def breedingRecordsMapping :
    LegalModel.EnumerationMapping breedingRecords :=
  { entries := [("物种系谱", [.pedigree]),
                ("繁育档案", [.archive]),
                ("个体数据", [.individualData])] }

@[legal_model] def breedingRecordBreach :
    LegalModel (FactStatus → (BreedingRecord → FactStatus) → FactStatus) :=
  ⟨{ source := art805p2
     methods := [.literal]
     conclusion := "人工繁育野生动物应当建立物种系谱、繁育档案和个体数据；任一记录确定缺失即违反本句。"
     scopeNote := "仅判断三项法定记录是否建立；记录内容、载体和保存期限另核。"
     externalFacts := ["是否从事人工繁育野生动物；物种系谱、繁育档案和个体数据是否已建立。"] },
   fun breeding facts =>
     breeding.and ((FactStatus.all (breedingRecords.expected.map facts)).not)⟩

theorem breeding_records_iff (breeding : FactStatus) (facts : BreedingRecord → FactStatus) :
    breedingRecordBreach.expected breeding facts = .established ↔
      breeding = .established ∧
        (facts .pedigree = .negated ∨ facts .archive = .negated ∨
          facts .individualData = .negated) := by
  have hlist : FactStatus.all (breedingRecords.expected.map facts) = .negated ↔
      facts .pedigree = .negated ∨ facts .archive = .negated ∨
        facts .individualData = .negated := by
    rw [all_negated_iff]
    constructor
    · rintro ⟨x, hx, hxe⟩
      simp only [breedingRecords, List.map, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact Or.inl hxe
      · exact Or.inr (Or.inl hxe)
      · exact Or.inr (Or.inr hxe)
    · intro h
      rcases h with h | h | h
      · exact ⟨facts .pedigree, by simp [breedingRecords], h⟩
      · exact ⟨facts .archive, by simp [breedingRecords], h⟩
      · exact ⟨facts .individualData, by simp [breedingRecords], h⟩
  simp [breedingRecordBreach, FactStatus.and_eq_established_iff, not_est_iff, hlist]

/-- 种源义务与野外种源但书入口；被转致猎捕规定的实体内容不由本模型判断。 -/
@[legal_model] def wildSourceBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art805p2
     methods := [.literal, .systematic]
     conclusion := "人工繁育野生动物原则上应使用人工繁育子代种源；采用野外种源仅在因物种保护目的且确需时进入但书路径，并须遵守本法和《野生动物保护法》有关猎捕野生动物的规定。未采用野外种源时应核查是否使用人工繁育子代种源。"
     scopeNote := "只判断第2款种源义务及但书入口；“因物种保护目的”“确需”及被转致的猎捕规定由外部核定，本模型不判断《野生动物保护法》的具体猎捕许可条件。"
     externalFacts := ["是否人工繁育野生动物；是否采用野外种源；是否使用人工繁育子代种源；是否因物种保护目的；是否确需；是否遵守本法和《野生动物保护法》有关猎捕野生动物的规定。"] },
   fun breeding wild captive purpose necessary compliant =>
     breeding.and
       ((wild.and (purpose.and (necessary.and compliant)).not).or
        (wild.not.and captive.not))⟩

theorem wild_source_breach_iff (breeding wild captive purpose necessary compliant : FactStatus) :
    wildSourceBreach.expected breeding wild captive purpose necessary compliant = .established ↔
      breeding = .established ∧
        ((wild = .established ∧
            (purpose = .negated ∨ necessary = .negated ∨ compliant = .negated)) ∨
         (wild = .negated ∧ captive = .negated)) := by
  have hprov : (purpose.and (necessary.and compliant)).not = .established ↔
      purpose = .negated ∨ necessary = .negated ∨ compliant = .negated :=
    and3_not_est_iff purpose necessary compliant
  simp [wildSourceBreach, FactStatus.and_eq_established_iff, or_est_iff, not_est_iff,
    hprov]

theorem wild_source_referred_law_open :
    wildSourceBreach.expected .established .established .negated .established .established .undetermined = .undetermined ∧
    wildSourceBreach.expected .established .established .negated .established .established .negated = .established := by
  constructor <;> decide

/-! ## 第806条第1款：海洋资源开发与建设活动的保护义务 -/

@[legal_source] def art806p1 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 806, "1"⟩
  quotation := "开发利用海洋资源或者从事影响海洋生态环境的建设活动，应当根据国土空间规划科学合理布局，严格遵守国土空间用途管制要求，严守生态保护红线，不得造成海洋生态环境的损害。沿海省、自治区、直辖市人民政府应当加强对生态保护红线内人为活动的监督管理，定期评估保护成效。"

@[legal_model, legal_action] inductive MarineActivity where
  | resourceUse | construction
  deriving DecidableEq

@[legal_model] def marineActivities : LegalModel (List MarineActivity) :=
  ⟨{ source := art806p1
     methods := [.literal]
     conclusion := "本款以开发利用海洋资源和从事影响海洋生态环境的建设活动为适用对象，二者并列。"
     scopeNote := "仅涵盖本款明列的开发利用海洋资源或者影响海洋生态环境的建设活动；其他活动不在本款第一句射程。" },
   [.resourceUse, .construction]⟩

@[legal_model] def marineActivitiesMapping :
    LegalModel.EnumerationMapping marineActivities :=
  { entries := [("开发利用海洋资源", [.resourceUse]),
                ("从事影响海洋生态环境的建设活动", [.construction])] }

@[legal_model] def marineActivityActions :
    LegalModel (MarineActivity → List Action) :=
  ⟨{ source := art806p1
     methods := [.literal]
     conclusion := "两类活动均属主体实施的 conduct 类行为。"
     scopeNote := "共享词汇只标识行为上位概念，不决定本款义务内容、权限或责任。" },
   fun _ => [.conduct]⟩

@[legal_model] def marineBreach :
    LegalModel ((MarineActivity → FactStatus) → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := art806p1
     methods := [.literal, .systematic]
     conclusion := "开发利用海洋资源或者从事影响海洋生态环境的建设活动，须根据国土空间规划科学合理布局、严格遵守国土空间用途管制要求、严守生态保护红线，且不得造成海洋生态环境的损害；任一义务确定违反或者造成损害即构成违反。"
     scopeNote := "仅针对本款第一句的活动主体义务；沿海省级人民政府的监督管理与定期评估义务、第2款建设项目保护义务和第3款填海围海管理不在本模型内。布局合理性、用途管制、生态保护红线及损害认定均为开放标准，由外部核定。"
     externalFacts := ["是否属于开发利用海洋资源或者影响海洋生态环境的建设活动；布局是否科学合理并符合国土空间规划；是否严格遵守国土空间用途管制要求；是否严守生态保护红线；是否造成海洋生态环境损害。"] },
   fun acts layout useControl redline damage =>
     ((acts .resourceUse).or (acts .construction)).and
       (((layout.and (useControl.and redline)).not).or damage)⟩

theorem marine_breach_iff (acts : MarineActivity → FactStatus)
    (layout useControl redline damage : FactStatus) :
    marineBreach.expected acts layout useControl redline damage = .established ↔
      (acts .resourceUse = .established ∨ acts .construction = .established) ∧
        ((layout = .negated ∨ useControl = .negated ∨ redline = .negated) ∨
          damage = .established) := by
  simp [marineBreach, FactStatus.and_eq_established_iff, or_est_iff,
    and3_not_est_iff]

theorem marine_scope_and_damage_boundaries :
    marineBreach.expected (fun | .resourceUse => .established | .construction => .negated)
        .established .established .established .established = .established ∧
    marineBreach.expected (fun | .resourceUse => .established | .construction => .negated)
        .established .established .established .undetermined = .undetermined ∧
    marineBreach.expected (fun | .resourceUse => .established | .construction => .negated)
        .negated .established .established .negated = .established ∧
    marineBreach.expected (fun _ => .negated)
        .established .established .established .established = .negated := by
  decide

/-! ## 第806条第4款：海域用途改变与海域使用权终止后拆除 -/

@[legal_source] def art806p4 : SourceText where
  provision := ⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 806, "4"⟩
  quotation := "使用海域的单位和个人应当依照《中华人民共和国海域使用管理法》的规定，保护和科学合理使用海域，不得擅自改变经批准的海域用途。海域使用权终止后，应当及时拆除可能造成海洋环境污染、生态破坏或者影响其他用海项目的用海设施和构筑物。"

@[legal_model] def seaPurposeChangeBreach :
    LegalModel (FactStatus → Option String → String → FactStatus → FactStatus) :=
  ⟨{ source := art806p4
     methods := [.literal, .systematic]
     conclusion := "使用海域的单位和个人不得擅自改变经批准的海域用途：须存在经批准的海域用途、实际用途发生改变且未获授权。"
     scopeNote := "仅判断“擅自改变经批准的海域用途”禁令；《海域使用管理法》规定的用海申请、审批和用途分类标准不由此模型判断。未查明经批准用途时保持未定，不推定为擅自改变。"
     externalFacts := ["是否使用海域的单位或者个人；经批准的海域用途；实际海域用途；改变用途是否获得授权。用途类别标识由外部核定。"] },
   fun user approved actual authorized =>
     if user = .negated then .negated
     else match approved with
     | none => .undetermined
     | some appr =>
         if actual = appr then .negated
         else user.and authorized.not⟩

theorem sea_purpose_breach_iff (user : FactStatus) (approved : Option String)
    (actual : String) (authorized : FactStatus) :
    seaPurposeChangeBreach.expected user approved actual authorized = .established ↔
      user = .established ∧ ∃ appr, approved = some appr ∧ actual ≠ appr ∧ authorized = .negated := by
  cases user with
  | negated => simp [seaPurposeChangeBreach]
  | undetermined =>
      cases approved with
      | none => simp [seaPurposeChangeBreach]
      | some appr =>
          by_cases h : actual = appr
          · simp [seaPurposeChangeBreach, h]
          · cases authorized <;> simp [seaPurposeChangeBreach, h, FactStatus.and, FactStatus.not]
  | established =>
      cases approved with
      | none => simp [seaPurposeChangeBreach]
      | some appr =>
          by_cases h : actual = appr
          · simp [seaPurposeChangeBreach, h]
          · cases authorized <;> simp [seaPurposeChangeBreach, h, FactStatus.and, FactStatus.not]

@[legal_model, legal_non_action] inductive RemovalGround where
  | pollution | ecologicalDamage | affectsOtherProjects
  deriving DecidableEq

@[legal_model] def removalGrounds : LegalModel (List RemovalGround) :=
  ⟨{ source := art806p4
     methods := [.literal]
     conclusion := "海域使用权终止后应拆除的用海设施和构筑物，限于可能造成海洋环境污染、生态破坏或者影响其他用海项目者；三类情形分别认定。"
     scopeNote := "仅列举该句三类风险情形；“可能造成”的可能性判断及三项之外的生态影响由外部核定。" },
   [.pollution, .ecologicalDamage, .affectsOtherProjects]⟩

@[legal_model] def removalGroundsMapping :
    LegalModel.EnumerationMapping removalGrounds :=
  { entries := [("海洋环境污染", [.pollution]),
                ("生态破坏", [.ecologicalDamage]),
                ("影响其他用海项目", [.affectsOtherProjects])] }

@[legal_model] def seaRemovalBreach :
    LegalModel (FactStatus → FactStatus → (RemovalGround → FactStatus) →
      FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := art806p4
     methods := [.literal, .systematic]
     conclusion := "海域使用权终止后，对可能造成海洋环境污染、生态破坏或者影响其他用海项目的用海设施和构筑物，应当及时拆除；须存在设施或构筑物、落入三类风险之一、权利已终止且未及时拆除方构成违反。"
     scopeNote := "仅判断该句拆除义务；拆除范围限于三类风险情形，“可能造成”及“及时”为开放标准，由外部核定。未终止海域使用权或者设施不落入三类风险的，不适用本句。"
     externalFacts := ["海域使用权是否终止；是否存在用海设施和构筑物；是否可能造成海洋环境污染、生态破坏或者影响其他用海项目；是否已拆除；拆除是否及时。"] },
   fun terminated facilities grounds removed timely =>
     let groundAny :=
       (grounds .pollution).or ((grounds .ecologicalDamage).or (grounds .affectsOtherProjects))
     let dutyTrigger := terminated.and (facilities.and groundAny)
     let compliance := removed.and timely
     dutyTrigger.and compliance.not⟩

theorem sea_removal_breach_iff (terminated facilities removed timely : FactStatus)
    (grounds : RemovalGround → FactStatus) :
    seaRemovalBreach.expected terminated facilities grounds removed timely = .established ↔
      terminated = .established ∧ facilities = .established ∧
        (grounds .pollution = .established ∨
          (grounds .ecologicalDamage = .established ∨
            grounds .affectsOtherProjects = .established)) ∧
        (removed = .negated ∨ timely = .negated) := by
  have hG : ((grounds .pollution).or
        ((grounds .ecologicalDamage).or (grounds .affectsOtherProjects))) = .established ↔
      grounds .pollution = .established ∨
        (grounds .ecologicalDamage = .established ∨
          grounds .affectsOtherProjects = .established) := by
    rw [or_est_iff, or_est_iff]
  have hC : (removed.and timely).not = .established ↔
      removed = .negated ∨ timely = .negated := by
    rw [not_est_iff, and_neg_iff]
  simp [seaRemovalBreach, FactStatus.and_eq_established_iff, hG, hC, and_assoc]

/-! ## 第807条：专属经济区和大陆架主管机关授权框架 -/

@[legal_model] def marineAuthority :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 807, "1"⟩,
        "国家加强对专属经济区和大陆架自然资源开发利用活动的管理。中华人民共和国主管机关依照《中华人民共和国专属经济区和大陆架法》的规定，有权采取必要的措施，防止、减少和控制对海洋生态环境的破坏。"⟩
     methods := [.literal, .systematic]
     conclusion := "对专属经济区和大陆架自然资源开发利用活动，中华人民共和国主管机关依照《专属经济区和大陆架法》有权采取必要措施防止、减少和控制对海洋生态环境的破坏；活动范围、主管机关、必要措施及被转致法依据四者并存，方在本条口径内确认授权。"
     scopeNote := "仅确认本条授权框架；具体主管机关、措施种类及权限边界由《专属经济区和大陆架法》等外部核定，本模型不创设或者扩大权力，也不认定具体措施合法。"
     externalFacts := ["活动是否属于专属经济区或者大陆架自然资源开发利用；主体是否中华人民共和国主管机关；措施是否必要；是否依照《专属经济区和大陆架法》获得依据。"] },
   fun inScope competent necessary basis =>
     inScope.and (competent.and (necessary.and basis))⟩

theorem marine_authority_iff (inScope competent necessary basis : FactStatus) :
    marineAuthority.expected inScope competent necessary basis = .established ↔
      inScope = .established ∧ competent = .established ∧
        necessary = .established ∧ basis = .established := by
  simp [marineAuthority, FactStatus.and_eq_established_iff]

theorem marine_authority_scope_boundary :
    marineAuthority.expected .negated .established .established .established = .negated ∧
    marineAuthority.expected .established .negated .established .established = .negated ∧
    marineAuthority.expected .established .established .established .undetermined = .undetermined := by
  decide

/-! ## 第808条：深海海底区域资源勘探开发的转致义务 -/

@[legal_model] def deepSeabedDutyBreach :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_07_001", "2026-08-15", ArticleId.ordinary 808, "1"⟩,
        "从事深海海底区域资源勘探、开发活动应当依照《中华人民共和国深海海底区域资源勘探开发法》的规定，采取必要措施，保护和保全稀有或者脆弱的生态系统，以及衰竭、受威胁或者有灭绝危险的物种和其他海洋生物的生存环境，保护海洋生物多样性，维护海洋资源的可持续利用。"⟩
     methods := [.literal, .systematic]
     conclusion := "从事深海海底区域资源勘探、开发活动，应当依照《深海海底区域资源勘探开发法》的规定采取必要措施，保护相关生态系统、物种生存环境和海洋生物多样性；是否履行以该被转致法律为据。"
     scopeNote := "仅判断第808条适用主体范围及被转致法合规状态；“必要措施”与保护对象的具体判定由《深海海底区域资源勘探开发法》及配套规则核定，本模型不替代该法作实体判断。"
     externalFacts := ["是否位于深海海底区域；是否从事资源勘探、开发活动；是否依照《深海海底区域资源勘探开发法》的规定履行保护义务。"] },
   fun inArea engaged compliant =>
     (inArea.and engaged).and compliant.not⟩

theorem deep_seabed_breach_iff (inArea engaged compliant : FactStatus) :
    deepSeabedDutyBreach.expected inArea engaged compliant = .established ↔
      inArea = .established ∧ engaged = .established ∧ compliant = .negated := by
  simp [deepSeabedDutyBreach, FactStatus.and_eq_established_iff, not_est_iff, and_assoc]

theorem deep_seabed_referred_law_unknown :
    deepSeabedDutyBreach.expected .established .established .undetermined = .undetermined ∧
    deepSeabedDutyBreach.expected .negated .established .negated = .negated ∧
    deepSeabedDutyBreach.expected .established .negated .negated = .negated := by
  decide

/-! 对照逐条正文的定位回归。条号、款号改变不会改变计算结果，须单独核对。 -/
example :
    let refs := [forestLandLoggingBreach.reading.source, nonForestUpdateScope.reading.source,
      grasslandDutyBreach.reading.source, pastoralRotationalBreach.reading.source,
      artificialBreedingBreach.reading.source, breedingRecordBreach.reading.source,
      wildSourceBreach.reading.source, marineBreach.reading.source,
      seaPurposeChangeBreach.reading.source, seaRemovalBreach.reading.source,
      marineAuthority.reading.source, deepSeabedDutyBreach.reading.source]
    refs.map (fun s => (s.provision.article, s.provision.paragraph)) =
      [(803, "1"), (803, "1"), (804, "3"), (804, "4"), (805, "1"), (805, "2"),
       (805, "2"), (806, "1"), (806, "4"), (806, "4"), (807, "1"), (808, "1")] := by decide

end CnLaw.Semantics.Ecology.EcologicalCode.NaturalResourceUse
