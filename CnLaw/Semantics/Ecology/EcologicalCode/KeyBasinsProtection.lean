import CnLaw.Kernel.Edition
import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国生态环境法典》重要流域区域保护（第870–887条）

《中华人民共和国生态环境法典》（全国目录编号 `cn_07_001`，2026-08-15 施行；
文本依据仓库锚点 `lexifina/china-law@8cfb75cfc5`）第五编相关章节中有关长江、
黄河、青藏高原等重要流域区域保护的直接可判定规则。第870–887条中多数条款属于
原则性、规划性或转致性规定；本模块择取条文结构具有明确构成要件、边界或例外的
五组规则建模：

1. **第873条第二句**：流域重点生态功能区严重生态影响产业布局的附条件禁止；
2. **第876条**：长江流域江河湖泊岸线特殊管制的适用边界，以及转致《长江保护法》
   的违法性认定边界（不替被转致法律作实体判断）；
3. **第878条**：黄河流域水资源利用的三类用水优先顺位与削减顺位校验；
4. **第880条第2款**：黄河流域水土流失严重、生态脆弱区域生产建设活动的禁止、
   国家战略和国计民生需要例外、科学论证与依法审批程序；
5. **第884条第1款**：青藏高原雪山、冰川、冻土保护对象区分，以及“重要雪山冰川”
   封禁保护与冻土适用范围的边界。

其余条款（第870–872、874–875、877、879、881–883、885–887条）以原则倡导、
国家统筹建立制度、规划编制、转致单行法、协调机制或抽象监管要求为主，缺乏可由
本条直接判定的构成要件，未在本模块中强行改写为义务或禁止。第876、879、882条
等明确转致《长江保护法》《黄河保护法》《青藏高原生态保护法》的实体规则，本模块
仅保留适用边界与外部核定入口，不替被转致法律作实体判断。

所有规则均以三值事实状态 `FactStatus` 处理未核定事实；未核定不等于成立或不成立。
条文中“重要”“严重”“生态脆弱”“基本生态用水”“严格控制”等开放概念由外部核定，
本模块不自行设定阈值。“禁止”与“应当”按原文区分，带但书或例外的禁止不建模为
绝对禁止。条文互不合并为同名异义概念，模型均限定于本条及法典本版。
-/

namespace CnLaw.Semantics.Ecology.EcologicalCode.KeyBasinsProtection

open CnLaw CnLaw.Organization

@[legal_auxiliary "固定镜像版本元数据，不判断个案时际适用"]
def ecologyCode2026 : Edition.Version :=
  ⟨"cn_07_001", "法律/生态环境法典",
   "3d835a166433024fc70056605a801aff75bf7692382392c4302975302b53e1e6", 20260815, none⟩

inductive LawEdition where
  | current2026
  deriving DecidableEq

@[legal_edition_family]
def family : Edition.Family LawEdition :=
  ⟨"cn_07_001",
   [(.current2026, ⟨⟨"cn_07_001", "2026-08-15"⟩, "中华人民共和国生态环境法典"⟩)],
   by decide, by decide, by decide, by decide,
   [(.current2026, ⟨⟨"cn_07_001", "2026-08-15"⟩, ecologyCode2026⟩)]⟩

@[legal_auxiliary "并列候选读法一致时取共同三值结果，冲突或未定时保持未定"]
private def consensusStatus : FactStatus → FactStatus → FactStatus
  | .established, .established => .established
  | .negated, .negated => .negated
  | _, _ => .undetermined

@[legal_auxiliary "三值共识结果成立的充要条件，供并列读法模型证明"]
private theorem consensusStatus_established_iff (a b : FactStatus) :
    consensusStatus a b = .established ↔ a = .established ∧ b = .established := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值共识结果否定的充要条件，供并列读法模型证明"]
private theorem consensusStatus_negated_iff (a b : FactStatus) :
    consensusStatus a b = .negated ↔ a = .negated ∧ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值合取处于否定状态时的等价展开，供并列读法与例外条件证明"]
private theorem and_eq_negated_iff (a b : FactStatus) :
    a.and b = .negated ↔ a = .negated ∨ b = .negated := by
  cases a <;> cases b <;> decide

@[legal_auxiliary "三值否定处于成立状态时的等价展开，供并列读法与例外条件证明"]
private theorem not_eq_established_iff (a : FactStatus) :
    a.not = .established ↔ a = .negated := by
  cases a <;> decide

@[legal_auxiliary "三值否定处于否定状态时的等价展开，供并列读法与例外条件证明"]
private theorem not_eq_negated_iff (a : FactStatus) :
    a.not = .negated ↔ a = .established := by
  cases a <;> decide

@[legal_auxiliary "三项事实合取处于否定状态时的等价展开，供第873条读法B证明"]
private theorem all3_eq_negated_iff (a b c : FactStatus) :
    FactStatus.all [a, b, c] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated := by
  simp [FactStatus.all, and_eq_negated_iff]

@[legal_auxiliary "四项事实合取处于否定状态时的等价展开，供第873条读法A与第880条证明"]
private theorem all4_eq_negated_iff (a b c d : FactStatus) :
    FactStatus.all [a, b, c, d] = .negated ↔
      a = .negated ∨ b = .negated ∨ c = .negated ∨ d = .negated := by
  simp [FactStatus.all, and_eq_negated_iff]

/-! ## 一、第873条：重点生态功能区严重生态影响产业布局的附条件禁止 -/

/-- 第873条第二句读法A（同条语境限缩）：第二句“流域重点生态功能区”限于第一句
“长江、黄河等重要流域”，禁止需同时具备属于重要流域、属于流域重点生态功能区、
实施产业布局且对生态系统有严重影响四项要件。列为未核验候选解释，不单独选定。 -/
@[legal_model]
def art873IndustryBanReadingA :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 873 "1"
         quotation :=
           "长江、黄河等重要流域产业结构和布局应当与流域生态环境的承载能力相适应。禁止在流域重点生态功能区布局对生态系统有严重影响的产业。" }
     methods := [.literal, .systematic]
     conclusion :=
       "读法A将第二句“流域重点生态功能区”限缩于第一句所称长江、黄河等重要流域：只有在重要流域内、属于流域重点生态功能区、实施产业布局且该产业对生态系统有严重影响，才落入第二句禁止。"
     scopeNote :=
       "第873条第二句地域范围并列候选读法之一，status 为 unverified，不作现行唯一规则；不将地域范围读法争点定性为立法缺陷。第一句“与承载能力相适应”属原则性要求，不转化为额外阈值；不涵盖其他规划、环评或排放许可规则。"
     assumptions :=
       ["第二句“流域重点生态功能区”依本条第一句语境限于“长江、黄河等重要流域”。"]
     externalFacts :=
       ["是否属于长江、黄河等重要流域；是否属于流域重点生态功能区；是否构成产业布局；该产业是否对生态系统有严重影响（均由有权机关依相关名录、规划与评价外部核定）。"] },
   fun inBasin inKeyArea layout seriousImpact =>
     FactStatus.all [inBasin, inKeyArea, layout, seriousImpact]⟩

/-- 第873条第二句读法B（字面独立）：第二句按“流域重点生态功能区”文义适用于相应
功能区，不以属于第一句所称长江、黄河等重要流域为要件。列为未核验候选解释，不单独
选定。 -/
@[legal_model]
def art873IndustryBanReadingB :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 873 "1"
         quotation :=
           "长江、黄河等重要流域产业结构和布局应当与流域生态环境的承载能力相适应。禁止在流域重点生态功能区布局对生态系统有严重影响的产业。" }
     methods := [.literal]
     conclusion :=
       "读法B按第二句字面适用于流域重点生态功能区：只要属于流域重点生态功能区、实施产业布局且该产业对生态系统有严重影响，即落入第二句禁止，不以属于第一句所称重要流域为要件。"
     scopeNote :=
       "第873条第二句地域范围并列候选读法之一，status 为 unverified，不作现行唯一规则；不将地域范围读法争点定性为立法缺陷。第一句“与承载能力相适应”属原则性要求，不转化为额外阈值。"
     assumptions :=
       ["“流域重点生态功能区”按字面适用于相应功能区，不附加第一句“重要流域”地域要件。"]
     externalFacts :=
       ["是否属于流域重点生态功能区；是否构成产业布局；该产业是否对生态系统有严重影响（均由有权机关依相关名录、规划与评价外部核定）。"] },
   fun _inBasin inKeyArea layout seriousImpact =>
     FactStatus.all [inKeyArea, layout, seriousImpact]⟩

@[legal_auxiliary "第873条第二句两种地域范围读法的未核验候选解释投影"]
private def art873Candidate (id : String)
    (reading : LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus))
    (methods : List Interpretation.Method) (scope : String) :
    Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus) where
  id := id
  provisionId := "cn_07_001:2026-08-15:873.1"
  methods := methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第八百七十三条第一款",
             effectiveDate := some 20260815, scopeNote := scope }
  status := .unverified
  applies := fun _ => True
  holds := fun f => reading.expected f.1 f.2.1 f.2.2.1 f.2.2.2 = .established

/-- 两种地域范围读法并列作为未核验候选解释，不选定其中任何一种为现行唯一规则。 -/
@[legal_model]
def art873IndustryBanCandidates :
    LegalModel
      (Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus) ×
        Interpretation.Candidate (FactStatus × FactStatus × FactStatus × FactStatus)) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 873 "1"
         quotation :=
           "长江、黄河等重要流域产业结构和布局应当与流域生态环境的承载能力相适应。禁止在流域重点生态功能区布局对生态系统有严重影响的产业。" }
     methods := [.literal, .systematic]
     conclusion :=
       "第873条第二句“流域重点生态功能区”的地域范围存在两种并列候选读法：读法A按同条语境限于第一句重要流域，读法B按字面独立适用；两者均未经有权解释确认，不单独选定。"
     scopeNote :=
       "仅列读法A与读法B，二者 status 均为 unverified；两读法一致时由共识模型取共同结果，冲突或未定时保持未定。不将地域范围争点定性为立法缺陷。"
     externalFacts :=
       ["是否属于长江、黄河等重要流域；是否属于流域重点生态功能区；是否构成产业布局；该产业是否对生态系统有严重影响。"] },
   (art873Candidate "873.1.important-basins-context" art873IndustryBanReadingA
      [.literal, .systematic] "第二句‘流域重点生态功能区’依同条第一句语境限于长江、黄河等重要流域，禁止需具备重要流域要件。",
    art873Candidate "873.1.literal-function-areas" art873IndustryBanReadingB
      [.literal] "第二句按‘流域重点生态功能区’文义适用于相应功能区，不以属于长江、黄河等重要流域为要件。")⟩

/-- 共识模型：两读法一致时取共同三值结果，冲突或未定时保持未定。对外禁止判断以
本模型为准，不单独选定读法A或读法B。 -/
@[legal_model]
def art873IndustryBan :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 873 "1"
         quotation :=
           "长江、黄河等重要流域产业结构和布局应当与流域生态环境的承载能力相适应。禁止在流域重点生态功能区布局对生态系统有严重影响的产业。" }
     methods := [.literal, .systematic]
     conclusion :=
       "读法A与读法B并列且均未核验时：只有两读法共同成立的结果才成立，共同否定时才否定；重要流域外重点生态功能区是否禁止存在读法分歧时保持未定。对外禁止判断不单独选定读法A或读法B。"
     scopeNote :=
       "共享结论取两候选读法的共同三值结果，不选定读法A（同条语境限缩）或读法B（字面独立）为唯一现行规则；不将地域范围争点定性为立法缺陷。第一句“与承载能力相适应”仍为原则性要求。"
     externalFacts :=
       ["是否属于长江、黄河等重要流域；是否属于流域重点生态功能区；是否构成产业布局；该产业是否对生态系统有严重影响（均由有权机关依相关名录、规划与评价外部核定）。"] },
   fun inBasin inKeyArea layout seriousImpact =>
     consensusStatus
       (art873IndustryBanReadingA.expected inBasin inKeyArea layout seriousImpact)
       (art873IndustryBanReadingB.expected inBasin inKeyArea layout seriousImpact)⟩

/-- 读法A下，禁止成立须同时具备重要流域、重点生态功能区、产业布局及严重影响四项要件。 -/
theorem art873_readingA_prohibited_iff
    (inBasin inKeyArea layout seriousImpact : FactStatus) :
    art873IndustryBanReadingA.expected inBasin inKeyArea layout seriousImpact = .established ↔
      inBasin = .established ∧ inKeyArea = .established ∧
        layout = .established ∧ seriousImpact = .established := by
  simp [art873IndustryBanReadingA, FactStatus.all_eq_established_iff]

/-- 读法B下，禁止成立不要求属于重要流域，仅需重点生态功能区、产业布局及严重影响三项要件。 -/
theorem art873_readingB_prohibited_iff
    (inBasin inKeyArea layout seriousImpact : FactStatus) :
    art873IndustryBanReadingB.expected inBasin inKeyArea layout seriousImpact = .established ↔
      inKeyArea = .established ∧ layout = .established ∧ seriousImpact = .established := by
  simp [art873IndustryBanReadingB, FactStatus.all_eq_established_iff]

/-- 两项候选解释 status 均为 unverified，均不属于现行可接受规则集；在重要流域外
重点生态功能区布局严重生态影响产业时，读法A否定禁止而读法B肯定禁止，两读法分歧。 -/
theorem art873_readings_disagree :
    art873IndustryBanCandidates.expected.1.status = .unverified ∧
    art873IndustryBanCandidates.expected.2.status = .unverified ∧
    art873IndustryBanCandidates.expected.1.isCurrent = false ∧
    art873IndustryBanCandidates.expected.2.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : FactStatus × FactStatus × FactStatus × FactStatus =>
        f.1 = .negated ∧ f.2.1 = .established ∧
          f.2.2.1 = .established ∧ f.2.2.2 = .established)
      art873IndustryBanCandidates.expected.1.holds
      art873IndustryBanCandidates.expected.2.holds := by
  let f : FactStatus × FactStatus × FactStatus × FactStatus :=
    (.negated, .established, .established, .established)
  have hA : ¬ (art873IndustryBanCandidates.expected.1).holds f := by
    show art873IndustryBanReadingA.expected .negated .established .established
      .established ≠ .established
    decide
  have hB : (art873IndustryBanCandidates.expected.2).holds f := by
    show art873IndustryBanReadingB.expected .negated .established .established
      .established = .established
    decide
  refine ⟨by decide, by decide, by decide, by decide,
    ⟨f, by decide, Or.inr ⟨hB, hA⟩⟩⟩

/-- 共识下禁止成立当且仅当两读法共同成立（据此亦要求重要流域、重点生态功能区、
产业布局及严重影响四项要件全部成立）。 -/
theorem art873_prohibited_iff
    (inBasin inKeyArea layout seriousImpact : FactStatus) :
    art873IndustryBan.expected inBasin inKeyArea layout seriousImpact = .established ↔
      art873IndustryBanReadingA.expected inBasin inKeyArea layout seriousImpact =
          .established ∧
        art873IndustryBanReadingB.expected inBasin inKeyArea layout seriousImpact =
          .established := by
  rw [art873IndustryBan, consensusStatus_established_iff]

/-- 共识下禁止被否定当且仅当两读法共同否定：重点生态功能区、产业布局或严重影响
中至少一项被否定；重要流域要件被否定而其余三项成立时两读法冲突，不在此列。 -/
theorem art873_consensus_negated_iff
    (inBasin inKeyArea layout seriousImpact : FactStatus) :
    art873IndustryBan.expected inBasin inKeyArea layout seriousImpact = .negated ↔
      inKeyArea = .negated ∨ layout = .negated ∨ seriousImpact = .negated := by
  rw [art873IndustryBan, consensusStatus_negated_iff]
  have hA :
      art873IndustryBanReadingA.expected inBasin inKeyArea layout seriousImpact = .negated ↔
        inBasin = .negated ∨ inKeyArea = .negated ∨
          layout = .negated ∨ seriousImpact = .negated := by
    simp [art873IndustryBanReadingA, all4_eq_negated_iff]
  have hB :
      art873IndustryBanReadingB.expected inBasin inKeyArea layout seriousImpact = .negated ↔
        inKeyArea = .negated ∨ layout = .negated ∨ seriousImpact = .negated := by
    simp [art873IndustryBanReadingB, all3_eq_negated_iff]
  rw [hA, hB]
  constructor
  · rintro ⟨_, hK⟩
    exact hK
  · intro hK
    exact ⟨Or.inr hK, hK⟩

/-- 不属重要流域但属重点生态功能区且构成严重生态影响产业布局时：读法A否定禁止，
读法B肯定禁止，共识结果保持未定，不单选任一读法。 -/
theorem art873_conflict_inBasin_negated_pending :
    art873IndustryBanReadingA.expected .negated .established .established .established =
        .negated ∧
    art873IndustryBanReadingB.expected .negated .established .established .established =
        .established ∧
    art873IndustryBan.expected .negated .established .established .established =
        .undetermined := by
  decide

/-! ## 二、第876条：长江流域江河湖泊岸线特殊管制与转致边界 -/

/-- 第876条特殊管制的地域与对象范围：长江流域与江河湖泊岸线两项并存。 -/
@[legal_model]
def art876SpecialControl :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 876 "1"
         quotation :=
           "国家对长江流域江河湖泊岸线实施特殊管制，依照《中华人民共和国长江保护法》的规定划定江河湖泊岸线保护范围，制定江河湖泊岸线保护规划，严格控制岸线开发建设，促进岸线合理高效利用。" }
     methods := [.literal, .systematic]
     conclusion :=
       "第876条的特殊管制以长江流域江河湖泊岸线为限：地域属于长江流域且对象属于江河湖泊岸线时成立；其他流域或非江河湖泊岸线不落入本条特殊管制。"
     scopeNote :=
       "仅判断特殊管制的适用对象与地域边界，不自行确定岸线保护范围、岸线保护规划或具体开发建设管制标准。"
     externalFacts := ["是否位于长江流域；是否属于江河湖泊岸线。"] },
   fun inYangtze isShoreline => inYangtze.and isShoreline⟩

/-- 第876条的转致边界：具体开发建设是否违法，须以依《长江保护法》及配套岸线保护
范围、保护规划等作出的外部认定为据，本条不自行设定绝对禁止或以“严格控制”
替代实体构成要件。 -/
@[legal_model]
def art876ReferredLawFinding :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 876 "1"
         quotation :=
           "国家对长江流域江河湖泊岸线实施特殊管制，依照《中华人民共和国长江保护法》的规定划定江河湖泊岸线保护范围，制定江河湖泊岸线保护规划，严格控制岸线开发建设，促进岸线合理高效利用。" }
     methods := [.literal, .systematic]
     conclusion :=
       "第876条在特殊管制范围内转致《长江保护法》划定保护范围、制定保护规划并严格控制岸线开发建设；具体行为是否构成违法开发建设，取决于依《长江保护法》及其岸线保护范围、保护规划等作出的外部认定，不由本条径行推定。"
     scopeNote :=
       "仅记录转致与外部认定入口，不替《长江保护法》及配套规范作实体判断；不将“严格控制”解释为对一切开发建设的绝对禁止。外部认定未核定时保持未定，既不推定违法，也不推定合法。"
     externalFacts :=
       ["是否位于长江流域江河湖泊岸线；依《长江保护法》划定的岸线保护范围与保护规划；依《长江保护法》等对具体开发建设行为作出的违法性认定。"] },
   fun inYangtze isShoreline externalFinding =>
     (art876SpecialControl.expected inYangtze isShoreline).and externalFinding⟩

/-- 第876条特殊管制成立当且仅当位于长江流域且属于江河湖泊岸线。 -/
theorem art876_special_control_iff (inYangtze isShoreline : FactStatus) :
    art876SpecialControl.expected inYangtze isShoreline = .established ↔
      inYangtze = .established ∧ isShoreline = .established := by
  simp [art876SpecialControl, FactStatus.and_eq_established_iff]

/-- 第876条转致路径下的违法性认定成立，以特殊管制范围成立和外部认定成立为前提。 -/
theorem art876_external_finding_iff
    (inYangtze isShoreline externalFinding : FactStatus) :
    art876ReferredLawFinding.expected inYangtze isShoreline externalFinding = .established ↔
      (inYangtze = .established ∧ isShoreline = .established) ∧
        externalFinding = .established := by
  simp [art876ReferredLawFinding, art876SpecialControl, FactStatus.and_eq_established_iff]

/-- 特殊管制范围已成立但转致法律的外部认定未核定时，结果保持未定。 -/
theorem art876_unverified_finding_undetermined
    (inYangtze isShoreline : FactStatus)
    (hYangtze : inYangtze = .established) (hShoreline : isShoreline = .established) :
    art876ReferredLawFinding.expected inYangtze isShoreline .undetermined = .undetermined := by
  subst hYangtze
  subst hShoreline
  rfl

/-- 不属于长江流域的岸线，不落入第876条特殊管制及其转致路径。 -/
theorem art876_outside_yangtze_negated
    (isShoreline externalFinding : FactStatus) :
    art876ReferredLawFinding.expected .negated isShoreline externalFinding = .negated := by
  cases isShoreline <;> cases externalFinding <;> rfl

/-! ## 三、第878条：黄河流域水资源利用优先顺位 -/

/-- 第878条明列的黄河流域三类用水类别。 -/
@[legal_model, legal_non_action]
inductive UseClass where
  | domestic
  | basicEcological
  | production
  deriving DecidableEq

@[legal_model]
def useClasses : LegalModel (List UseClass) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal]
     conclusion := "第878条并列列举三类用水：城乡居民生活用水、基本生态用水、生产用水。"
     scopeNote := "仅映射明列三类用水；不涵盖其他取用水类型或具体水量标准。" },
   [.domestic, .basicEcological, .production]⟩

@[legal_model]
def useClassMapping : LegalModel.EnumerationMapping useClasses :=
  { entries :=
      [ ("城乡居民生活用水", [.domestic])
      , ("基本生态用水", [.basicEcological])
      , ("生产用水", [.production]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第878条读法A（严格三级顺位）：按条文明列顺序，城乡居民生活用水优先于基本
生态用水和生产用水，基本生态用水优先于生产用水。列为未核验候选解释，不单独选定；
不设定水量、保证率或节水技术标准。 -/
@[legal_model]
def art878HigherPriorityReadingA : LegalModel (UseClass → UseClass → Bool) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal, .systematic]
     conclusion :=
       "读法A按条文明列顺序将三类用水解释为严格三级顺位：城乡居民生活用水优先于基本生态用水和生产用水，基本生态用水优先于生产用水。"
     scopeNote :=
       "第878条优先顺位并列候选读法之一，status 为 unverified，不作现行唯一规则；不将基本生态用水与生产用水的顺位读法争点定性为立法缺陷。不设定具体可供水量、基本生态用水保障阈值或节水技术标准。"
     assumptions :=
       ["按条文明列顺序解释为顺位递减：城乡居民生活用水 > 基本生态用水 > 生产用水。"]
     externalFacts := ["特定取水、供水、调水或用水削减情形所属类别与事实。"] },
   fun higher lower =>
     let rank : UseClass → Nat
       | .domestic => 0
       | .basicEcological => 1
       | .production => 2
     decide (rank higher < rank lower)⟩

/-- 第878条读法B（仅生活用水优先明确）：“优先满足”仅明确城乡居民生活用水优先于
基本生态用水和生产用水；“保障”与“统筹”是不同规范模态，不当然推出基本生态用水
严格高于生产用水。列为未核验候选解释，不单独选定。 -/
@[legal_model]
def art878HigherPriorityReadingB : LegalModel (UseClass → UseClass → Bool) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal]
     conclusion :=
       "读法B仅按“优先满足”明确城乡居民生活用水优先于其他两类用水；对基本生态用水“保障”与生产用水“统筹”不解释为严格先后顺位，二者之间不作优先排序。"
     scopeNote :=
       "第878条优先顺位并列候选读法之一，status 为 unverified，不作现行唯一规则；不将基本生态用水与生产用水的顺位读法争点定性为立法缺陷。不设定具体可供水量、基本生态用水保障阈值或节水技术标准。"
     assumptions :=
       ["“优先满足城乡居民生活用水”明确生活用水优先于其他两类；基本生态用水与生产用水之间无严格先后顺位。"]
     externalFacts := ["特定取水、供水、调水或用水削减情形所属类别与事实。"] },
   fun higher lower => decide (higher = .domestic ∧ lower ≠ .domestic)⟩

/-- 读法A下顺位关系的完整刻画：生活高于基本生态、生活高于生产、基本生态高于生产。 -/
theorem art878_readingA_priority_iff (higher lower : UseClass) :
    art878HigherPriorityReadingA.expected higher lower = true ↔
      (higher = .domestic ∧ lower = .basicEcological) ∨
      (higher = .domestic ∧ lower = .production) ∨
      (higher = .basicEcological ∧ lower = .production) := by
  cases higher <;> cases lower <;> decide

/-- 读法B下顺位关系仅为生活用水优先于其他两类，基本生态用水与生产用水之间互不
成立优先关系。 -/
theorem art878_readingB_priority_iff (higher lower : UseClass) :
    art878HigherPriorityReadingB.expected higher lower = true ↔
      higher = .domestic ∧ lower ≠ .domestic := by
  cases higher <;> cases lower <;> decide

/-- 生活用水优先于其他两类是两读法共同点：对任一非生活用水类别，两读法均确认
城乡居民生活用水的优先地位。 -/
theorem art878_common_domestic_priority (other : UseClass) (h : other ≠ .domestic) :
    art878HigherPriorityReadingA.expected .domestic other = true ∧
    art878HigherPriorityReadingB.expected .domestic other = true := by
  cases other with
  | domestic => exact absurd rfl h
  | basicEcological => decide
  | production => decide

/-- 读法A下的削减顺位校验：在黄河流域水资源利用中，为保障较低顺位用水而削减较高
顺位用水（包括为生产用水削减基本生态用水）不符合顺位；事实未核定时保持未定。 -/
@[legal_model]
def art878CurtailmentReadingA :
    LegalModel (FactStatus → UseClass → UseClass → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal, .systematic]
     conclusion :=
       "读法A（严格三级顺位）：在黄河流域水资源利用中，为保障较低顺位用水而削减较高顺位用水（例如为生产用水削减生活用水或基本生态用水）不符合第878条顺位；削减较低顺位以保障较高顺位则符合。"
     scopeNote :=
       "第878条削减顺位并列候选读法之一，status 为 unverified，不作现行唯一规则；不将基本生态与生产之间的严格排序争点定性为立法缺陷。不判断具体取水许可、水量分配方案、节水义务或其他条款；是否属于黄河流域水资源利用以及实际削减关系由外部核定。"
     externalFacts := ["是否属于黄河流域水资源利用；被削减与被保障的用水类别及实际削减关系。"] },
   fun inYellow curtailed kept =>
     inYellow.and (FactStatus.ofBool (!(art878HigherPriorityReadingA.expected curtailed kept)))⟩

/-- 读法B下的削减顺位校验：仅校验生活用水与其他两类之间，不得为其他用水削减生活
用水；生活用水优先于其他两类在削减中同样成立；基本生态与生产之间不作严格顺位
认定。事实未核定时保持未定。 -/
@[legal_model]
def art878CurtailmentReadingB :
    LegalModel (FactStatus → UseClass → UseClass → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal]
     conclusion :=
       "读法B（仅生活用水优先明确）：在黄河流域水资源利用中，不得为保障基本生态用水或生产用水而削减城乡居民生活用水；削减基本生态用水以保障生产用水、或削减生产用水以保障基本生态用水，不因本读法单独认定违反第878条顺位。"
     scopeNote :=
       "第878条削减顺位并列候选读法之一，status 为 unverified，不作现行唯一规则；不将基本生态与生产之间的顺位争点定性为立法缺陷。不判断具体取水许可、水量分配方案、节水义务或其他条款；是否属于黄河流域水资源利用以及实际削减关系由外部核定。"
     externalFacts := ["是否属于黄河流域水资源利用；被削减与被保障的用水类别及实际削减关系。"] },
   fun inYellow curtailed kept =>
     inYellow.and (FactStatus.ofBool (!(art878HigherPriorityReadingB.expected curtailed kept)))⟩

@[legal_auxiliary "第878条削减顺位两种读法的未核验候选解释投影"]
private def art878CurtailmentCandidate (id : String)
    (reading : LegalModel (FactStatus → UseClass → UseClass → FactStatus))
    (methods : List Interpretation.Method) (scope : String) :
    Interpretation.Candidate (FactStatus × UseClass × UseClass) where
  id := id
  provisionId := "cn_07_001:2026-08-15:878.1"
  methods := methods
  basis := { kind := .statutoryText,
             sourceTitle := "中华人民共和国生态环境法典第八百七十八条第一款",
             effectiveDate := some 20260815, scopeNote := scope }
  status := .unverified
  applies := fun _ => True
  holds := fun f => reading.expected f.1 f.2.1 f.2.2 = .established

/-- 两种削减顺位读法并列作为未核验候选解释，不选定其中任何一种为现行唯一规则。 -/
@[legal_model]
def art878CurtailmentCandidates :
    LegalModel
      (Interpretation.Candidate (FactStatus × UseClass × UseClass) ×
        Interpretation.Candidate (FactStatus × UseClass × UseClass)) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal, .systematic]
     conclusion :=
       "第878条三类用水的优先顺位存在两种并列候选读法：读法A按列明顺序采生活 > 基本生态 > 生产的严格三级顺位，读法B仅明确生活用水优先于其他两类；两者均未经有权解释确认，不单独选定。"
     scopeNote :=
       "仅列读法A与读法B，二者 status 均为 unverified；两读法一致时由共识模型取共同结果，冲突或未定时保持未定。不将顺位争点定性为立法缺陷。"
     externalFacts :=
       ["是否属于黄河流域水资源利用；被削减与被保障的用水类别及实际削减关系。"] },
   (art878CurtailmentCandidate "878.1.strict-three-tier" art878CurtailmentReadingA
      [.literal, .systematic] "基本生态用水严格高于生产用水，削减基本生态以保障生产不符合顺位。",
    art878CurtailmentCandidate "878.1.domestic-priority-only" art878CurtailmentReadingB
      [.literal] "仅生活用水优先于其他两类；基本生态与生产之间不设严格削减顺位。")⟩

/-- 共识模型：两读法一致时取共同三值结果，冲突或未定时保持未定。对外削减顺位
合规判断以本模型为准，不单独选定读法A或读法B。 -/
@[legal_model]
def art878CurtailmentCompliance :
    LegalModel (FactStatus → UseClass → UseClass → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 878 "1"
         quotation :=
           "黄河流域水资源利用，应当坚持节水优先、统筹兼顾、集约使用、精打细算，优先满足城乡居民生活用水，保障基本生态用水，统筹生产用水。" }
     methods := [.literal, .systematic]
     conclusion :=
       "读法A与读法B并列且均未核验时：只有两读法共同成立的削减顺位合规结果才成立；生活用水优先于其他两类为共同点；为生产用水削减基本生态用水时两读法分歧，共识结果保持未定。"
     scopeNote :=
       "共享结论取两候选读法的共同三值结果，不选定读法A（严格三级顺位）或读法B（仅生活用水优先）为唯一现行规则；不将基本生态与生产之间的顺位争点定性为立法缺陷。不判断具体取水许可、水量分配方案、节水义务或其他条款。"
     externalFacts := ["是否属于黄河流域水资源利用；被削减与被保障的用水类别及实际削减关系。"] },
   fun inYellow curtailed kept =>
     consensusStatus
       (art878CurtailmentReadingA.expected inYellow curtailed kept)
       (art878CurtailmentReadingB.expected inYellow curtailed kept)⟩

/-- 读法A下削减顺位合规成立，当且仅当属于黄河流域水资源利用且被削减类别不优先
于被保障类别（按严格三级顺位）。 -/
theorem art878_readingA_curtailment_iff
    (inYellow : FactStatus) (curtailed kept : UseClass) :
    art878CurtailmentReadingA.expected inYellow curtailed kept = .established ↔
      inYellow = .established ∧
        art878HigherPriorityReadingA.expected curtailed kept = false := by
  cases inYellow <;> cases h : art878HigherPriorityReadingA.expected curtailed kept <;>
    simp [art878CurtailmentReadingA, FactStatus.and, FactStatus.ofBool, h]

/-- 读法B下削减顺位合规成立，当且仅当属于黄河流域水资源利用且未为其他用水削减
生活用水。 -/
theorem art878_readingB_curtailment_iff
    (inYellow : FactStatus) (curtailed kept : UseClass) :
    art878CurtailmentReadingB.expected inYellow curtailed kept = .established ↔
      inYellow = .established ∧
        art878HigherPriorityReadingB.expected curtailed kept = false := by
  cases inYellow <;> cases h : art878HigherPriorityReadingB.expected curtailed kept <;>
    simp [art878CurtailmentReadingB, FactStatus.and, FactStatus.ofBool, h]

/-- 两项候选解释 status 均为 unverified，均不属于现行可接受规则集；为生产用水削减
基本生态用水时读法A认定不符合顺位而读法B不认定不符合，共识结果保持未定。 -/
theorem art878_curtailment_readings_disagree :
    art878CurtailmentCandidates.expected.1.status = .unverified ∧
    art878CurtailmentCandidates.expected.2.status = .unverified ∧
    art878CurtailmentCandidates.expected.1.isCurrent = false ∧
    art878CurtailmentCandidates.expected.2.isCurrent = false ∧
    Interpretation.DisagreeOn
      (fun f : FactStatus × UseClass × UseClass =>
        f.1 = .established ∧ f.2.1 = .basicEcological ∧ f.2.2 = .production)
      art878CurtailmentCandidates.expected.1.holds
      art878CurtailmentCandidates.expected.2.holds ∧
    art878CurtailmentCompliance.expected .established .basicEcological .production =
      .undetermined := by
  let f : FactStatus × UseClass × UseClass :=
    (.established, .basicEcological, .production)
  have hA : art878CurtailmentReadingA.expected .established .basicEcological .production =
      .negated := by decide
  have hB : art878CurtailmentReadingB.expected .established .basicEcological .production =
      .established := by decide
  have hCons : art878CurtailmentCompliance.expected .established .basicEcological
      .production = .undetermined := by decide
  refine ⟨by decide, by decide, by decide, by decide, ?_, hCons⟩
  refine ⟨f, by decide, Or.inr ⟨?_, ?_⟩⟩
  · show art878CurtailmentReadingB.expected .established .basicEcological .production =
      .established
    exact hB
  · show ¬ art878CurtailmentReadingA.expected .established .basicEcological .production =
      .established
    rw [hA]
    decide

/-- 共识下削减顺位合规成立当且仅当属于黄河流域水资源利用，且两读法各自均不认定
存在较高顺位类别被削减。 -/
theorem art878_curtailment_compliance_iff
    (inYellow : FactStatus) (curtailed kept : UseClass) :
    art878CurtailmentCompliance.expected inYellow curtailed kept = .established ↔
      inYellow = .established ∧
        art878HigherPriorityReadingA.expected curtailed kept = false ∧
        art878HigherPriorityReadingB.expected curtailed kept = false := by
  rw [art878CurtailmentCompliance, consensusStatus_established_iff,
    art878_readingA_curtailment_iff, art878_readingB_curtailment_iff]
  constructor
  · rintro ⟨⟨hy, hA⟩, ⟨_, hB⟩⟩
    exact ⟨hy, hA, hB⟩
  · rintro ⟨hy, hA, hB⟩
    exact ⟨⟨hy, hA⟩, ⟨hy, hB⟩⟩

/-- 共识下削减顺位不合规被否定（即共同否定合规）当且仅当不在黄河流域，或为其他
用水削减城乡居民生活用水；基本生态与生产之间的读法分歧不产生共同否定。 -/
theorem art878_curtailment_consensus_negated_iff
    (inYellow : FactStatus) (curtailed kept : UseClass) :
    art878CurtailmentCompliance.expected inYellow curtailed kept = .negated ↔
      inYellow = .negated ∨ (curtailed = .domestic ∧ kept ≠ .domestic) := by
  cases inYellow <;> cases curtailed <;> cases kept <;>
    simp [art878CurtailmentCompliance, art878CurtailmentReadingA,
      art878CurtailmentReadingB, art878HigherPriorityReadingA,
      art878HigherPriorityReadingB, consensusStatus, FactStatus.and, FactStatus.ofBool]

/-- 为生产用水削减基本生态用水时：读法A认定不符合顺位，读法B不认定不符合，共识
结果保持未定，体现两读法并列而不单选严格三级顺位。 -/
theorem art878_curtailment_conflict_undetermined :
    art878CurtailmentReadingA.expected .established .basicEcological .production =
        .negated ∧
    art878CurtailmentReadingB.expected .established .basicEcological .production =
        .established ∧
    art878CurtailmentCompliance.expected .established .basicEcological .production =
        .undetermined := by
  decide

/-! ## 四、第880条第2款：黄河流域水土流失严重、生态脆弱区域的禁止与例外 -/

/-- 第880条第2款生产建设活动的事实条件。 -/
@[legal_model]
structure Art880Project where
  inYellowBasin : FactStatus
  inErosionFragileArea : FactStatus
  isProductionConstruction : FactStatus
  mayCauseErosion : FactStatus
  statutoryNeed : FactStatus
  scientificDemonstration : FactStatus
  approvalCompleted : FactStatus

/-- 第880条第2款禁止与但书：位于黄河流域水土流失严重、生态脆弱区域开展可能造成
水土流失的生产建设活动，原则上禁止；确因国家战略和国计民生需要建设的，须同时
完成科学论证并依法办理审批手续，才不落入禁止。任何一种法定程序未完成或事实未
核定时，按三值逻辑处理。 -/
@[legal_model]
def art880Prohibition : LegalModel (Art880Project → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 880 "2"
         quotation :=
           "禁止在黄河流域水土流失严重、生态脆弱区域开展可能造成水土流失的生产建设活动。确因国家战略和国计民生需要建设的，应当进行科学论证，并依法办理审批手续。" }
     methods := [.literal, .systematic]
     conclusion :=
       "黄河流域水土流失严重、生态脆弱区域内的生产建设活动，如可能造成水土流失，原则上禁止；确因国家战略和国计民生需要建设的，须同时满足科学论证和依法办理审批手续两项程序要求，才排除禁止。该禁止并非绝对禁止。"
     scopeNote :=
       "仅判断第2款禁止与法定例外路径；不替代“水土流失严重、生态脆弱区域”划定、国家战略和国计民生需要认定、科学论证审查或审批机关对审批手续合法性的判断。区域描述中“水土流失严重、生态脆弱”的内部组合读法及“国家战略和国计民生需要”的复合需要认定，保留外部核定，不自行细分。"
     externalFacts :=
       ["是否位于黄河流域；是否属于水土流失严重、生态脆弱区域；是否属于生产建设活动；是否可能造成水土流失；是否确因国家战略和国计民生需要；是否已完成科学论证；是否已依法办理审批手续。"] },
   fun p =>
     let base :=
       FactStatus.all
         [p.inYellowBasin, p.inErosionFragileArea,
          p.isProductionConstruction, p.mayCauseErosion]
     let exceptionMet :=
       p.statutoryNeed.and (p.scientificDemonstration.and p.approvalCompleted)
     base.and exceptionMet.not⟩

/-- 第880条第2款禁止成立，当且仅当四项基础要件全部成立，且国家战略和国计民生需要、
科学论证、依法办理审批手续三项例外要件中至少一项被否定。 -/
theorem art880_prohibited_iff (p : Art880Project) :
    art880Prohibition.expected p = .established ↔
      (p.inYellowBasin = .established ∧ p.inErosionFragileArea = .established ∧
        p.isProductionConstruction = .established ∧ p.mayCauseErosion = .established) ∧
      (p.statutoryNeed = .negated ∨ p.scientificDemonstration = .negated ∨
        p.approvalCompleted = .negated) := by
  change
    (FactStatus.all
        [p.inYellowBasin, p.inErosionFragileArea, p.isProductionConstruction,
          p.mayCauseErosion]).and
      (p.statutoryNeed.and (p.scientificDemonstration.and p.approvalCompleted)).not =
        .established ↔ _
  rw [FactStatus.and_eq_established_iff, not_eq_established_iff,
    and_eq_negated_iff, and_eq_negated_iff, FactStatus.all_eq_established_iff]
  simp [List.mem_cons, and_assoc]

/-- 第880条第2款禁止被排除（结果为否定）的完整情形：任一基础要件被否定，或国家
战略和国计民生需要、科学论证、依法办理审批手续三项例外要件全部成立。 -/
theorem art880_prohibition_negated_iff (p : Art880Project) :
    art880Prohibition.expected p = .negated ↔
      (p.inYellowBasin = .negated ∨ p.inErosionFragileArea = .negated ∨
        p.isProductionConstruction = .negated ∨ p.mayCauseErosion = .negated) ∨
      (p.statutoryNeed = .established ∧ p.scientificDemonstration = .established ∧
        p.approvalCompleted = .established) := by
  change
    (FactStatus.all
        [p.inYellowBasin, p.inErosionFragileArea, p.isProductionConstruction,
          p.mayCauseErosion]).and
      (p.statutoryNeed.and (p.scientificDemonstration.and p.approvalCompleted)).not =
        .negated ↔ _
  rw [and_eq_negated_iff, not_eq_negated_iff, all4_eq_negated_iff]
  simp [FactStatus.and_eq_established_iff, or_assoc]

/-- 基础要件均成立、国家战略和国计民生需要与科学论证均已成立，但审批手续尚未
核定时，第880条第2款禁止结果保持未定，不推定合法也不推定违法。 -/
theorem art880_unverified_approval_undetermined (p : Art880Project)
    (hb : p.inYellowBasin = .established)
    (ha : p.inErosionFragileArea = .established)
    (hp : p.isProductionConstruction = .established)
    (hm : p.mayCauseErosion = .established)
    (hn : p.statutoryNeed = .established)
    (hd : p.scientificDemonstration = .established)
    (happ : p.approvalCompleted = .undetermined) :
    art880Prohibition.expected p = .undetermined := by
  simp [art880Prohibition, hb, ha, hp, hm, hn, hd, happ,
    FactStatus.all, FactStatus.and, FactStatus.not]

/-! ## 五、第884条第1款：青藏高原雪山、冰川、冻土保护对象与封禁保护边界 -/

/-- 第884条第1款列举的青藏高原雪山、冰川、冻土三类保护对象。 -/
@[legal_model, legal_non_action]
inductive CryosphereObject where
  | snowMountain
  | glacier
  | frozenSoil
  deriving DecidableEq

@[legal_model]
def cryosphereObjects : LegalModel (List CryosphereObject) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 884 "1"
         quotation :=
           "国家建立健全青藏高原雪山冰川冻土保护制度，加强对雪山冰川冻土的监测预警和系统保护，对重要雪山冰川实施封禁保护，采取有效措施，严格控制人为扰动。" }
     methods := [.literal]
     conclusion := "第884条第1款并列列举雪山、冰川、冻土三类保护对象，均纳入监测预警和系统保护。"
     scopeNote := "仅映射第1款三类保护对象；不涵盖第2款江河湖泊、草原、天然林、湿地、泥炭等对象。" },
   [.snowMountain, .glacier, .frozenSoil]⟩

@[legal_model]
def cryosphereObjectsMapping : LegalModel.EnumerationMapping cryosphereObjects :=
  { entries :=
      [ ("雪山", [.snowMountain])
      , ("冰川", [.glacier])
      , ("冻土", [.frozenSoil]) ]
    termsPresent := by decide
    distinctTerms := by decide
    distinctValues := by decide
    complete := by decide }

/-- 第884条第1款一般保护制度覆盖青藏高原内雪山、冰川、冻土三类对象。 -/
@[legal_model]
def art884GeneralProtection :
    LegalModel (FactStatus → CryosphereObject → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 884 "1"
         quotation :=
           "国家建立健全青藏高原雪山冰川冻土保护制度，加强对雪山冰川冻土的监测预警和系统保护，对重要雪山冰川实施封禁保护，采取有效措施，严格控制人为扰动。" }
     methods := [.literal, .systematic]
     conclusion :=
       "青藏高原内雪山、冰川、冻土三类对象均纳入监测预警和系统保护；青藏高原外不适用本款。"
     scopeNote :=
       "仅判断一般保护制度的地域与对象范围；不决定监测预警频次、技术标准或具体保护措施。"
     externalFacts := ["是否位于青藏高原；对象是否属于雪山、冰川或冻土。"] },
   fun inPlateau _object => inPlateau⟩

/-- 第884条第1款封禁保护仅针对青藏高原内“重要雪山冰川”：雪山、冰川且经外部核定
为重要时成立；冻土不属于封禁保护对象，但仍适用一般监测预警和系统保护。 -/
@[legal_model]
def art884ClosureProtection :
    LegalModel (FactStatus → FactStatus → CryosphereObject → FactStatus) :=
  ⟨{ source :=
       { provision := .fromFamily family .current2026 884 "1"
         quotation :=
           "国家建立健全青藏高原雪山冰川冻土保护制度，加强对雪山冰川冻土的监测预警和系统保护，对重要雪山冰川实施封禁保护，采取有效措施，严格控制人为扰动。" }
     methods := [.literal, .systematic]
     conclusion :=
       "第884条第1款对“重要雪山冰川”实施封禁保护：地域限于青藏高原，对象限于雪山与冰川，并以外部核定的“重要”属性为必要；高原冻土不在封禁保护对象范围内，但不因此排除一般监测预警和系统保护。"
     scopeNote :=
       "仅判断封禁保护制度的对象与地域边界，不将“封禁保护”直接等同于对私人一切活动的绝对禁止；“严格控制人为扰动”为开放标准，具体封禁范围、措施和许可限制由外部规范核定。"
     externalFacts :=
       ["是否位于青藏高原；特定雪山、冰川是否属于“重要”；具体封禁保护范围与实施措施。"] },
   fun inPlateau important object =>
     match object with
     | .frozenSoil => .negated
     | .snowMountain => inPlateau.and important
     | .glacier => inPlateau.and important⟩

/-- 第884条第1款一般保护成立当且仅当位于青藏高原，覆盖全部三类对象。 -/
theorem art884_general_protection_iff
    (inPlateau : FactStatus) (object : CryosphereObject) :
    art884GeneralProtection.expected inPlateau object = .established ↔
      inPlateau = .established := by
  cases object <;> rfl

/-- 第884条第1款封禁保护成立，当且仅当位于青藏高原、经核定为重要，且对象为雪山
或冰川；冻土不满足对象要件。 -/
theorem art884_closure_protection_iff
    (inPlateau important : FactStatus) (object : CryosphereObject) :
    art884ClosureProtection.expected inPlateau important object = .established ↔
      inPlateau = .established ∧ important = .established ∧
        (object = .snowMountain ∨ object = .glacier) := by
  cases object <;> simp [art884ClosureProtection, FactStatus.and_eq_established_iff]

/-- 高原冻土不属于第884条第1款“重要雪山冰川”封禁保护对象，即使位于青藏高原
且被标为重要，封禁保护结果仍为否定。 -/
theorem art884_frozen_soil_not_closed (inPlateau important : FactStatus) :
    art884ClosureProtection.expected inPlateau important .frozenSoil = .negated := rfl

end CnLaw.Semantics.Ecology.EcologicalCode.KeyBasinsProtection
