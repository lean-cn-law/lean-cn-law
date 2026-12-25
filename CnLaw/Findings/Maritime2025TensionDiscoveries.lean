import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LawSource

/-!
# 《中华人民共和国海商法》（2025 年修订，2026-05-01 施行）两项典型规范张力的 Lean 4 形式化证明

本模块承接对全国 300 部现行法律 2,079 组同主体规范张力候选的全量去重筛查，聚焦第十四届全国人大常委会
第十八次会议于 2025 年 10 月 28 日修订通过、将于 **2026 年 5 月 1 日**施行的《中华人民共和国海商法》
（`cn_03_005`，中华人民共和国主席令第五十八号）中，既有 770 项复核总清单尚未收录的两项跨条文规范张力，
逐字绑定仓内固定官方语料（`corpus/national/cn_03_005/articles/`），在纯 Lean 4.36.0 内核中给出全称量化定理、
逻辑冗余证明、单布尔字段翻转回归、正常对照、多解释严格分域并列分析与修法对照补丁：

1. **海上保险合同解除规则（第 253 条第 1–2 款 × 第 254 条）**：
   1992 年《海商法》第 228 条曾明文写有“虽有本法第二百二十七条规定”确立优先顺位；2025 年修订删去该显式优位字样后，
   在海上货物运输与船舶航次保险中，形成“字面许可/禁止冲突”与“若作任意性解释则第 254 条被第 253 条第 1 款严格蕴涵而完全冗余”
   的双向两难，并证成即便按特别法强制优位，因第 254 条仅限“被保险人”，仍存在保险人可按约定解除而被保险人被单向禁止的不对称。
2. **托运人无过错法定赔偿义务与一般过错免责条款衔接（第 68、69、70、96 条 × 第 72 条第 1 款）**：
   2025 年修订第四章在保留第 68 条第 1 款、第 69 条、第 70 条第 1 款并新增第 96 条第 1 款（托运人单方变更权赔偿义务）的同时，
   第 72 条第 1 款仍未像《鹿特丹规则》第 30 条第 2 款那样增设“除本法另有规定外”的明文但书；在托运人及其受雇人、代理人均无过错
   但承运人受损的情形下，五项细分事由与第 72 条第 1 款全称免责直接碰撞。模块并列“全部特别严格责任优先”“第 72 条统一过错门槛”
   “《鹿特丹规则》区分读法”三派严格分域候选，证成三派两两分离，以及增补明文但书后的消解补丁。

全部证明严格遵守纯内核准则：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零顶层 `set_option maxRecDepth`、零自定义 `axiom`，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。全部结论作为新法施行前的待法学专家复核规范张力对照，
不替代人类法学定性。
-/

namespace CnLaw.Findings.Maritime2025TensionDiscoveries

open CnLaw.Interpretation
open CnLaw.LawSource

/-! ## 官方语料逐字法源绑定（`cn_03_005`，2026-05-01 施行） -/

def maritime2025Ref : CnLaw.Edition.Reference :=
  ⟨"cn_03_005", "2026-05-01"⟩

def maritimeArt68Para1Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 68) "1"
    "托运人托运货物，应当妥善包装，并向承运人保证货物装船时所提供货物的品名、标志、包数或者件数、重量或者体积的正确性；由于包装不当或者上述资料不正确，对承运人造成损失的，托运人应当承担赔偿责任。"

def maritimeArt69Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 69) "1"
    "托运人应当及时向港口、海关和其他主管机关办理货物运输所需要的各项手续，并将已办理各项手续的单证送交承运人；因办理各项手续不及时、不完备或者不正确，使承运人的利益受到损害的，托运人应当承担赔偿责任。"

def maritimeArt70Para1Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 70) "1"
    "托运人托运危险货物，应当按照有关海上危险货物运输的规定妥善包装，作出危险品标志和标签，并将货物正式名称和性质以及应当采取的预防危害措施、应急处置措施书面通知承运人；托运人未通知或者通知有误的，承运人可以在任何时间、任何地点根据情况需要将货物卸下、销毁或者消除危险性，而不承担赔偿责任。托运人对承运人因运输此类货物所受到的损害，应当承担赔偿责任。"

def maritimeArt72Para1Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 72) "1"
    "托运人对承运人、实际承运人所遭受的损失或者船舶所遭受的损坏，不承担赔偿责任；但是，此种损失或者损坏是由于托运人或者托运人的受雇人、代理人的过错造成的除外。"

def maritimeArt96Para1Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 96) "1"
    "在承运人责任期间内，托运人可以书面通知承运人中止运输、返还货物、变更卸货港或者将货物交给其他收货人，但是应当赔偿承运人因此遭受的损失。"

def maritimeArt253Para1Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 253) "1"
    "除法律另有规定或者合同另有约定外，保险责任开始后，被保险人和保险人均不得解除合同。"

def maritimeArt253Para2Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 253) "2"
    "根据合同约定在保险责任开始后可以解除合同的，被保险人要求解除合同，保险人有权收取自保险责任开始之日起至合同解除之日止的保险费，剩余部分予以退还；保险人要求解除合同，应当将自合同解除之日起至保险期间届满之日止的保险费退还被保险人。"

def maritimeArt254Source : SourceText :=
  SourceText.inEdition maritime2025Ref (ArticleId.ordinary 254) "1"
    "海上货物运输和船舶的航次保险，保险责任开始后，被保险人不得要求解除合同。"

/-!
## 一、《海商法》（2025 修订）第 253 条第 1–2 款 × 第 254 条：
删除“虽有前条规定”优位条款后的字面冲突、任意性冗余两难与单向主体不对称
-/

/-- 海上保险合同险种分类（聚焦第 254 条列举范围）。 -/
inductive MarinePolicyKind where
  | cargo      -- 海上货物运输保险
  | voyageHull -- 船舶的航次保险
  | timeHull   -- 船舶定期保险
  | other      -- 其他海上保险
  deriving DecidableEq, Repr

/-- 主张解除海上保险合同的当事人角色。 -/
inductive MarineInsParty where
  | insured -- 被保险人
  | insurer -- 保险人
  deriving DecidableEq, Repr

/-- 海上保险合同解除场景快照（事实与约定由外部输入，不预设裁量结果）。 -/
structure MarineInsCancelCase where
  kind : MarinePolicyKind
  party : MarineInsParty
  liabilityStarted : Bool          -- 保险责任是否已开始
  statutoryTerminationGround : Bool -- 是否具备法律另有规定的解除事由
  contractAllowsCancel : Bool       -- 合同是否约定保险责任开始后该方可以解除合同
  deriving DecidableEq, Repr

/-- 第 254 条所覆盖的险种范围：海上货物运输保险或船舶航次保险。 -/
def MarinePolicyKind.isArt254Covered : MarinePolicyKind → Bool
  | .cargo => true
  | .voyageHull => true
  | .timeHull => false
  | .other => false

/-- 第 253 条第 1 款字面禁止解除条件：保险责任开始后，既无法律另有规定又无合同另有约定，则双方均不得解除。 -/
def art253Para1ForbidsCancel (c : MarineInsCancelCase) : Prop :=
  c.liabilityStarted = true ∧ c.statutoryTerminationGround = false ∧ c.contractAllowsCancel = false

/-- 第 253 条第 2 款字面许可解除条件：保险责任开始后，合同约定可以解除合同的，该方可以要求解除。 -/
def art253Para2PermitsContractCancel (c : MarineInsCancelCase) : Prop :=
  c.liabilityStarted = true ∧ c.contractAllowsCancel = true

/-- 第 254 条字面强制禁止解除条件（无“合同另有约定除外”但书，亦已删去 1992 年第 228 条“虽有前条规定”）：
海上货物运输和船舶航次保险，保险责任开始后，被保险人一律不得要求解除合同。 -/
def art254LiteralForbidsCancel (c : MarineInsCancelCase) : Prop :=
  c.kind.isArt254Covered = true ∧ c.liabilityStarted = true ∧ c.party = .insured

/-- 假若把第 254 条解释为任意性规范（允许被第 253 条第 1 款“法律另有规定或合同另有约定”排除）时的禁止条件。 -/
def art254DispositiveForbidsCancel (c : MarineInsCancelCase) : Prop :=
  art254LiteralForbidsCancel c ∧ c.statutoryTerminationGround = false ∧ c.contractAllowsCancel = false

/-- 强制优位读法（恢复第 254 条特别法强行效力）下，该方是否被允许解除合同。 -/
def marineCancelAllowedMandatory (c : MarineInsCancelCase) : Bool :=
  if !c.liabilityStarted then
    true
  else if c.kind.isArt254Covered && c.party == .insured then
    false
  else
    c.statutoryTerminationGround || c.contractAllowsCancel

/-- 任意性让位读法（第 254 条受第 253 条“法律另有规定或合同另有约定”约束）下，该方是否被允许解除合同。 -/
def marineCancelAllowedDispositive (c : MarineInsCancelCase) : Bool :=
  if !c.liabilityStarted then
    true
  else
    c.statutoryTerminationGround || c.contractAllowsCancel

/-- 1. 字面许可/禁止冲突定理：在海上货物运输保险或船舶航次保险中，保险责任开始后且保单约定被保险人可以解除合同时，
第 253 条第 2 款字面许可解除与第 254 条字面绝对禁止同时成立（分别给出货险与航次船险显式见证）。 -/
theorem maritime2025_art253_art254_literal_clash :
    (∃ c : MarineInsCancelCase, c.kind = .cargo ∧
      art253Para2PermitsContractCancel c ∧ art254LiteralForbidsCancel c) ∧
    (∃ c : MarineInsCancelCase, c.kind = .voyageHull ∧
      art253Para2PermitsContractCancel c ∧ art254LiteralForbidsCancel c) := by
  refine ⟨⟨⟨.cargo, .insured, true, false, true⟩, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩,
          ⟨⟨.voyageHull, .insured, true, false, true⟩, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl⟩⟩⟩

/-- 2. 任意性弱化即完全冗余定理：若为避免与第 253 条第 2 款碰撞而将第 254 条解释为可由“合同另有约定”排除，
则对任意情形 `c`，第 254 条的禁止范围完全落入第 253 条第 1 款的一般禁止范围之内（`art254DispositiveForbidsCancel c → art253Para1ForbidsCancel c`），
第 254 条不产生任何独立规范增量。 -/
theorem maritime2025_art254_subordinate_is_strictly_redundant (c : MarineInsCancelCase) :
    art254DispositiveForbidsCancel c → art253Para1ForbidsCancel c := by
  intro ⟨⟨_, hStart, _⟩, hNoStat, hNoContract⟩
  exact ⟨hStart, hNoStat, hNoContract⟩

/-- 3. 主体单向不对称定理：即便按特别法强制优位解释使第 254 条压倒第 253 条第 2 款，
由于第 254 条仅限定“被保险人”（不同于《保险法》第 50 条禁止双方当事人），
同一保单约定解除条款在保险责任开始后仅翻转当事人角色时：被保险人被禁止解除，保险人却仍可依第 253 条第 2 款解除。 -/
theorem maritime2025_art254_mandatory_asymmetry_insurer_vs_insured
    (k : MarinePolicyKind) (hk : k.isArt254Covered = true) :
    let cInsured : MarineInsCancelCase := ⟨k, .insured, true, false, true⟩
    let cInsurer : MarineInsCancelCase := { cInsured with party := .insurer }
    marineCancelAllowedMandatory cInsured = false ∧
    marineCancelAllowedMandatory cInsurer = true := by
  cases k <;> simp_all [MarinePolicyKind.isArt254Covered, marineCancelAllowedMandatory]

/-- 4. 正常无冲突对照：保险责任开始前，或属于船舶定期保险/其他险种时，第 254 条均不触发禁止，两种读法完全一致。 -/
theorem maritime2025_art253_art254_pre_liability_and_timeHull_controls
    (c : MarineInsCancelCase)
    (hOutside : c.liabilityStarted = false ∨ c.kind = .timeHull ∨ c.kind = .other) :
    ¬ art254LiteralForbidsCancel c ∧
    marineCancelAllowedMandatory c = marineCancelAllowedDispositive c := by
  rcases hOutside with hPre | hTime | hOther
  · constructor
    · intro h; simp [art254LiteralForbidsCancel, hPre] at h
    · simp [marineCancelAllowedMandatory, marineCancelAllowedDispositive, hPre]
  · constructor
    · intro h; simp [art254LiteralForbidsCancel, MarinePolicyKind.isArt254Covered, hTime] at h
    · simp [marineCancelAllowedMandatory, marineCancelAllowedDispositive, hTime, MarinePolicyKind.isArt254Covered]
  · constructor
    · intro h; simp [art254LiteralForbidsCancel, MarinePolicyKind.isArt254Covered, hOther] at h
    · simp [marineCancelAllowedMandatory, marineCancelAllowedDispositive, hOther, MarinePolicyKind.isArt254Covered]

/-- 严格分域（仅限第 254 条涵盖险种、保险责任开始后、被保险人提出且无法定解除事由的情形）的多解释候选。 -/
def art254DisputedDomain (c : MarineInsCancelCase) : Prop :=
  c.kind.isArt254Covered = true ∧ c.liabilityStarted = true ∧
  c.party = .insured ∧ c.statutoryTerminationGround = false

def maritimeArt254MandatoryCand : Candidate MarineInsCancelCase :=
  { id := "maritime2025-art254-mandatory-lex-specialis"
    provisionId := "cn_03_005:253+254"
    methods := [.systematic, .historical, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "特别法强行优位读法：承继1992年第228条本旨，第254条优先排除第253条第2款被保险人约定解除权"
               effectiveDate := some 20260501
               scopeNote := "仅适用于海上货险及船舶航次保险责任开始后、被保险人提出且无法定解除事由的情形" }
    status := .admissibleOpen
    applies := art254DisputedDomain
    holds := fun c => marineCancelAllowedMandatory c = true }

def maritimeArt254DispositiveCand : Candidate MarineInsCancelCase :=
  { id := "maritime2025-art253-2-contract-overrides-art254"
    provisionId := "cn_03_005:253+254"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "2025年修订《海商法》第253条第2款字面读法（第254条已删去“虽有前条规定”）"
               effectiveDate := some 20260501
               scopeNote := "按2025年删去优先字样后的第253条第2款字面，保单明确约定时允许被保险人解除" }
    status := .admissibleOpen
    applies := art254DisputedDomain
    holds := fun c => marineCancelAllowedDispositive c = true }

/-- 5. 仅翻转 `contractAllowsCancel` 字段的回归检验：
无合同约定时（`false`），两派候选在 2026-05-01 均一致给出禁止解除结论（`ConclusionAt ... False`）；
仅将 `contractAllowsCancel` 翻转为 `true` 后，第 253 条第 2 款与第 254 条立即发生冲突，两派候选结论相反。 -/
theorem maritime2025_art253_art254_contract_toggle_regression :
    let cNoContract : MarineInsCancelCase := ⟨.cargo, .insured, true, false, false⟩
    let cWithContract : MarineInsCancelCase := { cNoContract with contractAllowsCancel := true }
    ConclusionAt [maritimeArt254MandatoryCand, maritimeArt254DispositiveCand] 20260501 cNoContract False ∧
    (¬ maritimeArt254MandatoryCand.holds cWithContract ∧ maritimeArt254DispositiveCand.holds cWithContract) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨maritimeArt254MandatoryCand, by simp, ⟨rfl, by decide, ⟨rfl, rfl, rfl, rfl⟩⟩⟩, ?_⟩
    intro cand hMem _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simp [maritimeArt254MandatoryCand, marineCancelAllowedMandatory, MarinePolicyKind.isArt254Covered]
    · simp [maritimeArt254DispositiveCand, marineCancelAllowedDispositive]
  · simp [maritimeArt254MandatoryCand, marineCancelAllowedMandatory, MarinePolicyKind.isArt254Covered]
  · simp [maritimeArt254DispositiveCand, marineCancelAllowedDispositive]

/-- 6. 精确分歧边界定理：在 `art254DisputedDomain` 域内，两派读法结论相反当且仅当保单约定了被保险人解除权。 -/
theorem maritime2025_art253_art254_interpretations_disagree_exact :
    DisagreeOn art254DisputedDomain
      maritimeArt254MandatoryCand.holds maritimeArt254DispositiveCand.holds ∧
    (∀ c : MarineInsCancelCase, art254DisputedDomain c →
      ((maritimeArt254MandatoryCand.holds c ↔ maritimeArt254DispositiveCand.holds c) ↔
        c.contractAllowsCancel = false)) := by
  refine ⟨⟨⟨.cargo, .insured, true, false, true⟩, ⟨rfl, rfl, rfl, rfl⟩, Or.inr ⟨?_, ?_⟩⟩, ?_⟩
  · simp [maritimeArt254DispositiveCand, marineCancelAllowedDispositive]
  · simp [maritimeArt254MandatoryCand, marineCancelAllowedMandatory, MarinePolicyKind.isArt254Covered]
  · intro ⟨k, p, s, st, ct⟩ ⟨hk, hs, hp, hst⟩
    cases k <;> cases p <;> cases s <;> cases st <;> cases ct <;>
      simp_all [MarinePolicyKind.isArt254Covered, maritimeArt254MandatoryCand, maritimeArt254DispositiveCand,
        marineCancelAllowedMandatory, marineCancelAllowedDispositive]

/-- 修法对照补丁：在第 253 条第 2 款补充“除本法第二百五十四条规定外”或在第 254 条恢复 1992 年“虽有前条规定”。 -/
def art253Para2PatchedPermits (c : MarineInsCancelCase) : Prop :=
  art253Para2PermitsContractCancel c ∧ ¬ (c.kind.isArt254Covered = true ∧ c.party = .insured)

/-- 7. 补丁一致性与非冗余性双证定理：恢复显式优先但书后，
(a) 对任意情形 `c`，修补后的第 253 条第 2 款与第 254 条永不冲突；
(b) 第 254 条恢复独立规范增量（存在被第 254 条禁止但第 253 条第 1 款原本不禁止的合同约定情形）。 -/
theorem maritime2025_restored_1992_precedence_patch_consistent_and_nonredundant :
    (∀ c : MarineInsCancelCase, ¬ (art253Para2PatchedPermits c ∧ art254LiteralForbidsCancel c)) ∧
    (∃ c : MarineInsCancelCase, art254LiteralForbidsCancel c ∧ ¬ art253Para1ForbidsCancel c) := by
  refine ⟨?_, ?_⟩
  · intro c ⟨⟨_, hExcl⟩, ⟨hk, _, hp⟩⟩
    exact hExcl ⟨hk, hp⟩
  · refine ⟨⟨.cargo, .insured, true, false, true⟩, ⟨rfl, rfl, rfl⟩, ?_⟩
    intro h
    exact Bool.noConfusion h.2.2

/-!
## 二、《海商法》（2025 修订）第 68、69、70、96 条 × 第 72 条第 1 款：
托运人四条无过错赔偿义务与无但书一般过错免责条款的归责碰撞及三派解释分离
-/

/-- 第四章托运人特定法定赔偿义务事由（细分 2025 年修订四条五项）。 -/
inductive ShipperLossGround where
  | art68ImproperPackaging     -- 第68条第1款：包装不当致承运人损失
  | art68InaccurateParticulars -- 第68条第1款：品名/标志/件数/重量/体积资料不正确致承运人损失
  | art69DefectiveFormalities  -- 第69条：办理港口/海关/主管机关手续不及时、不完备或不正确致损
  | art70DangerousGoods        -- 第70条第1款：危险货物致承运人损害
  | art96UnilateralModification -- 2025新增第96条第1款：托运人书面通知中止运输/返还/变更卸货港或收货人致损
  | none                       -- 无上述特定事由
  deriving DecidableEq, Repr

/-- 托运人对承运人损失归责场景快照。 -/
structure ShipperLiabilityCase where
  ground : ShipperLossGround
  carrierSufferedLoss : Bool  -- 承运人或实际承运人是否实际遭受损失
  shipperOrAgentFault : Bool  -- 托运人或其受雇人、代理人是否具有过错
  deriving DecidableEq, Repr

/-- 分条字面归责规则（第 68 条第 1 款、第 69 条、第 70 条第 1 款、第 96 条第 1 款均未以过错为字面要件）。 -/
def artSpecificLiteralLiable (c : ShipperLiabilityCase) : Prop :=
  c.carrierSufferedLoss = true ∧ c.ground ≠ .none

/-- 第 72 条第 1 款字面免责规则（未设“除本法另有规定外”但书，仅排除有过错情形）。 -/
def art72LiteralExempt (c : ShipperLiabilityCase) : Prop :=
  c.carrierSufferedLoss = true ∧ c.shipperOrAgentFault = false

/-- 读法 A（特别法严格责任优先）：第 68、69、70、96 条均构成第 72 条第 1 款的默示特别严格责任例外。 -/
def shipperLiableAllSpecialStrict (c : ShipperLiabilityCase) : Bool :=
  c.carrierSufferedLoss && (c.ground != .none || c.shipperOrAgentFault)

/-- 读法 B（第 72 条统一过错门槛）：第 72 条第 1 款作为整章归责底线，无过错则一律不承担赔偿责任。 -/
def shipperLiableUnifiedFault (c : ShipperLiabilityCase) : Bool :=
  c.carrierSufferedLoss && c.shipperOrAgentFault

/-- 读法 C（对照《鹿特丹规则》第 30 条第 2 款区分读法）：
仅第 68 条货物资料准确性保证、第 70 条危险货物与第 96 条单方变更法定补偿采无过错严格责任，
第 68 条包装不当与第 69 条单证手续义务归入第 72 条第 1 款过错归责。 -/
def shipperLiableRotterdamHybrid (c : ShipperLiabilityCase) : Bool :=
  if !c.carrierSufferedLoss then
    false
  else if c.shipperOrAgentFault then
    true
  else
    match c.ground with
    | .art68InaccurateParticulars | .art70DangerousGoods | .art96UnilateralModification => true
    | .art68ImproperPackaging | .art69DefectiveFormalities | .none => false

/-- 8. 五项细分事由全量字面矛盾定理：
对第 68 条包装不当、第 68 条资料不准、第 69 条单证手续瑕疵、第 70 条危险货物及 2025 新增第 96 条单方变更
全部五项法定赔偿事由，只要承运人受损且托运人及其受雇人、代理人均无过错，分条字面应当赔偿与第 72 条第 1 款字面免责必然同时成立。 -/
theorem maritime2025_shipper_strict_vs_art72_literal_contradiction_all_five_grounds
    (g : ShipperLossGround) (hg : g ≠ .none) :
    let c : ShipperLiabilityCase := ⟨g, true, false⟩
    artSpecificLiteralLiable c ∧ art72LiteralExempt c := by
  exact ⟨⟨rfl, hg⟩, ⟨rfl, rfl⟩⟩

/-- 9. 正常无冲突对照（一）：当托运人或其受雇人、代理人存在过错且承运人受损时，
第 72 条第 1 款不予免责，且三派海商法读法全部一致判定托运人应当承担赔偿责任。 -/
theorem maritime2025_shipper_fault_present_all_readings_agree_control
    (c : ShipperLiabilityCase)
    (hLoss : c.carrierSufferedLoss = true)
    (hFault : c.shipperOrAgentFault = true) :
    ¬ art72LiteralExempt c ∧
    shipperLiableAllSpecialStrict c = true ∧
    shipperLiableUnifiedFault c = true ∧
    shipperLiableRotterdamHybrid c = true := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; simp [art72LiteralExempt, hFault] at h
  · simp [shipperLiableAllSpecialStrict, hLoss, hFault]
  · simp [shipperLiableUnifiedFault, hLoss, hFault]
  · simp [shipperLiableRotterdamHybrid, hLoss, hFault]

/-- 10. 正常无冲突对照（二）：承运人未遭受损失时，三派读法一致判定不承担赔偿责任。 -/
theorem maritime2025_shipper_no_loss_or_no_ground_agree_control
    (c : ShipperLiabilityCase)
    (hNoLoss : c.carrierSufferedLoss = false) :
    shipperLiableAllSpecialStrict c = false ∧
    shipperLiableUnifiedFault c = false ∧
    shipperLiableRotterdamHybrid c = false := by
  simp [shipperLiableAllSpecialStrict, shipperLiableUnifiedFault, shipperLiableRotterdamHybrid, hNoLoss]

/-- 严格分域（仅限存在特定法定事由且承运人受损的情形）的三派解释候选与有过错无争议权威分支。 -/
def shipperNoFaultDisputedDomain (c : ShipperLiabilityCase) : Prop :=
  c.carrierSufferedLoss = true ∧ c.ground ≠ .none ∧ c.shipperOrAgentFault = false

def shipperFaultAgreedCand : Candidate ShipperLiabilityCase :=
  { id := "maritime2025-shipper-fault-present-statutory-consensus"
    provisionId := "cn_03_005:68+69+70+72(1)+96(1)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "2025年修订《海商法》第72条第1款但书（托运人及其受雇人、代理人有过错不免责）"
               effectiveDate := some 20260501
               scopeNote := "仅适用于承运人受损且托运人一方存在过错（shipperOrAgentFault = true）的无争议情形" }
    status := .activeAuthoritative
    applies := fun c => c.carrierSufferedLoss = true ∧ c.shipperOrAgentFault = true
    holds := fun _ => True }

def shipperAllSpecialStrictCand : Candidate ShipperLiabilityCase :=
  { id := "maritime2025-shipper-special-strict-overrides-art72"
    provisionId := "cn_03_005:68+69+70+72(1)+96(1)"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "特别法优先读法：第68、69、70、96条构成第72条第1款一般过错免责的默示特别严格责任例外"
               effectiveDate := some 20260501
               scopeNote := "仅适用于无过错且存在四条特定事由的争议域" }
    status := .admissibleOpen
    applies := shipperNoFaultDisputedDomain
    holds := fun c => shipperLiableAllSpecialStrict c = true }

def shipperUnifiedFaultCand : Candidate ShipperLiabilityCase :=
  { id := "maritime2025-shipper-art72-unified-fault-threshold"
    provisionId := "cn_03_005:68+69+70+72(1)+96(1)"
    methods := [.literal, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "统一过错门槛读法：第72条第1款无但书免责统摄整章托运人赔偿责任"
               effectiveDate := some 20260501
               scopeNote := "仅适用于无过错且存在四条特定事由的争议域；对第96条第1款合法无过错变更权赔偿义务产生直接张力" }
    status := .admissibleOpen
    applies := shipperNoFaultDisputedDomain
    holds := fun c => shipperLiableUnifiedFault c = true }

def shipperRotterdamHybridCand : Candidate ShipperLiabilityCase :=
  { id := "maritime2025-shipper-rotterdam-art30-2-hybrid-split"
    provisionId := "cn_03_005:68+69+70+72(1)+96(1)"
    methods := [.systematic, .purposive, .custom "比较法参照《鹿特丹规则》第30条第2款"]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "比较法区分读法：资料准确(第68条)、危险货(第70条)与单方变更补偿(第96条)采严格责任，包装与单证手续(第68/69条)采过错责任"
               effectiveDate := some 20260501
               scopeNote := "仅适用于无过错且存在四条特定事由的争议域" }
    status := .admissibleOpen
    applies := shipperNoFaultDisputedDomain
    holds := fun c => shipperLiableRotterdamHybrid c = true }

/-- 11. 针对 2025 新增第 96 条第 1 款的仅翻转 `shipperOrAgentFault` 回归证明：
- `shipperOrAgentFault = false` 时：落入无过错争议域，字面规则矛盾且“特别严格责任”与“统一过错门槛”结论相反；
- 仅翻转 `shipperOrAgentFault := true` 后：三派争议候选均退出适用域，有过错法定共识分支唯一适用，
  在 2026-05-01 给出唯一应当赔偿结论（`ConclusionAt ... True`）。 -/
theorem maritime2025_shipper_fault_toggle_regression :
    let cNoFault : ShipperLiabilityCase := ⟨.art96UnilateralModification, true, false⟩
    let cWithFault : ShipperLiabilityCase := { cNoFault with shipperOrAgentFault := true }
    (artSpecificLiteralLiable cNoFault ∧ art72LiteralExempt cNoFault ∧
      shipperAllSpecialStrictCand.holds cNoFault ∧ ¬ shipperUnifiedFaultCand.holds cNoFault) ∧
    (¬ shipperAllSpecialStrictCand.applies cWithFault ∧
      ¬ shipperUnifiedFaultCand.applies cWithFault ∧
      ¬ shipperRotterdamHybridCand.applies cWithFault ∧
      ConclusionAt
        [shipperFaultAgreedCand, shipperAllSpecialStrictCand, shipperUnifiedFaultCand, shipperRotterdamHybridCand]
        20260501 cWithFault True) := by
  dsimp only
  refine ⟨⟨⟨rfl, by decide⟩, ⟨rfl, rfl⟩, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · simp [shipperAllSpecialStrictCand, shipperLiableAllSpecialStrict]
  · simp [shipperUnifiedFaultCand, shipperLiableUnifiedFault]
  · intro h; exact Bool.noConfusion h.2.2
  · intro h; exact Bool.noConfusion h.2.2
  · intro h; exact Bool.noConfusion h.2.2
  · refine ⟨⟨shipperFaultAgreedCand, by simp, ⟨rfl, by decide, ⟨rfl, rfl⟩⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl | rfl | rfl
    · exact ⟨fun _ => trivial, fun _ => trivial⟩
    · exact False.elim (Bool.noConfusion hElig.2.2.2.2)
    · exact False.elim (Bool.noConfusion hElig.2.2.2.2)
    · exact False.elim (Bool.noConfusion hElig.2.2.2.2)

/-- 12. 三派海商法解释两两实质分离定理：
在无过错争议域（`shipperNoFaultDisputedDomain`）上，“全部特别严格责任”“统一过错门槛”“《鹿特丹规则》区分读法”
两两之间均存在具体法定事由见证使其判决结果相反。 -/
theorem maritime2025_three_doctrinal_readings_pairwise_disagree :
    DisagreeOn shipperNoFaultDisputedDomain
      shipperAllSpecialStrictCand.holds shipperUnifiedFaultCand.holds ∧
    DisagreeOn shipperNoFaultDisputedDomain
      shipperAllSpecialStrictCand.holds shipperRotterdamHybridCand.holds ∧
    DisagreeOn shipperNoFaultDisputedDomain
      shipperRotterdamHybridCand.holds shipperUnifiedFaultCand.holds := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨⟨.art96UnilateralModification, true, false⟩, ⟨rfl, by decide, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [shipperAllSpecialStrictCand, shipperLiableAllSpecialStrict]
    · simp [shipperUnifiedFaultCand, shipperLiableUnifiedFault]
  · refine ⟨⟨.art69DefectiveFormalities, true, false⟩, ⟨rfl, by decide, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [shipperAllSpecialStrictCand, shipperLiableAllSpecialStrict]
    · simp [shipperRotterdamHybridCand, shipperLiableRotterdamHybrid]
  · refine ⟨⟨.art70DangerousGoods, true, false⟩, ⟨rfl, by decide, rfl⟩, Or.inl ⟨?_, ?_⟩⟩
    · simp [shipperRotterdamHybridCand, shipperLiableRotterdamHybrid]
    · simp [shipperUnifiedFaultCand, shipperLiableUnifiedFault]

/-- 修法对照补丁：在第 72 条第 1 款句首增设类似《鹿特丹规则》第 30 条第 2 款的明文但书
（“除本法第六十八条、第六十九条、第七十条、第九十六条另有规定外”）。 -/
def art72PatchedExempt (c : ShipperLiabilityCase) : Prop :=
  art72LiteralExempt c ∧ c.ground = .none

/-- 13. 增设明文但书消解冲突定理：对任意托运人赔偿场景，修补后的第 72 条第 1 款与分条严格赔偿规则永不矛盾。 -/
theorem maritime2025_art72_proviso_patch_eliminates_clash (c : ShipperLiabilityCase) :
    ¬ (artSpecificLiteralLiable c ∧ art72PatchedExempt c) := by
  intro ⟨⟨_, hNe⟩, ⟨_, hEq⟩⟩
  exact hNe hEq

/-- 14. 防单一分支夸大元定理（调用 `RobustPropertyOn`）：
在无过错争议域内，由于三派现行可接受解释存在实质分歧，“一律免责”与“一律严格赔偿”均不构成跨解释稳健结论。 -/
theorem maritime2025_shipper_literal_exemption_not_robust :
    let cands := [shipperAllSpecialStrictCand, shipperUnifiedFaultCand, shipperRotterdamHybridCand]
    (¬ RobustPropertyOn shipperNoFaultDisputedDomain cands
        (fun R => ∀ c, shipperNoFaultDisputedDomain c → ¬ R c)) ∧
    (¬ RobustPropertyOn shipperNoFaultDisputedDomain cands
        (fun R => ∀ c, shipperNoFaultDisputedDomain c → R c)) := by
  dsimp only
  constructor
  · intro ⟨_, hAll⟩
    have hStrict := hAll shipperAllSpecialStrictCand (by simp) rfl (fun _ h => h)
    exact hStrict ⟨.art70DangerousGoods, true, false⟩ ⟨rfl, by decide, rfl⟩
      (by simp [shipperAllSpecialStrictCand, shipperLiableAllSpecialStrict])
  · intro ⟨_, hAll⟩
    have hFault := hAll shipperUnifiedFaultCand (by simp) rfl (fun _ h => h)
    have hVal := hFault ⟨.art69DefectiveFormalities, true, false⟩ ⟨rfl, by decide, rfl⟩
    simp [shipperUnifiedFaultCand, shipperLiableUnifiedFault] at hVal

end CnLaw.Findings.Maritime2025TensionDiscoveries
