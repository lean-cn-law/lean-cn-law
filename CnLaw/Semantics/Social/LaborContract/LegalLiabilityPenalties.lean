import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.Organization

/-!
# CnLaw.Semantics.LaborContractLiability — 《中华人民共和国劳动合同法》第七章法律责任罚则体系、跨位阶冲突与 2025《劳动争议解释（二）》用工主体责任核验

基于国家法律法规数据库现行逐字文本（2012 年修正、2013 年 7 月 1 日起施行，`corpus/labor_contract_law.md` 第 425–482 行），
并联动核对以下现行有效配套法律、行政法规、部门规章、司法解释及历史文本：
- **2007 年原《中华人民共和国劳动合同法》**（2008-01-01 施行；第 92 条原文本适用至 2013-06-30，第 84、85、91、93、94 条自 2008-01-01 施行至今未修改，`corpus/labor_contract_law_2007.md` 第 455 行）；
- **国务院令第 535 号《中华人民共和国劳动合同法实施条例》**（2008-09-18 施行至今未修订，`corpus/labor_contract_law_impl.md` 第 149–156 行）第 8、33、35 条；
- **人社部令第 19 号《劳务派遣行政许可实施办法》**（2013-07-01 施行）第 32 条与**人社部令第 22 号《劳务派遣暂行规定》**（2014-03-01 施行，`corpus/labor_dispatch_interim_rules.md` 第 125–143 行）第 20、22、24、28 条；
- **《中华人民共和国居民身份证法》**（2003-06-28 通过、**2004-01-01 施行**，2011 年修正自 2012-01-01 施行，第 16 条第（三）项逐字未改，对应《劳动合同法》第 84 条第 1 款扣押居民身份证转致罚则）；
- **国务院令第 423 号《劳动保障监察条例》**（2004-12-01 施行）第 26 条及《劳动法》（2018 修正）第 44、91 条（与《劳动合同法》第 85 条加付赔偿金范围对照）；
- **最高人民法院《关于审理劳动争议案件适用法律问题的解释（一）》**（法释〔2020〕26 号，2021-01-01 施行，`corpus/labor_dispute_interp1.md`）第 1 条第（八）项、第 27、28、29、30、32 条；
- **最高人民法院《关于审理劳动争议案件适用法律问题的解释（二）》**（法释〔2025〕12 号，2025-09-01 施行，`corpus/labor_dispute_interp2.md`）第 1、2、3、21 条。

## 核心核验范围与四组结构性结论

1. **劳务派遣违规按人罚款跨位阶正面冲突（`crossStatuteMismatch`，第 92 条第 2 款 × 2008《实施条例》第 35 条 × 2014《暂行规定》第 20、24 条）**：
   - 在 `[20080918, 20130701)` 期间，2008《实施条例》第 35 条（针对用工单位）与 2007 原《劳动合同法》第 92 条（针对劳务派遣单位，吊销对象为工商部门颁发的营业执照）的触发前提（“情节严重的”）与按人幅度（`1,000–5,000 元/人`）完全同步；
   - 2012 修法自 `2013-07-01` 起将第 92 条第 2 款主体扩及用工单位，将触发前提改为“责令限期改正；逾期不改正的”，将按人罚款提至 `5,000–10,000 元/人`，并将劳务派遣单位法定吊销对象改由劳动行政部门吊销“劳务派遣业务经营许可证”（2013《劳务派遣行政许可实施办法》第 32 条、2014《暂行规定》第 20、24 条同步转致）；但 2008《实施条例》第 35 条至今未修订，自 `2013-07-01` 起即形成“幅度仅在单点 `5,000n` 元相切 + 程序触发要件双向抵触”的跨位阶冲突；
   - *特别排除*：《暂行规定》第 22 条对违反第 3 条第 3 款辅助性岗位民主协商公示程序的用工单位仅设“责令改正，给予警告”及损害赔偿，不适用第 92 条第 2 款按人罚款；《暂行规定》第 28 条两年用工比例过渡期（至 2016-02-29）属历史过渡特别规则，由外部前置程序筛除。
2. **第 84 条扣押居民身份证转致《居民身份证法》第 16 条第（三）项 vs 第 84 条第 2、3 款扣押财物/档案的跨法轻重倒挂（`legislativeDefect` / `crossStatuteMismatch`）与《实施条例》第 33 条对比**：
   - 第 84 条第 2、3 款对以担保名义收取财物或劳动者依法解除/终止后扣押档案/其他物品，无“逾期不改”缓冲期，直接按每人 `500–2,000 元` 必罚（且第 2 款显式载明损害赔偿条款）；
   - 第 84 条第 1 款扣押居民身份证等证件由劳动行政部门责令限期退还并转致有关法律处罚（且第 1 款原文未单列民事损害赔偿句）；对居民身份证，转致自 `2004-01-01` 起施行且 2011 修法逐字未改的《居民身份证法》第 16 条第（三）项（公安机关警告、没收违法所得并处 `200 元以下` 罚款；另注：对学历证/职业资格证等非身份证件，国家法律层面尚无行政罚款幅度，居住证则转致 2015《居住证暂行条例》第 18 条第（三）项同样为 `200 元以下`）；
   - 通过 `CnLaw.Interpretation.RobustPropertyOn` 与 `ConclusionAt` 绑定求值器本身，并列“按次单笔封顶 `200 元`”与“按受害人数逐件累计 `200n 元`”两种候选口径，证成自 `2008-01-01` 起（涵盖 `[2008-01-01, 2011-12-31]` 与 2012 年后全时期）对任意人数 `n ≥ 1`，扣押法定居民身份证的最高罚款恒满足 `2 * idMax < depositMin`（不足扣押普通档案最低罚的一半）；
   - 对比《实施条例》第 33 条（自 `2008-09-18` 起施行，违反建立职工名册规定含《实施条例》第 8 条记载不全情形）：具备三值逾期前置门禁，且为不随人数变化的固定区间 `[2,000 元, 20,000 元]`。
3. **第 85 条 50%–100% 加付赔偿金行政前置与期限届满双重门禁、部分清偿基数解释分歧（`interpretiveGap`）与 2004《劳动保障监察条例》第 26 条演进**：
   - 覆盖自 `2008-01-01` 起施行的全部四类欠付情形（守卫最低工资差额 `paidW < minW` 与超额错账 `due < paid`），严格区分“未发出责令限期支付通知”、“责令期限尚未届满（不得提前触发加付赔偿金）”、“期限内足额清偿免加付”与“逾期未足额清偿触发加付”；
   - 遵循反隐藏冲突原则，对期限内仅部分支付（`0 < paid < due`）时法条“按应付金额”的文义张力，并列“未付余欠基数读法（`due - paid`）”与“原应付总额字面读法（`due`）”，证成两读法在零支付时一致、在部分支付时精确分歧（`DisagreeOn`）；
   - 精确对比自 `2008-01-01` 起同时生效后的《劳动合同法》第 85 条与 2004《劳动保障监察条例》第 26 条：严格区分**实质范围扩张**（合同“终止”经济补偿、以及非“克扣/无故拖欠工资报酬”之广义“劳动报酬”未及时足额支付）与**独立列项显性化**（加班费虽未在第 26 条单列，但依《劳动法》第 44、91 条属“延长工作时间工资报酬”，实质与第 26 条第（一）项重叠）。
4. **第 91、93、94 条违规用工连带责任 ×《解释（一）》第 27–30、32 条 × 2025《解释（二）》第 1、2、21 条用工主体责任全链条**：
   - 全面采用 `CnLaw.Organization.FactStatus` 三值事实与显式 `.outsideScope` / `.pendingFact` 分流，杜绝未知事实坍缩为 `false` 或重载 `none`，且全部补齐 `2008-01-01` / `2021-01-01` / `2025-09-01` 施行日下界；
   - 第 91 条显式纳入《劳动合同法》第 69 条第 2 款非全日制双重用工及《解释（一）》第 32 条第 2 款停薪留职/下岗待岗人员特别除外、因果关系守卫与《解释（一）》第 27 条三路诉讼地位（并注记第 27 条第 1 款字面仅写“尚未解除”）；
   - 第 93 条还原“该单位或者其出资人”完整赔偿主体，针对分号后“；给劳动者造成损害的，应当承担赔偿责任”是否受前句“劳动者已经付出劳动的”限制的文义张力，并列两种候选读法并证成未付出劳动但已致损情形的 `DisagreeOn` 分歧，同时将《解释（一）》第 29 条严格限定于其明文列举的营业执照三类瑕疵；
   - 第 94 条补齐“发包的组织”要件，并将适用范围更广的《解释（一）》第 28 条（平等主体承包经营纠纷起诉即列共同当事人）独立建模；
   - 2025《解释（二）》第 1、2 条严格贴合原文（`招用的劳动者`、`劳动者请求确认`、`认定工伤后`、`等责任`），将《解释（一）》第 30 条共同当事人严格限定于第 2 条挂靠中已核实的“无照/吊销/过期用人单位借用他人营业执照经营”情形，并诚实表述第 1、2 条原文对直接劳动关系保持沉默（单凭第 1、2 条不自动确立直接劳动关系，亦不排除依实际用工管理如第 3 条另行独立确认）。

*范围说明*：本模块仅核验上述条文的行政罚款幅度、法定前置程序、加付赔偿金区间、连带责任与用工主体责任入口条件及跨法/跨解释关系；《行政处罚法》第 32、33 条从轻减轻或不予处罚情节、法定吊销营业执照/劳务派遣经营许可证之行政执行程序、实际损失数额认定、工伤认定实体标准、第 92 条第 2 款末句用工单位致损连带赔偿及个案时际适用规则由外部程序独立认定。
-/

namespace CnLaw.Semantics.LaborContractLiability

open CnLaw.Interpretation
open CnLaw.Organization

/-! ## 一、精确货币尺度、施行日期锚点与良定区间基础设施 -/

/-- `1 分 = 100 centiFen`（百分之一分，`10⁻⁴ 元`），使 `50%`、`100%` 在任意整“分”基数上均为精确整数。 -/
def fenToCentiFen (fen : Nat) : Nat := 100 * fen

/-- `1 元 = 100 分`。 -/
def oneYuanFen : Nat := 100

/-- 《中华人民共和国居民身份证法》（2003-06-28 通过）施行日（`2004-01-01`）；第 16 条第（三）项在 2011 年修正（2012-01-01 施行）中逐字未改。 -/
def residentIdLaw2003EffectiveDate : Nat := 20040101

/-- 2004 年《劳动保障监察条例》（国务院令第 423 号）施行日（`2004-12-01`）。 -/
def laborInspectionRegEffectiveDate : Nat := 20041201

/-- 2007 年原《劳动合同法》施行日（`2008-01-01`）；第 84、85、91、93、94 条自该日起持续有效未修订。 -/
def laborContractLaw2007EffectiveDate : Nat := 20080101

/-- 2008 年《劳动合同法实施条例》（国务院令第 535 号）施行日（`2008-09-18`），至今未修订。 -/
def laborContractImpl2008EffectiveDate : Nat := 20080918

/-- 2012 年修正《劳动合同法》施行日（`2013-07-01`）；第 92 条第 2 款及 2013《劳务派遣行政许可实施办法》同步施行。 -/
def laborContractLaw2012EffectiveDate : Nat := 20130701

/-- 2014 年《劳务派遣暂行规定》（人社部令第 22 号）施行日（`2014-03-01`）。 -/
def dispatchInterimRules2014EffectiveDate : Nat := 20140301

/-- 《劳动争议司法解释（一）》（法释〔2020〕26 号）施行日（`2021-01-01`）。 -/
def laborDisputeInterp1EffectiveDate : Nat := 20210101

/-- 《劳动争议司法解释（二）》（法释〔2025〕12 号）施行日（`2025-09-01`）。 -/
def laborDisputeInterp2EffectiveDate : Nat := 20250901

/-- 整“分”闭区间 `[loFen, hiFen]`。 -/
structure FenInterval where
  loFen : Nat
  hiFen : Nat
  deriving DecidableEq, Repr, Inhabited

/-- 区间良定（正下限且下限不超过上限）。 -/
def FenInterval.wellFormed (b : FenInterval) : Prop :=
  0 < b.loFen ∧ b.loFen ≤ b.hiFen

/-- 整“分”金额 `x` 落入闭区间 `[loFen, hiFen]`。 -/
def FenInterval.contains (b : FenInterval) (x : Nat) : Prop :=
  b.loFen ≤ x ∧ x ≤ b.hiFen

/-- 按受侵害劳动者人数 `n` 线性放大的闭区间；对 `unitLoFen = 0`、倒置区间 `unitHiFen < unitLoFen` 或 `workerCount = 0` 一律拒绝返回 `none`，确保所有返回区间均满足 `FenInterval.wellFormed`。 -/
def scalePerWorkerFen (unitLoFen unitHiFen workerCount : Nat) : Option FenInterval :=
  if unitLoFen == 0 || unitHiFen < unitLoFen || workerCount == 0 then
    none
  else
    some { loFen := unitLoFen * workerCount, hiFen := unitHiFen * workerCount }

/-- `scalePerWorkerFen` 拒绝域充要条件与输出良定守恒定理（封堵零下限或倒置单位区间构造绕过）。 -/
theorem scalePerWorkerFen_none_iff_and_wellFormed (uLo uHi n : Nat) :
    (scalePerWorkerFen uLo uHi n = none ↔ uLo = 0 ∨ uHi < uLo ∨ n = 0) ∧
    (∀ b, scalePerWorkerFen uLo uHi n = some b → b.wellFormed) := by
  unfold scalePerWorkerFen
  constructor
  · by_cases h1 : uLo = 0
    · simp [h1]
    · by_cases h2 : uHi < uLo
      · simp [h1, h2]
      · by_cases h3 : n = 0
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
  · intro b hb
    by_cases h1 : uLo = 0
    · simp [h1] at hb
    · by_cases h2 : uHi < uLo
      · simp [h2] at hb
      · by_cases h3 : n = 0
        · simp [h2, h3] at hb
        · simp [h1, h2, h3] at hb
          subst hb
          unfold FenInterval.wellFormed
          dsimp only
          have hLoPos : 0 < uLo := by omega
          have hNPos : 0 < n := by omega
          have hLe : uLo ≤ uHi := by omega
          exact ⟨Nat.mul_pos hLoPos hNPos, Nat.mul_le_mul_right n hLe⟩

/-- 整“分”基数 `baseFen` 上的精确比例区间（输出 `amountCentiFen` 以百分之一分计，`rateLo%` 至 `rateHi%`）。 -/
def proportionalOnFenHolds (baseFen amountCentiFen rateLoPct rateHiPct : Nat) : Prop :=
  rateLoPct * baseFen ≤ amountCentiFen ∧ amountCentiFen ≤ rateHiPct * baseFen

/-- 比例区间交叉相乘等价与非空性核验定理（任意正整“分”基数均存在正整数解，零空真）。 -/
theorem proportionalOnFen_iff_cross_mul_and_nonempty
    (baseFen amountCentiFen rateLo rateHi : Nat) (hRate : rateLo ≤ rateHi) :
    (proportionalOnFenHolds baseFen amountCentiFen rateLo rateHi ↔
      rateLo * fenToCentiFen baseFen ≤ 100 * amountCentiFen ∧
      100 * amountCentiFen ≤ rateHi * fenToCentiFen baseFen) ∧
    (0 < baseFen → 0 < rateLo →
      ∃ w, 0 < w ∧ proportionalOnFenHolds baseFen w rateLo rateHi) := by
  unfold proportionalOnFenHolds fenToCentiFen
  constructor
  · rw [Nat.mul_left_comm rateLo 100 baseFen, Nat.mul_left_comm rateHi 100 baseFen]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.mul_le_mul_left 100 h1, Nat.mul_le_mul_left 100 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨Nat.le_of_mul_le_mul_left h1 (by decide), Nat.le_of_mul_le_mul_left h2 (by decide)⟩
  · intro hBase hLoPos
    refine ⟨rateHi * baseFen, ?_, ?_⟩
    · have hHiPos : 0 < rateHi := by omega
      exact Nat.mul_pos hHiPos hBase
    · exact ⟨Nat.mul_le_mul_right baseFen hRate, Nat.le_refl _⟩

/-! ## 二、劳务派遣违规按人罚款跨位阶冲突（第 92 条第 2 款 × 2008《实施条例》第 35 条 × 2014《暂行规定》第 20、24 条） -/

/-- 劳务派遣违法主体类别。 -/
inductive DispatchViolatorRole where
  | dispatchAgency   -- 劳务派遣单位
  | hostEmployer     -- 用工单位
  deriving DecidableEq, Repr, Inhabited

/-- 劳务派遣单位法定并处吊销证照类型（严格区分 2007 原法工商吊销营业执照与 2012 修正法劳动行政部门吊销劳务派遣业务经营许可证）。 -/
inductive AgencyLicenseRevocation where
  | none
  | businessLicenseByAIC       -- 2007 原《劳动合同法》第 92 条：“并由工商行政管理部门吊销营业执照”
  | dispatchPermitByLaborAdmin -- 2012 修正《劳动合同法》第 92 条第 2 款 & 2013 许可办法第 32 条：“对劳务派遣单位，吊销其劳务派遣业务经营许可证”
  deriving DecidableEq, Repr, Inhabited

/--
劳务派遣按人罚款行政处罚核验结果：
显式分离 `.outsideScope`（未施行、主体不符、人数为 0，或属《暂行规定》第 22 条辅助性岗位程序瑕疵/第 28 条过渡期等特别规则）与 `.pendingFact`（触发事实待核实）；
未经许可擅自经营见 `LaborDispatchFine`。
-/
inductive DispatchAdminSanction where
  | outsideScope
  | pendingFact
  | orderRectificationOnly
  | mandatoryPerWorkerFine (band : FenInterval) (agencyRevocation : AgencyLicenseRevocation)
  deriving DecidableEq, Repr, Inhabited

/--
**2008《劳动合同法实施条例》第 35 条（国务院令第 535 号，2008-09-18 施行至今未修订）字面核验**：
- 适用主体：用工单位（`hostEmployer`）；
- 触发条件：责令改正；**情节严重的**（`isSerious = .established`），以每人 `1,000 元以上 5,000 元以下` 处以罚款（不要求先“逾期不改正”）。
-/
def evalImplArt35Literal
    (queryDate : Nat)
    (role : DispatchViolatorRole)
    (workerCount : Nat)
    (isSerious : FactStatus) : DispatchAdminSanction :=
  if queryDate < laborContractImpl2008EffectiveDate || role != .hostEmployer || workerCount == 0 then
    .outsideScope
  else
    match isSerious with
    | .undetermined => .pendingFact
    | .negated => .orderRectificationOnly
    | .established =>
        .mandatoryPerWorkerFine
          { loFen := 1000 * oneYuanFen * workerCount
            hiFen := 5000 * oneYuanFen * workerCount }
          .none

/--
**2007 原《劳动合同法》第 92 条（有效窗口 `[20080101, 20130701)`）字面核验**：
- 适用主体：劳务派遣单位（`dispatchAgency`）；
- 触发条件：责令改正；**情节严重的**（`isSerious = .established`），以每人 `1,000 元以上 5,000 元以下` 处以罚款，并由工商行政管理部门吊销营业执照（`.businessLicenseByAIC`）。
-/
def evalLaw2007Art92Literal
    (queryDate : Nat)
    (role : DispatchViolatorRole)
    (workerCount : Nat)
    (isSerious : FactStatus) : DispatchAdminSanction :=
  if queryDate < laborContractLaw2007EffectiveDate ||
     laborContractLaw2012EffectiveDate ≤ queryDate ||
     role != .dispatchAgency ||
     workerCount == 0 then
    .outsideScope
  else
    match isSerious with
    | .undetermined => .pendingFact
    | .negated => .orderRectificationOnly
    | .established =>
        .mandatoryPerWorkerFine
          { loFen := 1000 * oneYuanFen * workerCount
            hiFen := 5000 * oneYuanFen * workerCount }
          .businessLicenseByAIC

/--
**2012 修正《劳动合同法》第 92 条第 2 款（2013-07-01 施行至今，2013 许可办法第 32 条与 2014《暂行规定》第 20、24 条同步转致）核验**：
- 适用主体：劳务派遣单位与用工单位（双方均纳入；但《暂行规定》第 22 条辅助性岗位民主协商/公示程序违法仅责令改正、给予警告及赔偿，第 28 条 2016-02-29 前用工比例历史过渡期单列，调用前须先排除）；
- 触发条件：责令限期改正；**逾期不改正的**（`overdueAfterOrder = .established`），以每人 `5,000 元以上 10,000 元以下` 处以罚款，对劳务派遣单位由劳动行政部门吊销其劳务派遣业务经营许可证（`.dispatchPermitByLaborAdmin`）。
-/
def evalLaw2012Art92Para2
    (queryDate : Nat)
    (role : DispatchViolatorRole)
    (workerCount : Nat)
    (overdueAfterOrder : FactStatus) : DispatchAdminSanction :=
  if queryDate < laborContractLaw2012EffectiveDate || workerCount == 0 then
    .outsideScope
  else
    match overdueAfterOrder with
    | .undetermined => .pendingFact
    | .negated => .orderRectificationOnly
    | .established =>
        let rev := match role with
          | .dispatchAgency => .dispatchPermitByLaborAdmin
          | .hostEmployer => .none
        .mandatoryPerWorkerFine
          { loFen := 5000 * oneYuanFen * workerCount
            hiFen := 10000 * oneYuanFen * workerCount }
          rev

/--
按《立法法》上位法优于下位法与新法优于旧法（并契合 2014《劳务派遣暂行规定》第 20、24 条）统合的用工单位劳务派遣违规有效规则：
- `< 20080918` 或 `workerCount = 0`：`.outsideScope`；
- `[20080918, 20130701)`：适用 2008《实施条例》第 35 条（按 `isSerious` 触发、`1,000–5,000 元/人`）；
- `≥ 20130701`：由 2012《劳动合同法》第 92 条第 2 款全面取代覆盖（按 `overdueAfterOrder` 触发、`5,000–10,000 元/人`）。
-/
def evalHostDispatchGoverningSanction
    (queryDate workerCount : Nat)
    (isSerious overdueAfterOrder : FactStatus) : DispatchAdminSanction :=
  if queryDate < laborContractImpl2008EffectiveDate || workerCount == 0 then
    .outsideScope
  else if queryDate < laborContractLaw2012EffectiveDate then
    evalImplArt35Literal queryDate .hostEmployer workerCount isSerious
  else
    evalLaw2012Art92Para2 queryDate .hostEmployer workerCount overdueAfterOrder

/-- 劳务派遣按人罚款 `.outsideScope` 与 `.pendingFact` 完整充要条件定理（彻底分离越域与事实待核）。 -/
theorem dispatch_sanction_outside_and_pending_iff
    (day n : Nat) (role : DispatchViolatorRole) (s o : FactStatus) :
    (evalImplArt35Literal day role n s = .outsideScope ↔
      day < laborContractImpl2008EffectiveDate ∨ role ≠ .hostEmployer ∨ n = 0) ∧
    (evalImplArt35Literal day role n s = .pendingFact ↔
      laborContractImpl2008EffectiveDate ≤ day ∧ role = .hostEmployer ∧ 0 < n ∧ s = .undetermined) ∧
    (evalLaw2012Art92Para2 day role n o = .outsideScope ↔
      day < laborContractLaw2012EffectiveDate ∨ n = 0) ∧
    (evalLaw2012Art92Para2 day role n o = .pendingFact ↔
      laborContractLaw2012EffectiveDate ≤ day ∧ 0 < n ∧ o = .undetermined) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold evalImplArt35Literal
    by_cases h1 : day < laborContractImpl2008EffectiveDate
    · simp [h1]
    · by_cases h2 : role = .hostEmployer
      · by_cases h3 : n = 0
        · simp [h1, h2, h3]
        · cases s <;> simp [h1, h2, h3]
      · simp [h1, h2]
  · unfold evalImplArt35Literal
    by_cases h1 : day < laborContractImpl2008EffectiveDate
    · simp [h1]; omega
    · by_cases h2 : role = .hostEmployer
      · by_cases h3 : n = 0
        · simp [h1, h2, h3]
        · have hGe : laborContractImpl2008EffectiveDate ≤ day := by omega
          have hPos : 0 < n := by omega
          cases s <;> simp [h1, h2, h3, hGe, hPos]
      · simp [h1, h2]
  · unfold evalLaw2012Art92Para2
    by_cases h1 : day < laborContractLaw2012EffectiveDate
    · simp [h1]
    · by_cases h2 : n = 0
      · simp [h1, h2]
      · cases o <;> simp [h1, h2]
  · unfold evalLaw2012Art92Para2
    by_cases h1 : day < laborContractLaw2012EffectiveDate
    · simp [h1]; omega
    · by_cases h2 : n = 0
      · simp [h1, h2]
      · have hGe : laborContractLaw2012EffectiveDate ≤ day := by omega
        have hPos : 0 < n := by omega
        cases o <;> simp [h1, h2, hGe, hPos]

/-- 2013-07-01 前历史协同定理：在 `[20080918, 20130701)` 期间，2007 原法第 92 条（针对派遣单位，工商吊销营业执照）与 2008 实施条例第 35 条（针对用工单位）及层级统合规则同步适用 `1,000–5,000 元/人` 与“情节严重的”触发前提。 -/
theorem dispatch_2007_law_and_2008_impl_aligned_before_2013
    (day n : Nat) (overdue : FactStatus)
    (hWin : laborContractImpl2008EffectiveDate ≤ day ∧ day < laborContractLaw2012EffectiveDate)
    (hn : 0 < n) :
    evalLaw2007Art92Literal day .dispatchAgency n .established =
      .mandatoryPerWorkerFine { loFen := 100_000 * n, hiFen := 500_000 * n } .businessLicenseByAIC ∧
    evalImplArt35Literal day .hostEmployer n .established =
      .mandatoryPerWorkerFine { loFen := 100_000 * n, hiFen := 500_000 * n } .none ∧
    evalHostDispatchGoverningSanction day n .established overdue =
      .mandatoryPerWorkerFine { loFen := 100_000 * n, hiFen := 500_000 * n } .none := by
  rcases hWin with ⟨hLo, hHi⟩
  have hNZ : (n == 0) = false := by cases n <;> simp at hn ⊢
  have hNotLt07 : ¬ day < laborContractLaw2007EffectiveDate := by
    unfold laborContractLaw2007EffectiveDate laborContractImpl2008EffectiveDate at *; omega
  have hNotLt08 : ¬ day < laborContractImpl2008EffectiveDate := by omega
  have hNotGe12 : ¬ laborContractLaw2012EffectiveDate ≤ day := by omega
  refine ⟨?_, ?_, ?_⟩
  · simp [evalLaw2007Art92Literal, hNotLt07, hNotGe12, hNZ, oneYuanFen]
  · simp [evalImplArt35Literal, hNotLt08, hNZ, oneYuanFen]
  · simp [evalHostDispatchGoverningSanction, evalImplArt35Literal, hNotLt08, hHi, hNZ, oneYuanFen]

/--
**核心跨位阶冲突定理 1A（幅度仅单点相切，`crossStatuteMismatch`）**：
自 `2013-07-01` 起，对任意被派遣人数 `n ≥ 1`，未修订的 2008《实施条例》第 35 条幅度 `[1,000n, 5,000n]` 元与
现行 2012《劳动合同法》第 92 条第 2 款幅度 `[5,000n, 10,000n]` 元**仅在唯一单点 `5,000n` 元相交**；
两区间任何严格内点均相互抵触，且对劳务派遣单位的吊销证照类型亦由工商营业执照变更为劳动行政部门劳务派遣业务经营许可证。
-/
theorem dispatch_art92_vs_impl_art35_interval_clash
    (day n fineFen : Nat)
    (hAfter : laborContractLaw2012EffectiveDate ≤ day)
    (hn : 0 < n) :
    ∃ bImpl bLaw,
      evalImplArt35Literal day .hostEmployer n .established = .mandatoryPerWorkerFine bImpl .none ∧
      evalLaw2012Art92Para2 day .hostEmployer n .established = .mandatoryPerWorkerFine bLaw .none ∧
      evalLaw2012Art92Para2 day .dispatchAgency n .established =
        .mandatoryPerWorkerFine bLaw .dispatchPermitByLaborAdmin ∧
      bImpl.wellFormed ∧ bLaw.wellFormed ∧
      bImpl.hiFen = bLaw.loFen ∧
      (bImpl.contains fineFen ∧ bLaw.contains fineFen ↔ fineFen = 500_000 * n) := by
  have hNZ : (n == 0) = false := by cases n <;> simp at hn ⊢
  have hNotLt08 : ¬ day < laborContractImpl2008EffectiveDate := by
    unfold laborContractImpl2008EffectiveDate laborContractLaw2012EffectiveDate at *; omega
  have hNotLt12 : ¬ day < laborContractLaw2012EffectiveDate := by omega
  refine ⟨{ loFen := 100_000 * n, hiFen := 500_000 * n },
          { loFen := 500_000 * n, hiFen := 1_000_000 * n },
          ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · simp [evalImplArt35Literal, hNotLt08, hNZ, oneYuanFen]
  · simp [evalLaw2012Art92Para2, hNotLt12, hNZ, oneYuanFen]
  · simp [evalLaw2012Art92Para2, hNotLt12, hNZ, oneYuanFen]
  · unfold FenInterval.wellFormed; dsimp only; omega
  · unfold FenInterval.wellFormed; dsimp only; omega
  · unfold FenInterval.contains; simp only; omega

/--
**核心跨位阶冲突定理 1B（程序触发要件自 `2013-07-01` 起双向精确抵触，`crossStatuteMismatch`）**：
自 `2013-07-01` 起（无缝涵盖 `[2013-07-01, 2014-03-01)` 过渡期及 2014《暂行规定》第 20、24 条施行后全时期），对任意 `n ≥ 1`：
1. 情节严重但在限期内已改正（`isSerious = .established, overdue = .negated`）：旧条例第 35 条字面直接触发 `[1,000n, 5,000n]` 元必罚，而上位法第 92 条第 2 款与统合规则精确停留在 `.orderRectificationOnly`；
2. 非情节严重但逾期不改正（`isSerious = .negated, overdue = .established`）：旧条例第 35 条字面停留在 `.orderRectificationOnly`，而上位法第 92 条第 2 款与统合规则精确触发 `[5,000n, 10,000n]` 元必罚。
-/
theorem dispatch_art92_vs_impl_art35_trigger_clash
    (day n : Nat)
    (hAfter : laborContractLaw2012EffectiveDate ≤ day)
    (hn : 0 < n) :
    evalImplArt35Literal day .hostEmployer n .established =
      .mandatoryPerWorkerFine { loFen := 100_000 * n, hiFen := 500_000 * n } .none ∧
    evalLaw2012Art92Para2 day .hostEmployer n .negated = .orderRectificationOnly ∧
    evalHostDispatchGoverningSanction day n .established .negated = .orderRectificationOnly ∧
    evalImplArt35Literal day .hostEmployer n .negated = .orderRectificationOnly ∧
    evalLaw2012Art92Para2 day .hostEmployer n .established =
      .mandatoryPerWorkerFine { loFen := 500_000 * n, hiFen := 1_000_000 * n } .none ∧
    evalHostDispatchGoverningSanction day n .negated .established =
      .mandatoryPerWorkerFine { loFen := 500_000 * n, hiFen := 1_000_000 * n } .none ∧
    laborContractLaw2012EffectiveDate ≤ dispatchInterimRules2014EffectiveDate := by
  have hNZ : (n == 0) = false := by cases n <;> simp at hn ⊢
  have hNotLt08 : ¬ day < laborContractImpl2008EffectiveDate := by
    unfold laborContractImpl2008EffectiveDate laborContractLaw2012EffectiveDate at *; omega
  have hNotLt12 : ¬ day < laborContractLaw2012EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · simp [evalImplArt35Literal, hNotLt08, hNZ, oneYuanFen]
  · simp [evalLaw2012Art92Para2, hNotLt12, hNZ]
  · simp [evalHostDispatchGoverningSanction, evalLaw2012Art92Para2, hNotLt08, hNotLt12, hNZ]
  · simp [evalImplArt35Literal, hNotLt08, hNZ]
  · simp [evalLaw2012Art92Para2, hNotLt12, hNZ, oneYuanFen]
  · simp [evalHostDispatchGoverningSanction, evalLaw2012Art92Para2, hNotLt08, hNotLt12, hNZ, oneYuanFen]

/-! ## 三、第 84 条扣押身份证（转致《居民身份证法》第 16 条）vs 扣押财物/档案跨法倒挂，及《实施条例》第 33 条职工名册对比 -/

/--
第 84 条三类违法扣押/收取行为（及原文结构对照）：
- 第 84 条第 1 款覆盖“居民身份证等证件”，责令限期退还并转致有关法律处罚（原文未单列损害赔偿句；对非居民身份证的学历/技能等证件国家法律层面尚无罚款幅度，居住证转致 2015《居住证暂行条例》第 18 条第（三）项亦为 `200 元以下`）；
- 第 84 条第 2 款覆盖以担保或其他名义收取财物（限期退还 + 每人 `500–2,000 元` 必罚 + 损害赔偿）；
- 第 84 条第 3 款字面覆盖“劳动者依法解除或者终止劳动合同”后扣押档案或者其他物品（依照第 2 款处罚）。
-/
inductive Art84WithholdingKind where
  | residentIdCard
  | depositOrSecurityProperty
  | postExitFilesOrItems
  deriving DecidableEq, Repr, Inhabited

/-- 《居民身份证法》第 16 条第（三）项“由公安机关给予警告，并处二百元以下罚款，有违法所得的，没收违法所得”在涉及多名劳动者时的两种可能计罚口径。 -/
inductive IdCardFineCountingReading where
  | singleViolationCap  -- 按一次用人单位违法行为计：罚款上限总计 200 元（不随人数倍增）
  | perVictimStacking   -- 按每名被扣押劳动者作为独立违法行为累计：罚款上限为 `200 × n` 元
  deriving DecidableEq, Repr, Inhabited

/-- 计算第 84 条第 2、3 款（担保财物或离职扣押档案/物品）的必罚区间（自 `2008-01-01` 起施行；施行前、居民身份证分支或 `n = 0` 返回 `none`）。 -/
def evalArt84DepositOrFileFineBand
    (queryDate : Nat)
    (kind : Art84WithholdingKind)
    (workerCount : Nat) : Option FenInterval :=
  if queryDate < laborContractLaw2007EffectiveDate then
    none
  else
    match kind with
    | .residentIdCard => none
    | .depositOrSecurityProperty | .postExitFilesOrItems =>
        scalePerWorkerFen (500 * oneYuanFen) (2000 * oneYuanFen) workerCount

/-- 计算《居民身份证法》第 16 条第（三）项（自 `2004-01-01` 起施行，2011 修法逐字未改）在指定计罚口径下的最高罚款额（单位：分；施行前或 `n = 0` 返回 `none`）。 -/
def evalIdCardLawArt16MaxFineFen
    (queryDate : Nat)
    (reading : IdCardFineCountingReading)
    (workerCount : Nat) : Option Nat :=
  if queryDate < residentIdLaw2003EffectiveDate || workerCount == 0 then
    none
  else
    match reading with
    | .singleViolationCap => some (200 * oneYuanFen)
    | .perVictimStacking => some (200 * oneYuanFen * workerCount)

/-- 绑定实际求值器的跨法倒挂谓词：扣押居民身份证最高罚的两倍仍严格低于同人数扣押财物/档案的最低罚（`2 * idMax < depositFloor`）。 -/
def art84HalfFloorInversionHolds (reading : IdCardFineCountingReading) (inp : Nat × Nat) : Prop :=
  ∃ idMax band,
    evalIdCardLawArt16MaxFineFen inp.1 reading inp.2 = some idMax ∧
    evalArt84DepositOrFileFineBand inp.1 .depositOrSecurityProperty inp.2 = some band ∧
    evalArt84DepositOrFileFineBand inp.1 .postExitFilesOrItems inp.2 = some band ∧
    2 * idMax < band.loFen

/-- 候选解释 1（单次封顶 `200 元` 读法，自两法共同生效日 `2008-01-01` 起全程激活，直接绑定求值器）。 -/
def art84IdSingleCapCandidate : Candidate (Nat × Nat) :=
  { id := "labor_art84_id_card_single_cap_200"
    provisionId := "/cn/law/labor_contract_law/art84"
    methods := [.literal]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "《劳动合同法》第84条第1款转致《居民身份证法》第16条第（三）项按单次封顶200元读法"
        effectiveDate := some laborContractLaw2007EffectiveDate
        scopeNote := "《居民身份证法》2004-01-01施行且2011修法未改第16条第（三）项，与2008-01-01施行的《劳动合同法》全程并存" }
    status := .admissibleOpen
    applies := fun inp => laborContractLaw2007EffectiveDate ≤ inp.1 ∧ 0 < inp.2
    holds := art84HalfFloorInversionHolds .singleViolationCap }

/-- 候选解释 2（按受害人数逐件累计 `200n 元` 读法，自两法共同生效日 `2008-01-01` 起全程激活，直接绑定求值器）。 -/
def art84IdPerVictimCandidate : Candidate (Nat × Nat) :=
  { id := "labor_art84_id_card_per_victim_200n"
    provisionId := "/cn/law/labor_contract_law/art84"
    methods := [.systematic]
    basis :=
      { kind := .doctrinalOpinion
        sourceTitle := "《劳动合同法》第84条第1款转致《居民身份证法》第16条第（三）项按人逐件累计200n元读法"
        effectiveDate := some laborContractLaw2007EffectiveDate
        scopeNote := "即使按每名劳动者独立计罚200元上限，仍不足第84条第2、3款每人500元下限的一半" }
    status := .admissibleOpen
    applies := fun inp => laborContractLaw2007EffectiveDate ≤ inp.1 ∧ 0 < inp.2
    holds := art84HalfFloorInversionHolds .perVictimStacking }

def art84IdCardCandidates : List (Candidate (Nat × Nat)) :=
  [art84IdSingleCapCandidate, art84IdPerVictimCandidate]

/--
**核心缺陷定理 2（第 84 条扣押居民身份证 vs 扣押普通档案/财物跨法轻重倒挂，`legislativeDefect` / `crossStatuteMismatch`）**：
1. 自 `2008-01-01` 起（涵盖 `[2008-01-01, 2011-12-31]` 与 2012 年修法后全时期），对任意受侵害人数 `n ≥ 1` 及**全部两种计罚口径**：
   扣押居民身份证的最高罚款恒严格低于同条扣押普通档案或担保财物最低罚款的一半（`2 * idMax < band.loFen`）；
2. 该结论在 `CnLaw.Interpretation.RobustPropertyOn` 与按日生效核验 `CnLaw.Interpretation.ConclusionAt` 下均跨解释稳健成立；
3. 在 `2008-01-01` 前，`evalArt84DepositOrFileFineBand` 拒绝返回 `none`；在 `2004-01-01` 前，`evalIdCardLawArt16MaxFineFen` 拒绝返回 `none`。
-/
theorem art84_id_card_ceiling_strictly_below_half_deposit_floor_robust :
    (∀ day reading n, laborContractLaw2007EffectiveDate ≤ day → 0 < n →
      art84HalfFloorInversionHolds reading (day, n)) ∧
    RobustPropertyOn
      (fun inp => laborContractLaw2007EffectiveDate ≤ inp.1 ∧ 0 < inp.2)
      art84IdCardCandidates
      (fun holds => ∀ inp, laborContractLaw2007EffectiveDate ≤ inp.1 → 0 < inp.2 → holds inp) ∧
    (∀ day n, laborContractLaw2007EffectiveDate ≤ day → 0 < n →
      ConclusionAt art84IdCardCandidates day (day, n) True) ∧
    (∀ dPre n, dPre < laborContractLaw2007EffectiveDate →
      ¬ ConclusionAt art84IdCardCandidates dPre (dPre, n) True) ∧
    (∀ dPre n, dPre < laborContractLaw2007EffectiveDate →
      evalArt84DepositOrFileFineBand dPre .depositOrSecurityProperty n = none) ∧
    (∀ dPre r n, dPre < residentIdLaw2003EffectiveDate →
      evalIdCardLawArt16MaxFineFen dPre r n = none) := by
  have hInv : ∀ day reading n, laborContractLaw2007EffectiveDate ≤ day → 0 < n →
      art84HalfFloorInversionHolds reading (day, n) := by
    intro day reading n hDate hn
    have hNZ : (n == 0) = false := by cases n <;> simp at hn ⊢
    have hNotLt08 : ¬ day < laborContractLaw2007EffectiveDate := by omega
    have hNotLt04 : ¬ day < residentIdLaw2003EffectiveDate := by
      unfold residentIdLaw2003EffectiveDate laborContractLaw2007EffectiveDate at *; omega
    unfold art84HalfFloorInversionHolds
    cases reading with
    | singleViolationCap =>
        refine ⟨20_000, { loFen := 50_000 * n, hiFen := 200_000 * n }, ?_, ?_, ?_, ?_⟩
        · simp [evalIdCardLawArt16MaxFineFen, hNotLt04, hNZ, oneYuanFen]
        · simp [evalArt84DepositOrFileFineBand, scalePerWorkerFen, hNotLt08, hNZ, oneYuanFen]
        · simp [evalArt84DepositOrFileFineBand, scalePerWorkerFen, hNotLt08, hNZ, oneYuanFen]
        · dsimp only; omega
    | perVictimStacking =>
        refine ⟨20_000 * n, { loFen := 50_000 * n, hiFen := 200_000 * n }, ?_, ?_, ?_, ?_⟩
        · simp [evalIdCardLawArt16MaxFineFen, hNotLt04, hNZ, oneYuanFen]
        · simp [evalArt84DepositOrFileFineBand, scalePerWorkerFen, hNotLt08, hNZ, oneYuanFen]
        · simp [evalArt84DepositOrFileFineBand, scalePerWorkerFen, hNotLt08, hNZ, oneYuanFen]
        · dsimp only; omega
  refine ⟨hInv, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨⟨art84IdSingleCapCandidate, by simp [art84IdCardCandidates], rfl, fun _ h => h⟩, ?_⟩
    intro cand hMem _ _ inp hDate hn
    simp only [art84IdCardCandidates, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · exact hInv inp.1 .singleViolationCap inp.2 hDate hn
    · exact hInv inp.1 .perVictimStacking inp.2 hDate hn
  · intro day n hDate hn
    refine ⟨⟨art84IdSingleCapCandidate, by simp [art84IdCardCandidates], rfl, ?_, ⟨hDate, hn⟩⟩, ?_⟩
    · simp [AuthorityBasis.activeOn, art84IdSingleCapCandidate, hDate]
    · intro cand hMem _
      simp only [art84IdCardCandidates, List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl
      · exact ⟨fun _ => trivial, fun _ => hInv day .singleViolationCap n hDate hn⟩
      · exact ⟨fun _ => trivial, fun _ => hInv day .perVictimStacking n hDate hn⟩
  · intro dPre n hLt hConc
    rcases hConc.1 with ⟨cand, hMem, _, hActive, _⟩
    have hNotGe : ¬ laborContractLaw2007EffectiveDate ≤ dPre := by omega
    simp only [art84IdCardCandidates, List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl <;>
      simp [AuthorityBasis.activeOn, art84IdSingleCapCandidate, art84IdPerVictimCandidate, hNotGe] at hActive
  · intro dPre n hLt
    simp [evalArt84DepositOrFileFineBand, hLt]
  · intro dPre r n hLt
    simp [evalIdCardLawArt16MaxFineFen, hLt]

/-- 第 84 条第 1 款修法补丁：对非法扣押劳动者身份证件按至少与第 84 条第 2、3 款等齐的每人 `500–2,000 元` 计罚（不低于扣押普通档案下限且随人数单调不减）。 -/
def evalArt84IdCardPatchedBand (workerCount : Nat) : Option FenInterval :=
  scalePerWorkerFen (500 * oneYuanFen) (2000 * oneYuanFen) workerCount

theorem art84_id_card_patched_restores_parity_and_monotone
    (day n₁ n₂ : Nat) (hDate : laborContractLaw2007EffectiveDate ≤ day) (hPos : 0 < n₁) (hLe : n₁ ≤ n₂) :
    evalArt84IdCardPatchedBand 0 = none ∧
    ∃ b₁ b₂ bDep,
      evalArt84IdCardPatchedBand n₁ = some b₁ ∧
      evalArt84IdCardPatchedBand n₂ = some b₂ ∧
      evalArt84DepositOrFileFineBand day .postExitFilesOrItems n₁ = some bDep ∧
      b₁.wellFormed ∧
      bDep.loFen ≤ b₁.loFen ∧
      b₁.loFen ≤ b₂.loFen ∧
      b₁.hiFen ≤ b₂.hiFen := by
  have hPos2 : 0 < n₂ := by omega
  have hZ1 : (n₁ == 0) = false := by cases n₁ <;> simp at hPos ⊢
  have hZ2 : (n₂ == 0) = false := by cases n₂ <;> simp at hPos2 ⊢
  have hNotLt08 : ¬ day < laborContractLaw2007EffectiveDate := by omega
  refine ⟨by decide,
          { loFen := 50_000 * n₁, hiFen := 200_000 * n₁ },
          { loFen := 50_000 * n₂, hiFen := 200_000 * n₂ },
          { loFen := 50_000 * n₁, hiFen := 200_000 * n₁ },
          ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalArt84IdCardPatchedBand, scalePerWorkerFen, hZ1, oneYuanFen]
  · simp [evalArt84IdCardPatchedBand, scalePerWorkerFen, hZ2, oneYuanFen]
  · simp [evalArt84DepositOrFileFineBand, scalePerWorkerFen, hNotLt08, hZ1, oneYuanFen]
  · unfold FenInterval.wellFormed; dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega
  · dsimp only; omega

/-- 《劳动合同法实施条例》第 33 条（自 `2008-09-18` 起施行，违反建立职工名册规定含第 8 条记载不全情形）处置结果：须先责令限期改正，逾期不改正处固定区间 `2,000–20,000 元`（不按人数乘算）。 -/
inductive ImplArt33RosterAction where
  | outsideScope
  | pendingFact
  | noViolation
  | orderRectificationOnly
  | fixedFine (band : FenInterval)
  deriving DecidableEq, Repr, Inhabited

def evalImplArt33Roster
    (queryDate : Nat)
    (violatedRosterDuty overdueAfterOrder : FactStatus) : ImplArt33RosterAction :=
  if queryDate < laborContractImpl2008EffectiveDate then
    .outsideScope
  else
    match violatedRosterDuty with
    | .negated => .noViolation
    | .undetermined => .pendingFact
    | .established =>
        match overdueAfterOrder with
        | .undetermined => .pendingFact
        | .negated => .orderRectificationOnly
        | .established => .fixedFine { loFen := 2000 * oneYuanFen, hiFen := 20000 * oneYuanFen }

/-- 《实施条例》第 33 条完整充要条件与固定幅度良定定理（自 `2008-09-18` 施行，与第 84 条第 2、3 款无缓冲按人罚形成对照）。 -/
theorem impl_art33_roster_iff_and_well_formed (day : Nat) (v o : FactStatus) :
    (evalImplArt33Roster day v o = .outsideScope ↔ day < laborContractImpl2008EffectiveDate) ∧
    (evalImplArt33Roster day v o = .noViolation ↔
      laborContractImpl2008EffectiveDate ≤ day ∧ v = .negated) ∧
    (evalImplArt33Roster day v o = .pendingFact ↔
      laborContractImpl2008EffectiveDate ≤ day ∧
      (v = .undetermined ∨ (v = .established ∧ o = .undetermined))) ∧
    (evalImplArt33Roster day v o = .orderRectificationOnly ↔
      laborContractImpl2008EffectiveDate ≤ day ∧ v = .established ∧ o = .negated) ∧
    (evalImplArt33Roster day v o = .fixedFine { loFen := 200_000, hiFen := 2_000_000 } ↔
      laborContractImpl2008EffectiveDate ≤ day ∧ v = .established ∧ o = .established) ∧
    ({ loFen := 200_000, hiFen := 2_000_000 } : FenInterval).wellFormed := by
  unfold evalImplArt33Roster
  by_cases hLt : day < laborContractImpl2008EffectiveDate
  · have hNotGe : ¬ laborContractImpl2008EffectiveDate ≤ day := by omega
    refine ⟨by simp [hLt], by simp [hLt, hNotGe], by simp [hLt, hNotGe],
            by simp [hLt, hNotGe], by simp [hLt, hNotGe], by simp [FenInterval.wellFormed]⟩
  · have hGe : laborContractImpl2008EffectiveDate ≤ day := by omega
    refine ⟨?_, ?_, ?_, ?_, ?_, by simp [FenInterval.wellFormed]⟩ <;>
      (cases v <;> cases o <;> simp [hLt, hGe, oneYuanFen])

/-! ## 四、第 85 条 50%–100% 加付赔偿金双重门禁、部分清偿基数解释分歧与《劳动保障监察条例》第 26 条范围演进 -/

/--
第 85 条四类欠付劳动者款项情形（金额单位：整“分”）：
- `.unpaidRemuneration dueFen isDeductedOrUnreasonablyDelayedWage`：（一）未及时足额支付劳动报酬；布尔标志记录该笔欠付是否同时满足 2004《劳动保障监察条例》第 26 条第（一）项更窄的“克扣或者无故拖欠工资报酬”构成；
- `.belowMinimumWage minWageFen paidWageFen`：（二）低于当地最低工资标准支付劳动者工资（须 `paidWageFen < minWageFen`，差额 `minWageFen - paidWageFen`）；
- `.unpaidOvertime dueFen`：（三）安排加班不支付加班费；
- `.unpaidSeverance isTermination dueFen`：（四）解除（`false`）或者终止（`true`）劳动合同未依法支付经济补偿。
-/
inductive Art85DefaultGround where
  | unpaidRemuneration (dueFen : Nat) (isDeductedOrUnreasonablyDelayedWage : Bool)
  | belowMinimumWage (minWageFen paidWageFen : Nat)
  | unpaidOvertime (dueFen : Nat)
  | unpaidSeverance (isTermination : Bool) (dueFen : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- 核验并提取第 85 条应付基数（单位：分）；无欠付或 `minWageFen ≤ paidWageFen` 退化输入拒绝为 `none`。 -/
def evalArt85PrincipalDueFen : Art85DefaultGround → Option Nat
  | .unpaidRemuneration d _ => if d == 0 then none else some d
  | .belowMinimumWage minW paidW => if minW ≤ paidW then none else some (minW - paidW)
  | .unpaidOvertime d => if d == 0 then none else some d
  | .unpaidSeverance _ d => if d == 0 then none else some d

/-- 2004《劳动保障监察条例》（2004-12-01 施行）第 26 条相对《劳动合同法》第 85 条的精确覆盖分类。 -/
inductive InspectionArt26Coverage where
  | preEnactment
  | explicitlyEnumerated
  | substantiveWageOverlapNotSeparatelyListed  -- 加班费依《劳动法》第 44、91 条属“延长工作时间工资报酬”，第 26 条未单列但实质与第（一）项重叠
  | excludedFromLiteralText                    -- 非克扣/无故拖欠工资之广义“劳动报酬”未及时足额支付，以及合同“终止”经济补偿（第 26 条第（三）项仅写“解除”）
  deriving DecidableEq, Repr, Inhabited

/-- 核验 2004《劳动保障监察条例》第 26 条对各类欠付情形的字面与实质覆盖状态。 -/
def evalLaborInspectionArt26Coverage (queryDate : Nat) (ground : Art85DefaultGround) : InspectionArt26Coverage :=
  if queryDate < laborInspectionRegEffectiveDate then
    .preEnactment
  else
    match ground with
    | .unpaidRemuneration _ true => .explicitlyEnumerated
    | .unpaidRemuneration _ false => .excludedFromLiteralText
    | .belowMinimumWage _ _ => .explicitlyEnumerated
    | .unpaidOvertime _ => .substantiveWageOverlapNotSeparatelyListed
    | .unpaidSeverance false _ => .explicitlyEnumerated
    | .unpaidSeverance true _ => .excludedFromLiteralText

/--
第 85 条在责令限期内部分支付（`0 < paidWithinDeadline < due`）时，对法条“按应付金额百分之五十以上百分之一百以下”计付基数的两种候选解释（反隐藏冲突）：
- `.unpaidRemainderBase`：实务常见口径，以逾期仍未支付的余欠额 `due - paid` 为基数；
- `.originalDueLiteralBase`：严格字面口径，以原责令应付总额 `due` 为基数。
-/
inductive Art85PartialPaymentBaseReading where
  | unpaidRemainderBase
  | originalDueLiteralBase
  deriving DecidableEq, Repr, Inhabited

/-- 第 85 条加付赔偿金程序状态与核验结果（显式区分未生效、非法输入、事实待核、缺行政责令、限期未届满、限期内清偿与逾期加付）。 -/
inductive Art85RemediesResult where
  | outsideScope
  | invalidInput
  | pendingFact
  | requiresPriorAdminPaymentOrder (principalDueFen : Nat)
  | withinDeadlineNotYetOverdue (principalDueFen : Nat)
  | timelyCuredWithinDeadlineNoExtraDamages
  | extraDamagesRequired
      (unpaidRemainingFen baseFen extraDamagesLoCentiFen extraDamagesHiCentiFen : Nat)
  deriving DecidableEq, Repr, Inhabited

/--
第 85 条完整程序与金额核验器（自 `2008-01-01` 起施行，联动《劳动争议解释（一）》第 1 条第（八）项）：
- `adminOrderIssued : FactStatus`：劳动行政部门是否已依法责令限期支付；
- `deadlineExpired : FactStatus`：行政责令限定的支付期限是否已经届满（未届满不得提前触发逾期加付赔偿金）；
- `paidWithinAdminDeadlineFen : Option Nat`：**在行政限定期限届满前**已实际支付的本金金额（期限届满后才补发的款项不计入此处，不消除逾期违约事实；若 `dueFen < paidFen` 属超额错账返回 `.invalidInput`）；
- `reading : Art85PartialPaymentBaseReading`：限期内仅部分支付时的加付赔偿金计付基数读法。
-/
def evalArt85ExtraDamages
    (queryDate : Nat)
    (ground : Art85DefaultGround)
    (adminOrderIssued deadlineExpired : FactStatus)
    (paidWithinAdminDeadlineFen : Option Nat)
    (reading : Art85PartialPaymentBaseReading) : Art85RemediesResult :=
  if queryDate < laborContractLaw2007EffectiveDate then
    .outsideScope
  else
    match evalArt85PrincipalDueFen ground with
    | none => .invalidInput
    | some dueFen =>
        match adminOrderIssued with
        | .undetermined => .pendingFact
        | .negated => .requiresPriorAdminPaymentOrder dueFen
        | .established =>
            match paidWithinAdminDeadlineFen with
            | some paidFen =>
                if dueFen < paidFen then
                  .invalidInput
                else if paidFen == dueFen then
                  .timelyCuredWithinDeadlineNoExtraDamages
                else
                  match deadlineExpired with
                  | .negated => .withinDeadlineNotYetOverdue dueFen
                  | .undetermined => .pendingFact
                  | .established =>
                      let rem := dueFen - paidFen
                      let base := match reading with
                        | .unpaidRemainderBase => rem
                        | .originalDueLiteralBase => dueFen
                      .extraDamagesRequired rem base (50 * base) (100 * base)
            | none =>
                match deadlineExpired with
                | .negated => .withinDeadlineNotYetOverdue dueFen
                | .undetermined | .established => .pendingFact

/-- 第 85 条施行日边界与定义域守卫定理：2008-01-01 前一律返回 `.outsideScope`；最低工资未低于标准、零欠付或限期内超额错账返回 `.invalidInput`。 -/
theorem art85_temporal_and_domain_guards (day minW paidW due paid : Nat) (r : Art85PartialPaymentBaseReading) :
    (day < laborContractLaw2007EffectiveDate →
      evalArt85ExtraDamages day (.unpaidRemuneration due true) .established .established (some 0) r = .outsideScope) ∧
    (minW ≤ paidW → evalArt85PrincipalDueFen (.belowMinimumWage minW paidW) = none) ∧
    evalArt85PrincipalDueFen (.unpaidRemuneration 0 true) = none ∧
    (laborContractLaw2007EffectiveDate ≤ day → 0 < due → due < paid →
      evalArt85ExtraDamages day (.unpaidRemuneration due true) .established .established (some paid) r = .invalidInput) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro hLt; simp [evalArt85ExtraDamages, hLt]
  · intro hLe; simp [evalArt85PrincipalDueFen, hLe]
  · intro hGe hPos hGt
    have hNotLt : ¬ day < laborContractLaw2007EffectiveDate := by omega
    have hZ : (due == 0) = false := by cases due <;> simp at hPos ⊢
    simp [evalArt85ExtraDamages, evalArt85PrincipalDueFen, hNotLt, hZ, hGt]

/-- 第 85 条双重前置门禁（行政责令 + 期限届满）与限期内足额清偿豁免定理：未责令、期限未届满或事实待核均绝不触发加付赔偿金；期限内足额清偿直接豁免。 -/
theorem art85_admin_order_deadline_and_cure_gates
    (day : Nat) (g : Art85DefaultGround) (dueFen : Nat)
    (hDate : laborContractLaw2007EffectiveDate ≤ day)
    (hDue : evalArt85PrincipalDueFen g = some dueFen)
    (r : Art85PartialPaymentBaseReading) :
    evalArt85ExtraDamages day g .undetermined .established (some 0) r = .pendingFact ∧
    evalArt85ExtraDamages day g .negated .established (some 0) r = .requiresPriorAdminPaymentOrder dueFen ∧
    evalArt85ExtraDamages day g .established .negated (some 0) r = .withinDeadlineNotYetOverdue dueFen ∧
    evalArt85ExtraDamages day g .established .negated none r = .withinDeadlineNotYetOverdue dueFen ∧
    evalArt85ExtraDamages day g .established .undetermined (some 0) r = .pendingFact ∧
    evalArt85ExtraDamages day g .established .established none r = .pendingFact ∧
    evalArt85ExtraDamages day g .established .established (some dueFen) r = .timelyCuredWithinDeadlineNoExtraDamages := by
  have hNotLt : ¬ day < laborContractLaw2007EffectiveDate := by omega
  have hPos : 0 < dueFen := by
    cases g <;> simp [evalArt85PrincipalDueFen] at hDue <;> omega
  have hZeroNe : (0 == dueFen) = false := by
    have : 0 ≠ dueFen := by omega
    simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalArt85ExtraDamages, hNotLt, hDue]
  · simp [evalArt85ExtraDamages, hNotLt, hDue]
  · simp [evalArt85ExtraDamages, hNotLt, hDue, hZeroNe]
  · simp [evalArt85ExtraDamages, hNotLt, hDue]
  · simp [evalArt85ExtraDamages, hNotLt, hDue, hZeroNe]
  · simp [evalArt85ExtraDamages, hNotLt, hDue]
  · simp [evalArt85ExtraDamages, hNotLt, hDue]

/--
第 85 条逾期加付赔偿金精确比例区间、部分清偿两读法一致充要条件与 `DisagreeOn` 解释张力定理：
1. 在限期届满且 `paidFen < dueFen` 时，两读法分别按 `rem = dueFen - paidFen` 与 `dueFen` 计付精确 `[50% base, 100% base]`（余欠读法下连同余欠本金合计 `[150% rem, 200% rem]`）；
2. 两读法结论一致**当且仅当**限期内分文未付（`paidFen = 0`）；
3. 当限期内存在部分支付（`0 < paidFen < dueFen`）时，两读法关于加付下限是否按原应付总额 50% 计付存在严格 `CnLaw.Interpretation.DisagreeOn` 解释张力（`interpretiveGap`）。
-/
theorem art85_overdue_bounds_and_partial_payment_split
    (day : Nat) (g : Art85DefaultGround) (dueFen paidFen : Nat)
    (hDate : laborContractLaw2007EffectiveDate ≤ day)
    (hDue : evalArt85PrincipalDueFen g = some dueFen)
    (hShort : paidFen < dueFen) :
    let rem := dueFen - paidFen
    evalArt85ExtraDamages day g .established .established (some paidFen) .unpaidRemainderBase =
      .extraDamagesRequired rem rem (50 * rem) (100 * rem) ∧
    evalArt85ExtraDamages day g .established .established (some paidFen) .originalDueLiteralBase =
      .extraDamagesRequired rem dueFen (50 * dueFen) (100 * dueFen) ∧
    (evalArt85ExtraDamages day g .established .established (some paidFen) .unpaidRemainderBase =
      evalArt85ExtraDamages day g .established .established (some paidFen) .originalDueLiteralBase ↔
      paidFen = 0) ∧
    (∀ dCentiFen, 50 * rem ≤ dCentiFen ∧ dCentiFen ≤ 100 * rem →
      proportionalOnFenHolds rem dCentiFen 50 100 ∧
      150 * rem ≤ fenToCentiFen rem + dCentiFen ∧
      fenToCentiFen rem + dCentiFen ≤ 200 * rem) ∧
    DisagreeOn
      (fun p : Nat × Nat => 0 < p.2 ∧ p.2 < p.1)
      (fun p => proportionalOnFenHolds (p.1 - p.2) (50 * (p.1 - p.2)) 50 100)
      (fun p => proportionalOnFenHolds p.1 (50 * (p.1 - p.2)) 50 100) := by
  intro rem
  have hNotLt : ¬ day < laborContractLaw2007EffectiveDate := by omega
  have hNotGt : ¬ dueFen < paidFen := by omega
  have hNeq : (paidFen == dueFen) = false := by
    have : paidFen ≠ dueFen := by omega
    simp [this]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [evalArt85ExtraDamages, hNotLt, hDue, hNotGt, hNeq, rem]
  · simp [evalArt85ExtraDamages, hNotLt, hDue, hNotGt, hNeq, rem]
  · simp [evalArt85ExtraDamages, hNotLt, hDue, hNotGt, hNeq]
    omega
  · intro dCentiFen ⟨hLo, hHi⟩
    unfold proportionalOnFenHolds fenToCentiFen
    omega
  · refine ⟨(1000, 400), by omega, Or.inl ⟨?_, ?_⟩⟩
    · unfold proportionalOnFenHolds; omega
    · unfold proportionalOnFenHolds; omega

/--
第 85 条相对 2004《劳动保障监察条例》第 26 条的精确范围演进定理（严格锁定 `2008-01-01` 共同生效日）：
1. 2004-12-01 前第 26 条尚未施行；`[2004-12-01, 2008-01-01)` 期间第 85 条尚未施行（返回 `.outsideScope`）；
2. 自 `2008-01-01` 起，第 85 条在**合同终止经济补偿**与**非克扣/无故拖欠工资之广义劳动报酬未及时足额支付**两方面实现实质范围扩张（第 26 条字面排除），并将**加班费**由实质重叠于“工资报酬”提升为独立法定列项。
-/
theorem art85_expands_beyond_2004_inspection_reg_art26 (day d : Nat)
    (hDate : laborContractLaw2007EffectiveDate ≤ day) (hd : 0 < d) :
    evalArt85PrincipalDueFen (.unpaidSeverance true d) = some d ∧
    evalLaborInspectionArt26Coverage day (.unpaidSeverance true d) = .excludedFromLiteralText ∧
    evalArt85PrincipalDueFen (.unpaidRemuneration d false) = some d ∧
    evalLaborInspectionArt26Coverage day (.unpaidRemuneration d false) = .excludedFromLiteralText ∧
    evalArt85PrincipalDueFen (.unpaidOvertime d) = some d ∧
    evalLaborInspectionArt26Coverage day (.unpaidOvertime d) = .substantiveWageOverlapNotSeparatelyListed ∧
    (∀ dPre04, dPre04 < laborInspectionRegEffectiveDate →
      evalLaborInspectionArt26Coverage dPre04 (.unpaidRemuneration d true) = .preEnactment) ∧
    (∀ dMid, laborInspectionRegEffectiveDate ≤ dMid → dMid < laborContractLaw2007EffectiveDate →
      evalArt85ExtraDamages dMid (.unpaidSeverance true d) .established .established (some 0) .unpaidRemainderBase = .outsideScope) := by
  have hZ : (d == 0) = false := by cases d <;> simp at hd ⊢
  have hNotLt04 : ¬ day < laborInspectionRegEffectiveDate := by
    unfold laborInspectionRegEffectiveDate laborContractLaw2007EffectiveDate at *; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [evalArt85PrincipalDueFen, hZ]
  · simp [evalLaborInspectionArt26Coverage, hNotLt04]
  · simp [evalArt85PrincipalDueFen, hZ]
  · simp [evalLaborInspectionArt26Coverage, hNotLt04]
  · simp [evalArt85PrincipalDueFen, hZ]
  · simp [evalLaborInspectionArt26Coverage, hNotLt04]
  · intro dPre04 hLt
    simp [evalLaborInspectionArt26Coverage, hLt]
  · intro dMid _ hMidLt
    simp [evalArt85ExtraDamages, hMidLt]

/-! ## 五、第 91、93、94 条连带责任 ×《解释（一）》第 27–30、32 条 × 2025《解释（二）》第 1、2 条用工主体责任 -/

/-- 第 91 条联动《劳动争议解释（一）》第 27 条三款：原用人单位起诉路径（注记：第 27 条第 1 款原文写“尚未解除”，略去第 91 条“或者终止”四字）。 -/
inductive Art91SuitPosture where
  | sueWorkerOnly        -- 第 27 条第 1 款：原单位与劳动者发生争议
  | sueNewEmployerTort   -- 第 27 条第 2 款：原单位以新单位侵权起诉
  | sueBothJointTort     -- 第 27 条第 3 款：原单位以新单位和劳动者共同侵权起诉
  deriving DecidableEq, Repr, Inhabited

/-- 《解释（一）》第 27 条对应的诉讼当事人配置结果。 -/
inductive Art91LitigationRoleResult where
  | newEmployerMayBeThirdParty
  | workerMayBeThirdParty
  | newEmployerAndWorkerCoDefendants
  deriving DecidableEq, Repr, Inhabited

/-- 第 91 条输入事实（全量三值 `FactStatus`，显式纳入非全日制第 69 条第 2 款与《解释（一）》第 32 条第 2 款特别除外及因果关系要件）。 -/
structure Art91Facts where
  queryDate : Nat
  priorContractUndissolved : FactStatus
  hiredByNewEmployer : FactStatus
  fallsUnderSpecialMultiJobException : FactStatus
  lossCausedToOriginalEmployer : FactStatus
  posture : Art91SuitPosture
  deriving DecidableEq, Repr, Inhabited

/-- 第 91 条核验结果。 -/
inductive Art91Outcome where
  | outsideScope
  | pendingFact
  | assessed (jointLiabilityTriggered : Bool) (litigationRole : Option Art91LitigationRoleResult)
  deriving DecidableEq, Repr, Inhabited

/--
核验《劳动合同法》第 91 条连带赔偿责任（自 `2008-01-01` 起施行）与《劳动争议解释（一）》第 27 条诉讼地位（自 `2021-01-01` 起施行）：
- 入口前提：原合同尚未解除或终止（`.established`）、新单位已招用（`.established`）、且不属《劳动合同法》第 69 条第 2 款非全日制双重用工或《解释（一）》第 32 条第 2 款停薪留职/下岗待岗等特别除外情形（`.negated`）；
- 任一入口要件明确不满足返回 `.outsideScope`；任一待核（含损失因果待核）返回 `.pendingFact`；
- 入口满足且损失因果查明时返回 `.assessed`，`queryDate ≥ 20210101` 时同步输出第 27 条三路诉讼地位。
-/
def evalArt91JointLiability (f : Art91Facts) : Art91Outcome :=
  if f.queryDate < laborContractLaw2007EffectiveDate then
    .outsideScope
  else
    let entry :=
      f.priorContractUndissolved.and
        (f.hiredByNewEmployer.and f.fallsUnderSpecialMultiJobException.not)
    match entry with
    | .negated => .outsideScope
    | .undetermined => .pendingFact
    | .established =>
        match f.lossCausedToOriginalEmployer with
        | .undetermined => .pendingFact
        | .negated =>
            let role :=
              if f.queryDate < laborDisputeInterp1EffectiveDate then none
              else some (match f.posture with
                | .sueWorkerOnly => .newEmployerMayBeThirdParty
                | .sueNewEmployerTort => .workerMayBeThirdParty
                | .sueBothJointTort => .newEmployerAndWorkerCoDefendants)
            .assessed false role
        | .established =>
            let role :=
              if f.queryDate < laborDisputeInterp1EffectiveDate then none
              else some (match f.posture with
                | .sueWorkerOnly => .newEmployerMayBeThirdParty
                | .sueNewEmployerTort => .workerMayBeThirdParty
                | .sueBothJointTort => .newEmployerAndWorkerCoDefendants)
            .assessed true role

/-- 第 91 条与《解释（一）》第 27 条施行日边界、特别除外充要条件、2021 前后诉讼角色切换与三路诉讼地位核验定理。 -/
theorem art91_temporal_exception_and_interp1_art27 (f : Art91Facts) (day : Nat)
    (hInterp1 : laborDisputeInterp1EffectiveDate ≤ day) :
    (evalArt91JointLiability f = .outsideScope ↔
      f.queryDate < laborContractLaw2007EffectiveDate ∨
      f.priorContractUndissolved = .negated ∨
      f.hiredByNewEmployer = .negated ∨
      f.fallsUnderSpecialMultiJobException = .established) ∧
    (∀ dMid, laborContractLaw2007EffectiveDate ≤ dMid → dMid < laborDisputeInterp1EffectiveDate →
      evalArt91JointLiability ⟨dMid, .established, .established, .negated, .established, .sueBothJointTort⟩ =
        .assessed true none) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .undetermined, .established, .sueBothJointTort⟩ = .pendingFact) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .negated, .undetermined, .sueBothJointTort⟩ = .pendingFact) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .negated, .negated, .sueBothJointTort⟩ =
      .assessed false (some .newEmployerAndWorkerCoDefendants)) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .negated, .established, .sueWorkerOnly⟩ =
      .assessed true (some .newEmployerMayBeThirdParty)) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .negated, .established, .sueNewEmployerTort⟩ =
      .assessed true (some .workerMayBeThirdParty)) ∧
    (evalArt91JointLiability ⟨day, .established, .established, .negated, .established, .sueBothJointTort⟩ =
      .assessed true (some .newEmployerAndWorkerCoDefendants)) := by
  have hNotLt08 : ¬ day < laborContractLaw2007EffectiveDate := by
    unfold laborContractLaw2007EffectiveDate laborDisputeInterp1EffectiveDate at *; omega
  have hNotLt21 : ¬ day < laborDisputeInterp1EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold evalArt91JointLiability
    by_cases hLt : f.queryDate < laborContractLaw2007EffectiveDate
    · simp [hLt]
    · cases f.priorContractUndissolved <;> cases f.hiredByNewEmployer <;>
        cases f.fallsUnderSpecialMultiJobException <;> cases f.lossCausedToOriginalEmployer <;>
        simp [hLt, FactStatus.not, FactStatus.and]
  · intro dMid hLo hHi
    have hMidNotLt08 : ¬ dMid < laborContractLaw2007EffectiveDate := by omega
    simp [evalArt91JointLiability, hMidNotLt08, hHi, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, hNotLt21, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, hNotLt21, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, hNotLt21, FactStatus.not, FactStatus.and]
  · simp [evalArt91JointLiability, hNotLt08, hNotLt21, FactStatus.not, FactStatus.and]

/--
第 93 条末句“；给劳动者造成损害的，应当承担赔偿责任”的两种候选文义读法（反隐藏冲突）：
- `.gatedByLaborRendered`：受前句“劳动者已经付出劳动的”统领；
- `.independentOfLaborRendered`：分号后独立成句，涵盖招用阶段尚未正式提供劳动前即已造成的损害。
-/
inductive Art93HarmClauseReading where
  | gatedByLaborRendered
  | independentOfLaborRendered
  deriving DecidableEq, Repr, Inhabited

/-- 第 93 条输入事实（严格分离一般无合法经营资格与《解释（一）》第 29 条明文列举的三类营业执照瑕疵）。 -/
structure Art93Facts where
  queryDate : Nat
  lacksLegalQualification : FactStatus
  licenseDefectUnderInterp1Art29 : FactStatus  -- 未办理营业执照、营业执照被吊销或者营业期限届满仍继续经营
  laborRendered : FactStatus
  harmCausedToWorker : FactStatus
  deriving DecidableEq, Repr, Inhabited

/-- 第 93 条核验结果（完整保留法定主体“该单位或者其出资人”）。 -/
structure Art93UnqualifiedEmployerResult where
  unitOrInvestorsPayWagesSeveranceDamages : FactStatus
  unitOrInvestorsDamagesForHarm : FactStatus
  partyDesignationUnderInterp1Art29 : FactStatus
  deriving DecidableEq, Repr, Inhabited

inductive Art93Outcome where
  | outsideScope
  | pendingFact
  | assessed (res : Art93UnqualifiedEmployerResult)
  deriving DecidableEq, Repr, Inhabited

/--
核验《劳动合同法》第 93 条（自 `2008-01-01` 起施行）与《解释（一）》第 29 条（自 `2021-01-01` 起施行）：
- 报酬、经济补偿与赔偿金严格受 `laborRendered` 门控；
- 损害赔偿责任主体完整保留“该单位或者其出资人”（`unitOrInvestorsDamagesForHarm`），并按 `Art93HarmClauseReading` 显式保留分号后是否受“已付出劳动”限制的文义分歧；
- 《解释（一）》第 29 条当事人规则仅在 `queryDate ≥ 20210101` 时依营业执照三类瑕疵事实判定，不越域扩张至其他行政许可瑕疵。
-/
def evalArt93UnqualifiedEmployer
    (f : Art93Facts) (reading : Art93HarmClauseReading) : Art93Outcome :=
  if f.queryDate < laborContractLaw2007EffectiveDate then
    .outsideScope
  else
    match f.lacksLegalQualification with
    | .negated => .outsideScope
    | .undetermined => .pendingFact
    | .established =>
        let harmLiability := match reading with
          | .gatedByLaborRendered => f.laborRendered.and f.harmCausedToWorker
          | .independentOfLaborRendered => f.harmCausedToWorker
        let art29 :=
          if f.queryDate < laborDisputeInterp1EffectiveDate then .negated
          else f.licenseDefectUnderInterp1Art29
        .assessed
          { unitOrInvestorsPayWagesSeveranceDamages := f.laborRendered
            unitOrInvestorsDamagesForHarm := harmLiability
            partyDesignationUnderInterp1Art29 := art29 }

/-- 第 93 条前置门禁、完整“该单位或者其出资人”主体、第 29 条窄范围、双读法一致条件与分号末句 `DisagreeOn` 解释张力定理。 -/
theorem art93_gates_interp1_art29_and_harm_clause_split
    (day : Nat) (hInterp1 : laborDisputeInterp1EffectiveDate ≤ day) :
    (∀ dPre r, dPre < laborContractLaw2007EffectiveDate →
      evalArt93UnqualifiedEmployer ⟨dPre, .established, .established, .established, .established⟩ r = .outsideScope) ∧
    (∀ r, evalArt93UnqualifiedEmployer ⟨day, .negated, .established, .established, .established⟩ r = .outsideScope) ∧
    (∀ r, evalArt93UnqualifiedEmployer ⟨day, .undetermined, .established, .established, .established⟩ r = .pendingFact) ∧
    (evalArt93UnqualifiedEmployer ⟨day, .established, .negated, .established, .established⟩ .gatedByLaborRendered =
      .assessed
        { unitOrInvestorsPayWagesSeveranceDamages := .established
          unitOrInvestorsDamagesForHarm := .established
          partyDesignationUnderInterp1Art29 := .negated }) ∧
    (∀ f : Art93Facts, f.laborRendered = .established ∨ f.harmCausedToWorker = .negated →
      evalArt93UnqualifiedEmployer f .gatedByLaborRendered =
        evalArt93UnqualifiedEmployer f .independentOfLaborRendered) ∧
    DisagreeOn
      (fun f : Art93Facts => laborContractLaw2007EffectiveDate ≤ f.queryDate ∧ f.lacksLegalQualification = .established)
      (fun f =>
        match evalArt93UnqualifiedEmployer f .gatedByLaborRendered with
        | .assessed res => res.unitOrInvestorsDamagesForHarm = .established
        | _ => False)
      (fun f =>
        match evalArt93UnqualifiedEmployer f .independentOfLaborRendered with
        | .assessed res => res.unitOrInvestorsDamagesForHarm = .established
        | _ => False) := by
  have hNotLt08 : ¬ day < laborContractLaw2007EffectiveDate := by
    unfold laborContractLaw2007EffectiveDate laborDisputeInterp1EffectiveDate at *; omega
  have hNotLt21 : ¬ day < laborDisputeInterp1EffectiveDate := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro dPre r hLt; simp [evalArt93UnqualifiedEmployer, hLt]
  · intro r; simp [evalArt93UnqualifiedEmployer, hNotLt08]
  · intro r; simp [evalArt93UnqualifiedEmployer, hNotLt08]
  · simp [evalArt93UnqualifiedEmployer, hNotLt08, hNotLt21, FactStatus.and]
  · intro f hAgree
    unfold evalArt93UnqualifiedEmployer
    by_cases hLt : f.queryDate < laborContractLaw2007EffectiveDate
    · simp [hLt]
    · cases f.lacksLegalQualification with
      | negated => simp [hLt]
      | undetermined => simp [hLt]
      | established =>
          rcases hAgree with hLab | hHarm
          · simp [hLt, hLab]; cases f.harmCausedToWorker <;> simp [FactStatus.and]
          · simp [hLt, hHarm]; cases f.laborRendered <;> simp [FactStatus.and]
  · refine ⟨⟨laborContractLaw2007EffectiveDate, .established, .established, .negated, .established⟩,
            ⟨Nat.le_refl _, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
    · simp [evalArt93UnqualifiedEmployer]
    · simp [evalArt93UnqualifiedEmployer, FactStatus.and]

/-- 第 94 条输入事实（完整保留“发包的组织”、个人承包经营、违反本法规定招用与给劳动者造成损害四要件）。 -/
structure Art94Facts where
  queryDate : Nat
  contractingOutPartyIsOrg : FactStatus
  isPersonalContracting : FactStatus
  unlawfulHiring : FactStatus
  harmCausedToWorker : FactStatus
  deriving DecidableEq, Repr, Inhabited

/-- 第 94 条核验结果。 -/
inductive Art94Outcome where
  | outsideScope
  | pendingFact
  | assessed (orgAndContractorJointlyLiable : Bool)
  deriving DecidableEq, Repr, Inhabited

/-- 核验《劳动合同法》第 94 条个人承包经营违规招用致损连带责任（自 `2008-01-01` 起施行）。 -/
def evalArt94PersonalContracting (f : Art94Facts) : Art94Outcome :=
  if f.queryDate < laborContractLaw2007EffectiveDate then
    .outsideScope
  else
    let entry := f.contractingOutPartyIsOrg.and (f.isPersonalContracting.and f.unlawfulHiring)
    match entry with
    | .negated => .outsideScope
    | .undetermined => .pendingFact
    | .established =>
        match f.harmCausedToWorker with
        | .undetermined => .pendingFact
        | .negated => .assessed false
        | .established => .assessed true

/--
独立核验《劳动争议解释（一）》第 28 条共同当事人规则（自 `2021-01-01` 起施行）：
适用范围为“用人单位与其他平等主体之间的承包经营期间”发生争议并依法提起诉讼，不要求承包方为个人亦不要求招用本身违法（宽于《劳动合同法》第 94 条实体连带责任入口）。
-/
def evalInterp1Art28CoParties
    (queryDate : Nat)
    (equalSubjectContractingDisputeSued : FactStatus) : FactStatus :=
  if queryDate < laborDisputeInterp1EffectiveDate then
    .negated
  else
    equalSubjectContractingDisputeSued

/-- 第 94 条连带责任完整充要条件与《解释（一）》第 28 条独立共同当事人核验定理。 -/
theorem art94_and_interp1_art28_iff (f : Art94Facts) (day : Nat) (sued : FactStatus) :
    (evalArt94PersonalContracting f = .assessed true ↔
      laborContractLaw2007EffectiveDate ≤ f.queryDate ∧
      f.contractingOutPartyIsOrg = .established ∧
      f.isPersonalContracting = .established ∧
      f.unlawfulHiring = .established ∧
      f.harmCausedToWorker = .established) ∧
    (evalArt94PersonalContracting f = .outsideScope ↔
      f.queryDate < laborContractLaw2007EffectiveDate ∨
      f.contractingOutPartyIsOrg = .negated ∨
      f.isPersonalContracting = .negated ∨
      f.unlawfulHiring = .negated) ∧
    (evalInterp1Art28CoParties day sued = .established ↔
      laborDisputeInterp1EffectiveDate ≤ day ∧ sued = .established) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold evalArt94PersonalContracting
    by_cases hLt : f.queryDate < laborContractLaw2007EffectiveDate
    · simp [hLt]; omega
    · have hGe : laborContractLaw2007EffectiveDate ≤ f.queryDate := by omega
      cases f.contractingOutPartyIsOrg <;> cases f.isPersonalContracting <;>
        cases f.unlawfulHiring <;> cases f.harmCausedToWorker <;>
        simp [hLt, hGe, FactStatus.and]
  · unfold evalArt94PersonalContracting
    by_cases hLt : f.queryDate < laborContractLaw2007EffectiveDate
    · simp [hLt]
    · cases f.contractingOutPartyIsOrg <;> cases f.isPersonalContracting <;>
        cases f.unlawfulHiring <;> cases f.harmCausedToWorker <;>
        simp [hLt, FactStatus.and]
  · unfold evalInterp1Art28CoParties
    by_cases hLt : day < laborDisputeInterp1EffectiveDate
    · simp [hLt]; omega
    · have hGe : laborDisputeInterp1EffectiveDate ≤ day := by omega
      cases sued <;> simp [hLt, hGe]

/-! ### 2025《劳动争议司法解释（二）》（法释〔2025〕12 号，2025-09-01 施行）第 1、2 条用工主体责任 -/

/-- 《劳动争议解释（二）》第 1 条与第 2 条规制的两种违法外包/挂靠用工架构。 -/
inductive Interp2EmployingEntityPattern where
  | illegalSubcontractOrTransfer  -- 第 1 条：具备合法经营资格的承包人转包或者分包给不具备合法经营资格的组织或个人
  | unqualifiedAffiliation        -- 第 2 条：不具备合法经营资格的组织或个人挂靠具备合法经营资格的单位对外经营
  deriving DecidableEq, Repr, Inhabited

/-- 承担用工主体责任的具体对象。 -/
inductive EmployingEntityTarget where
  | qualifiedContractor      -- 第 1 条：具备合法经营资格的承包人
  | affiliatedQualifiedUnit  -- 第 2 条：被挂靠的具备合法经营资格的单位
  deriving DecidableEq, Repr, Inhabited

/-- 《解释（二）》第 1、2 条原文对直接劳动关系的规范效力定位：条文本身仅确立用工主体责任，对是否独立存在事实劳动关系保持沉默（既不凭第 1、2 条径行推定成立，亦不排除依第 3 条等实际用工管理要件另行独立确认）。 -/
inductive DirectLaborRelationEffect where
  | silentNeitherEstablishedNorPrecludedByArt1Or2Alone
  deriving DecidableEq, Repr, Inhabited

/-- 《劳动争议解释（二）》第 1、2 条输入事实（严格贴合原文：`招用的劳动者`、`劳动者请求确认`、`认定工伤后` 及第 30 条借用营业执照独立要件）。 -/
structure Interp2Art1Or2Facts where
  queryDate : Nat
  pattern : Interp2EmployingEntityPattern
  upperUnitQualified : FactStatus
  lowerRecruiterUnqualified : FactStatus
  hiredByLowerRecruiter : FactStatus
  workerRequestedEmployingResponsibility : FactStatus
  workInjuryRecognized : FactStatus
  borrowedBusinessLicenseUnderInterp1Art30 : FactStatus
  deriving DecidableEq, Repr, Inhabited

/--
《劳动争议解释（二）》第 1、2 条核验结论（覆盖“支付劳动报酬、认定工伤后的工伤保险待遇等责任”）：
- 严格区分**用工主体责任**与**直接劳动关系**（`directLaborRelationEffect := .silentNeitherEstablishedNorPrecludedByArt1Or2Alone`）；
- 严格分立**劳动报酬请求支持**与以“认定工伤后”为三值前置事实的**工伤保险待遇请求支持**（`workInjuryBenefitClaimSupported : FactStatus`）；
- 对第 2 条挂靠情形，仅当同时核实《解释（一）》第 30 条规定的“无照/吊销/过期用人单位借用他人营业执照经营”（`borrowedBusinessLicenseUnderInterp1Art30 = .established`）时，`jointPartiesUnderInterp1Art30` 方为 `.established`，绝不将自然人挂靠或单纯借用行业资质强行并入第 30 条。
-/
structure Interp2EmployingEntityResult where
  responsibleUnit : EmployingEntityTarget
  employingEntityResponsibilitySupported : Bool
  directLaborRelationEffect : DirectLaborRelationEffect
  remunerationClaimSupported : Bool
  workInjuryBenefitClaimSupported : FactStatus
  jointPartiesUnderInterp1Art30 : FactStatus
  deriving DecidableEq, Repr, Inhabited

inductive Interp2Art1Or2Outcome where
  | outsideScope
  | pendingFact
  | supported (res : Interp2EmployingEntityResult)
  deriving DecidableEq, Repr, Inhabited

/-- 核验 2025《劳动争议解释（二）》第 1、2 条用工主体责任（依第 21 条自 `2025-09-01` 起施行）。 -/
def evalInterp2EmployingEntityLiability (f : Interp2Art1Or2Facts) : Interp2Art1Or2Outcome :=
  if f.queryDate < laborDisputeInterp2EffectiveDate then
    .outsideScope
  else
    let entry :=
      f.upperUnitQualified.and
        (f.lowerRecruiterUnqualified.and
          (f.hiredByLowerRecruiter.and f.workerRequestedEmployingResponsibility))
    match entry with
    | .negated => .outsideScope
    | .undetermined => .pendingFact
    | .established =>
        let target := match f.pattern with
          | .illegalSubcontractOrTransfer => .qualifiedContractor
          | .unqualifiedAffiliation => .affiliatedQualifiedUnit
        let art30Joint := match f.pattern with
          | .illegalSubcontractOrTransfer => .negated
          | .unqualifiedAffiliation => f.borrowedBusinessLicenseUnderInterp1Art30
        .supported
          { responsibleUnit := target
            employingEntityResponsibilitySupported := true
            directLaborRelationEffect := .silentNeitherEstablishedNorPrecludedByArt1Or2Alone
            remunerationClaimSupported := true
            workInjuryBenefitClaimSupported := f.workInjuryRecognized
            jointPartiesUnderInterp1Art30 := art30Joint }

/-- 《劳动争议解释（二）》第 1、2 条完整充要条件（`.outsideScope` / `.pendingFact` / `.supported`）、工伤认定三值门禁与第 30 条借照限定定理。 -/
theorem interp2_art1_art2_iff_and_gates (f : Interp2Art1Or2Facts) :
    (evalInterp2EmployingEntityLiability f = .outsideScope ↔
      f.queryDate < laborDisputeInterp2EffectiveDate ∨
      f.upperUnitQualified = .negated ∨
      f.lowerRecruiterUnqualified = .negated ∨
      f.hiredByLowerRecruiter = .negated ∨
      f.workerRequestedEmployingResponsibility = .negated) ∧
    (evalInterp2EmployingEntityLiability f = .pendingFact ↔
      laborDisputeInterp2EffectiveDate ≤ f.queryDate ∧
      f.upperUnitQualified ≠ .negated ∧
      f.lowerRecruiterUnqualified ≠ .negated ∧
      f.hiredByLowerRecruiter ≠ .negated ∧
      f.workerRequestedEmployingResponsibility ≠ .negated ∧
      (f.upperUnitQualified = .undetermined ∨
       f.lowerRecruiterUnqualified = .undetermined ∨
       f.hiredByLowerRecruiter = .undetermined ∨
       f.workerRequestedEmployingResponsibility = .undetermined)) ∧
    laborDisputeInterp1EffectiveDate ≤ laborDisputeInterp2EffectiveDate ∧
    (∀ day wi lic, laborDisputeInterp2EffectiveDate ≤ day →
      evalInterp2EmployingEntityLiability
        ⟨day, .illegalSubcontractOrTransfer, .established, .established, .established, .established, wi, lic⟩ =
        .supported
          { responsibleUnit := .qualifiedContractor
            employingEntityResponsibilitySupported := true
            directLaborRelationEffect := .silentNeitherEstablishedNorPrecludedByArt1Or2Alone
            remunerationClaimSupported := true
            workInjuryBenefitClaimSupported := wi
            jointPartiesUnderInterp1Art30 := .negated } ∧
      evalInterp2EmployingEntityLiability
        ⟨day, .unqualifiedAffiliation, .established, .established, .established, .established, wi, lic⟩ =
        .supported
          { responsibleUnit := .affiliatedQualifiedUnit
            employingEntityResponsibilitySupported := true
            directLaborRelationEffect := .silentNeitherEstablishedNorPrecludedByArt1Or2Alone
            remunerationClaimSupported := true
            workInjuryBenefitClaimSupported := wi
            jointPartiesUnderInterp1Art30 := lic }) := by
  refine ⟨?_, ?_, by decide, ?_⟩
  · unfold evalInterp2EmployingEntityLiability
    by_cases hLt : f.queryDate < laborDisputeInterp2EffectiveDate
    · simp [hLt]
    · cases f.upperUnitQualified <;> cases f.lowerRecruiterUnqualified <;>
        cases f.hiredByLowerRecruiter <;> cases f.workerRequestedEmployingResponsibility <;>
        simp [hLt, FactStatus.and]
  · unfold evalInterp2EmployingEntityLiability
    by_cases hLt : f.queryDate < laborDisputeInterp2EffectiveDate
    · simp [hLt]; omega
    · have hGe : laborDisputeInterp2EffectiveDate ≤ f.queryDate := by omega
      cases f.upperUnitQualified <;> cases f.lowerRecruiterUnqualified <;>
        cases f.hiredByLowerRecruiter <;> cases f.workerRequestedEmployingResponsibility <;>
        simp [hLt, hGe, FactStatus.and]
  · intro day wi lic hEff
    have hNotLt : ¬ day < laborDisputeInterp2EffectiveDate := by omega
    constructor <;> simp [evalInterp2EmployingEntityLiability, hNotLt, FactStatus.and]

end CnLaw.Semantics.LaborContractLiability
