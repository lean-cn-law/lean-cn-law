import CnLaw.Kernel.Interpretation
import CnLaw.Kernel.LawSource

/-!
# 全国 300 部现行法律规范张力全量清扫：四项跨部门典型张力的 Lean 4 形式化与现行法对照

本模块基于对全国 300 部现行法律逐条规范库导出的全部 2,079 组同主体张力候选的系统筛查，
精选仓库既有 770 项复核总清单尚未收录、且官方逐字全文均已核对的**四项横跨民法商法、
社会法与诉讼程序法的典型规范张力**，在纯 Lean 4.36.0 内核中给出精确规则建模、
全称量化定理、非空可达反例见证、正常无冲突对照，以及基于 `CnLaw.Kernel.Interpretation`
与 `CnLaw.Kernel.LawSource` 的现行规则 / 竞争解释分层对照：

1. **《公司法》（2023 修订，2024-07-01 施行）第 224 条第 3 款 × 第 225 条第 1 款**（`corpus/company_law.md`）：
   简易减资弥补亏损中，无“全体股东另有约定”时，“同比例减少出资额”与“不得免除股东缴纳出资义务”
   在实缴比例不对称且亏损超限时形成纯算术死锁；明示将“全体股东另有约定”这一**法定例外**
   （`unanimousAgreement = true`，直接有解）与无特约情形下“学理主张第 225 条自身构成定向减资例外”的
   **开放解释分歧**（`unanimousAgreement = false`）严格分轨，并附仅翻转 `unanimousAgreement` 字段的回归检验。
2. **《劳动合同法》（2012 修正，2013-07-01 施行）第 21 条 × 第 40 条第（三）项**（`corpus/labor_contract_law.md`）：
   第 21 条试用期解雇封闭列举仅含“第 39 条和第 40 条第一项、第二项”，字面漏列第 40 条第（三）项客观情势重大变化，
   导致字面读法下出现“正式员工可解除、试用期员工反不得解除”的反向保护倒挂；同步以 `Interpretation` 并列字面读法与举重以明轻体系读法。
3. **《刑事诉讼法》（2018 修正，2018-10-26 施行）第 236 条第 2 款 × 第 238 条 × 第 239 条，衔接最高法刑诉法解释（法释〔2021〕1 号，2021-03-01 施行）第 405 条、第 406 条**：
   明确区分两层对象——① **剥离司法解释后的孤立成文法字面张力**：单读刑诉法第 236 条第 2 款与第 238 条在重审程序违法时无字面出口；
   ② **现行法权威规则**：最高法刑诉法解释第 406 条已直接规定，原审在重审过程中有刑诉法第 238 条情形之一，或者违反第 239 条规定的，
   二审应当裁定撤销原判、发回重新审判，从而已由有权司法解释解决该程序违法出口（非现行法无解死锁），
   仅在两项程序违法均不存在时受第 236 条第 2 款与第 405 条约束不得再因事实不清/证据不足发回。模块直接绑定第 405/406 条法源，
   分别刻画第 238 条与第 239 条独立触发，并完成全部三项现行法回归。
4. **《民法典》（2020 通过，2021-01-01 施行）第 409 条第 1 款 × 第 422 条**（`corpus/civil_code_property.md`）：
   同章普通抵押权变更（第 409 条第 1 款）明文允许经其他抵押权人书面同意后对其他抵押权人产生不利影响，
   而最高额抵押权变更（第 422 条）字面漏列“未经其他抵押权人书面同意的”但书；同步并列字面禁止读法与体系参照第 409 条读法。

全部证明严格遵守纯内核准则：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零顶层 `set_option maxRecDepth`、零自定义 `axiom`，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。全部结论均作为待法学专家复核的规范张力与现行法对照，
不替代人类法学定性。
-/

namespace CnLaw.Findings.NationalTensionDiscoveries

open CnLaw.Interpretation
open CnLaw.LawSource

/-!
## 一、《公司法》（2023 修订）第 224 条第 3 款 × 第 225 条第 1 款：
简易减资弥补亏损无特约时的算术死锁与“全体股东另有约定”法定例外分轨
-/

/-- 两人有限责任公司简易减资弥补亏损场景（所有金额以精确整数“分”计）。
- `subA` / `subB`：甲、乙两名股东各自认缴出资额（分），要求 `subA > 0`、`subB > 0`；
- `paidA` / `paidB`：甲、乙已实缴出资额（分），满足 `paidA ≤ subA`、`paidB ≤ subB`；
- `lossFen`：经公积金弥补后拟通过第 225 条简易减资弥补的亏损额（分），要求 `lossFen > 0`；
- `unanimousAgreement`：是否存在第 224 条第 3 款后段所称“有限责任公司全体股东另有约定”。 -/
structure SimpleReductionCase where
  subA : Nat
  paidA : Nat
  subB : Nat
  paidB : Nat
  lossFen : Nat
  unanimousAgreement : Bool
  deriving DecidableEq, Repr

/-- 合法输入约束：双股东均认缴正出资、实缴不超过认缴、拟弥补亏损为正且不超过总实缴资本。 -/
def SimpleReductionCase.valid (c : SimpleReductionCase) : Prop :=
  0 < c.subA ∧ c.paidA ≤ c.subA ∧
  0 < c.subB ∧ c.paidB ≤ c.subB ∧
  0 < c.lossFen ∧ c.lossFen ≤ c.paidA + c.paidB

/-- 减资分配方案 `(redA, redB)`（单位：分）满足《公司法》第 225 条第 1 款核心约束：
总减资额恰好弥补亏损 `lossFen`，且不免除任一股东未缴出资义务（即每名股东减少的认缴出资额
均不超过其已实缴出资额：`redA ≤ paidA` 且 `redB ≤ paidB`，因任何超过 `paid` 的认缴额扣减
必然直接减少其未缴出资 `sub - paid`）。 -/
def satisfiesArt225NoUnpaidWaiver (c : SimpleReductionCase) (redA redB : Nat) : Prop :=
  redA + redB = c.lossFen ∧ redA ≤ c.paidA ∧ redB ≤ c.paidB

/-- 减资分配方案 `(redA, redB)` 严格满足《公司法》第 224 条第 3 款前段“同比例减少出资额”
（采用精确整数交叉相乘 `redA * subB = redB * subA`，杜绝浮点舍入误差）。 -/
def satisfiesArt224ProRata (c : SimpleReductionCase) (redA redB : Nat) : Prop :=
  redA * c.subB = redB * c.subA

/-- 默认无全体股东另有约定情形下，同时满足第 224 条第 3 款同比例与第 225 条第 1 款不免除未缴出资的解。 -/
def literalJointSolution (c : SimpleReductionCase) (redA redB : Nat) : Prop :=
  satisfiesArt225NoUnpaidWaiver c redA redB ∧ satisfiesArt224ProRata c redA redB

/-- 完整成文法可解性判定（显式纳入第 224 条第 3 款“全体股东另有约定”法定例外）：
- 若 `unanimousAgreement = true`，直接依第 224 条第 3 款明示法定例外排除同比例要求，仅须满足第 225 条第 1 款不得免除未缴出资；
- 若 `unanimousAgreement = false`，按默认字面同时受第 224 条第 3 款同比例与第 225 条第 1 款约束。 -/
def companyArt224_225_statutorySolvable (c : SimpleReductionCase) : Prop :=
  if c.unanimousAgreement then
    ∃ redA redB : Nat, satisfiesArt225NoUnpaidWaiver c redA redB
  else
    ∃ redA redB : Nat, literalJointSolution c redA redB

/-- 算术死锁全称定理（第 224 条第 3 款 × 第 225 条第 1 款）：
当股东乙实缴比例低于所需减资比例（精确刻画为 `paidB * (subA + subB) < lossFen * subB`）时，
不存在任何自然数减资方案 `(redA, redB)` 同时满足第 224 条第 3 款同比例减资与第 225 条第 1 款
不得免除未缴出资义务。 -/
theorem company_art224_art225_asymmetric_paid_deadlock
    (c : SimpleReductionCase)
    (hExceed : c.paidB * (c.subA + c.subB) < c.lossFen * c.subB) :
    ∀ redA redB : Nat, ¬ literalJointSolution c redA redB := by
  intro redA redB hSol
  rcases hSol with ⟨⟨hSum, _, hPaidB⟩, hProp⟩
  have h1 : redB * (c.subA + c.subB) = (redA + redB) * c.subB := by
    calc
      redB * (c.subA + c.subB) = redB * c.subA + redB * c.subB := Nat.mul_add redB c.subA c.subB
      _ = redA * c.subB + redB * c.subB := by rw [← hProp]
      _ = (redA + redB) * c.subB := (Nat.add_mul redA redB c.subB).symm
  rw [hSum] at h1
  have h2 : redB * (c.subA + c.subB) ≤ c.paidB * (c.subA + c.subB) :=
    Nat.mul_le_mul_right (c.subA + c.subB) hPaidB
  omega

/-- 典型实务反例见证（无全体股东另有约定）：注册资本 100 万元（甲乙各认缴 50 万元 = `50_000_000` 分），
甲全额实缴 50 万元、乙实缴 0 元（未缴 50 万元），公司累计亏损 40 万元（`40_000_000` 分）。 -/
def companyAsymmetricWitness : SimpleReductionCase :=
  { subA := 50_000_000
    paidA := 50_000_000
    subB := 50_000_000
    paidB := 0
    lossFen := 40_000_000
    unanimousAgreement := false }

/-- 仅翻转 `unanimousAgreement` 为 `true` 的最小对照见证（其余资本与亏损字段完全不变）。 -/
def companyAsymmetricWithUnanimous : SimpleReductionCase :=
  { companyAsymmetricWitness with unanimousAgreement := true }

theorem company_art224_art225_witness_valid_and_deadlocked :
    companyAsymmetricWitness.valid ∧
    (∀ redA redB : Nat, ¬ literalJointSolution companyAsymmetricWitness redA redB) := by
  refine ⟨?_, ?_⟩
  · simp [SimpleReductionCase.valid, companyAsymmetricWitness]
  · apply company_art224_art225_asymmetric_paid_deadlock
    simp [companyAsymmetricWitness]

/-- 正常无冲突对照：当甲、乙按同等比例各实缴 25 万元（均 `25_000_000` 分）且亏损 40 万元时，
甲乙各减资 20 万元（`20_000_000` 分）同时满足第 224 条第 3 款同比例与第 225 条第 1 款不免除未缴出资。 -/
def companySymmetricControl : SimpleReductionCase :=
  { subA := 50_000_000
    paidA := 25_000_000
    subB := 50_000_000
    paidB := 25_000_000
    lossFen := 40_000_000
    unanimousAgreement := false }

theorem company_art224_art225_symmetric_control_solvable :
    companySymmetricControl.valid ∧
    literalJointSolution companySymmetricControl 20_000_000 20_000_000 := by
  simp [SimpleReductionCase.valid, literalJointSolution, satisfiesArt225NoUnpaidWaiver,
    satisfiesArt224ProRata, companySymmetricControl]

/-- 依第 224 条第 3 款“全体股东另有约定”明示法定例外突破同比例限制的恒有解定理：
在满足 `valid` 且 `unanimousAgreement = true` 时，完整成文法规则恒存在合法方案（无需依赖学理扩张）。 -/
theorem company_art224_unanimous_override_always_solvable
    (c : SimpleReductionCase)
    (hValid : c.valid)
    (hUnan : c.unanimousAgreement = true) :
    companyArt224_225_statutorySolvable c ∧
    ∃ redA redB : Nat, satisfiesArt225NoUnpaidWaiver c redA redB := by
  rcases hValid with ⟨_, _, _, _, _, hBound⟩
  have hEx : ∃ redA redB : Nat, satisfiesArt225NoUnpaidWaiver c redA redB := by
    refine ⟨min c.lossFen c.paidA, c.lossFen - min c.lossFen c.paidA, ?_⟩
    unfold satisfiesArt225NoUnpaidWaiver
    omega
  exact ⟨by simpa [companyArt224_225_statutorySolvable, hUnan] using hEx, hEx⟩

/-- 候选 1（无全体股东另有约定时的默认同比例口径）：
适用域严格限定为 `valid c ∧ c.unanimousAgreement = false`，不越界覆盖已有全体股东约定的情形。 -/
def companyArt225DefaultCand : Candidate SimpleReductionCase :=
  { id := "company-art224-225-pro-rata-default"
    provisionId := "cn_03_007:224(3)+225(1)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国公司法（2023年修订）第224条第3款、第225条第1款"
               effectiveDate := some 20240701
               scopeNote := "仅适用于未达成全体股东另有约定（unanimousAgreement = false）时的默认同比例口径" }
    status := .admissibleOpen
    applies := fun c => SimpleReductionCase.valid c ∧ c.unanimousAgreement = false
    holds := fun c => ∃ redA redB, literalJointSolution c redA redB }

/-- 候选 2（第 224 条第 3 款“全体股东另有约定”明示法定例外）：
属于制定法明文确定的可执行例外路径，仅适用于 `valid c ∧ c.unanimousAgreement = true`，
与尚待证成的“第 225 条自身构成无特约定向减资例外”学理扩张严格分轨。 -/
def companyArt224UnanimousStatutoryCand : Candidate SimpleReductionCase :=
  { id := "company-art224-unanimous-agreement-statutory-exception"
    provisionId := "cn_03_007:224(3)+225(1)"
    methods := [.literal, .systematic]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国公司法（2023年修订）第224条第3款后段（有限责任公司全体股东另有约定）、第225条第1款"
               effectiveDate := some 20240701
               scopeNote := "仅适用于全体股东明确另有约定（unanimousAgreement = true）的明示法定例外路径" }
    status := .activeAuthoritative
    applies := fun c => SimpleReductionCase.valid c ∧ c.unanimousAgreement = true
    holds := fun c => ∃ redA redB, satisfiesArt225NoUnpaidWaiver c redA redB }

/-- 候选 3（无特约情形下的开放学理扩张读法）：
仅在未达成全体股东另有约定（`unanimousAgreement = false`）时，探讨第 225 条第 1 款本身是否构成
第 224 条第 3 款“法律另有规定”的定向核减实缴出资例外。 -/
def companyArt225DoctrinalPaidOnlyCand : Candidate SimpleReductionCase :=
  { id := "company-art224-225-doctrinal-paid-only-without-unanimous"
    provisionId := "cn_03_007:224(3)+225(1)"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "学理体系读法：无全体股东另有约定时，将第225条第1款解释为第224条第3款“法律另有规定”之定向核减实缴例外"
               effectiveDate := some 20240701
               scopeNote := "仅适用于 unanimousAgreement = false 的未决学理争议，不与第224条第3款明示全体股东约定例外混淆" }
    status := .admissibleOpen
    applies := fun c => SimpleReductionCase.valid c ∧ c.unanimousAgreement = false
    holds := fun c => ∃ redA redB, satisfiesArt225NoUnpaidWaiver c redA redB }

/-- 仅翻转 `unanimousAgreement` 布尔字段的回归证明：
- `unanimousAgreement = false`（`companyAsymmetricWitness`）：默认候选适用、法定特约例外不适用、完整成文法规则无解；
- 仅翻转 `unanimousAgreement := true`（`companyAsymmetricWithUnanimous`）：默认候选与无特约学理扩张均失效（不再误判无解），
  明示法定例外候选适用、完整成文法规则有解（定向核减甲 40 万元、乙 0 元），且现行规则集在 2026-12-25 给出唯一肯定结论。 -/
theorem company_art224_art225_unanimous_toggle_regression :
    (companyArt225DefaultCand.applies companyAsymmetricWitness ∧
      ¬ companyArt224UnanimousStatutoryCand.applies companyAsymmetricWitness ∧
      ¬ companyArt224_225_statutorySolvable companyAsymmetricWitness) ∧
    (¬ companyArt225DefaultCand.applies companyAsymmetricWithUnanimous ∧
      ¬ companyArt225DoctrinalPaidOnlyCand.applies companyAsymmetricWithUnanimous ∧
      companyArt224UnanimousStatutoryCand.applies companyAsymmetricWithUnanimous ∧
      companyArt224_225_statutorySolvable companyAsymmetricWithUnanimous ∧
      ConclusionAt
        [companyArt225DefaultCand, companyArt224UnanimousStatutoryCand, companyArt225DoctrinalPaidOnlyCand]
        20261225 companyAsymmetricWithUnanimous True) := by
  have hWitValid : companyAsymmetricWitness.valid :=
    company_art224_art225_witness_valid_and_deadlocked.1
  have hUnanValid : companyAsymmetricWithUnanimous.valid := by
    simp [SimpleReductionCase.valid, companyAsymmetricWithUnanimous, companyAsymmetricWitness]
  have hUnanSol : ∃ redA redB : Nat, satisfiesArt225NoUnpaidWaiver companyAsymmetricWithUnanimous redA redB := by
    refine ⟨40_000_000, 0, ?_⟩
    simp [satisfiesArt225NoUnpaidWaiver, companyAsymmetricWithUnanimous, companyAsymmetricWitness]
  refine ⟨⟨⟨hWitValid, rfl⟩, ?_, ?_⟩, ?_, ?_, ⟨hUnanValid, rfl⟩, ?_, ?_⟩
  · intro h
    exact Bool.noConfusion h.2
  · intro hSol
    rcases hSol with ⟨redA, redB, hLit⟩
    exact company_art224_art225_witness_valid_and_deadlocked.2 redA redB hLit
  · intro h
    exact Bool.noConfusion h.2
  · intro h
    exact Bool.noConfusion h.2
  · simpa [companyArt224_225_statutorySolvable, companyAsymmetricWithUnanimous] using hUnanSol
  · refine ⟨⟨companyArt224UnanimousStatutoryCand, by simp, ?_⟩, ?_⟩
    · refine ⟨rfl, ?_, ⟨hUnanValid, rfl⟩⟩
      decide
    · intro cand hMem hElig
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
      rcases hMem with rfl | rfl | rfl
      · exact False.elim (Bool.noConfusion hElig.2.2.2)
      · exact ⟨fun _ => trivial, fun _ => hUnanSol⟩
      · exact False.elim (Bool.noConfusion hElig.2.2.2)

/-- 无全体股东另有约定域（`valid c ∧ unanimousAgreement = false`）上的开放解释分歧：
默认同比例读法与无特约学理定向核减实缴读法在非对称实缴见证上给出相反结论。 -/
theorem company_art224_art225_interpretations_disagree :
    DisagreeOn (fun c => SimpleReductionCase.valid c ∧ c.unanimousAgreement = false)
      companyArt225DefaultCand.holds companyArt225DoctrinalPaidOnlyCand.holds := by
  refine ⟨companyAsymmetricWitness, ⟨company_art224_art225_witness_valid_and_deadlocked.1, rfl⟩, Or.inr ⟨?_, ?_⟩⟩
  · refine ⟨40_000_000, 0, ?_⟩
    simp [satisfiesArt225NoUnpaidWaiver, companyAsymmetricWitness]
  · intro ⟨redA, redB, hSol⟩
    exact company_art224_art225_witness_valid_and_deadlocked.2 redA redB hSol

/-!
## 二、《劳动合同法》（2012 修正）第 21 条 × 第 40 条第（三）项：
试用期解雇封闭列举遗漏客观情势重大变化造成的“反向强保护”倒挂
-/

/-- 劳动合同单方解除事实快照（聚焦第 21 条与第 40 条衔接；裁量性前置事实留作外部输入）。 -/
structure ProbationDismissalCase where
  inProbation : Bool
  art39Ground : Bool        -- 第39条过失性辞退事由（含试用期不符合录用条件）
  art40Item1Medical : Bool  -- 第40条第（一）项：医疗期满不能胜任
  art40Item2Incomp : Bool   -- 第40条第（二）项：培训或调岗后仍不能胜任
  art40Item3ObjChange : Bool -- 第40条第（三）项：客观情况发生重大变化且协商变更未果
  noticeOrLieuPaid : Bool   -- 第40条程序前提：提前30日书面通知或额外支付1个月工资
  art42Protected : Bool     -- 第42条禁止依第40条解除的法定保护情形（如孕期/医疗期内等）
  deriving DecidableEq, Repr

/-- 非试用期常规员工可依第 39 条或第 40 条解除的条件（已排除第 42 条保护情形）。 -/
def regularCanDismiss (c : ProbationDismissalCase) : Bool :=
  c.art39Ground ||
  (!c.art42Protected && c.noticeOrLieuPaid &&
    (c.art40Item1Medical || c.art40Item2Incomp || c.art40Item3ObjChange))

/-- 第 21 条字面闭合列举读法：试用期中仅在具备第 39 条或第 40 条第（一）（二）项时允许解除，
漏列第 40 条第（三）项客观情势重大变化。 -/
def literalCanDismiss (c : ProbationDismissalCase) : Bool :=
  if c.inProbation then
    c.art39Ground ||
    (!c.art42Protected && c.noticeOrLieuPaid &&
      (c.art40Item1Medical || c.art40Item2Incomp))
  else
    regularCanDismiss c

/-- 体系/当然解释（举重以明轻）或修法补齐读法：试用期中同步覆盖第 40 条第（三）项客观情势重大变化。 -/
def systematicCanDismiss (c : ProbationDismissalCase) : Bool :=
  regularCanDismiss c

/-- 全称倒挂定理（字面闭合列举读法）：
凡仅满足第 40 条第（三）项客观情势重大变化（已履行提前通知或代通知金、无第 42 条保护、
且无第 39 条或第 40 条第 1–2 项事由）的劳动者，同一部门裁撤下正式员工可依法解除，
试用期员工按第 21 条字面反被反向禁止解除。 -/
theorem labor_art21_art40_item3_reverse_protection_inversion
    (c : ProbationDismissalCase)
    (hNo39 : c.art39Ground = false)
    (hNo1 : c.art40Item1Medical = false)
    (hNo2 : c.art40Item2Incomp = false)
    (hItem3 : c.art40Item3ObjChange = true)
    (hNotice : c.noticeOrLieuPaid = true)
    (hNo42 : c.art42Protected = false) :
    literalCanDismiss { c with inProbation := false } = true ∧
    literalCanDismiss { c with inProbation := true } = false := by
  simp [literalCanDismiss, regularCanDismiss, hNo39, hNo1, hNo2, hItem3, hNotice, hNo42]

/-- 正常无冲突对照：若劳动者具备第 40 条第（二）项（培训调岗仍不能胜任）或第 39 条事由，
试用期与正式员工在字面读法与体系读法下完全一致。 -/
theorem labor_art21_art40_item2_no_inversion
    (c : ProbationDismissalCase)
    (hItem2 : c.art40Item2Incomp = true)
    (hNotice : c.noticeOrLieuPaid = true)
    (hNo42 : c.art42Protected = false) :
    literalCanDismiss { c with inProbation := false } = true ∧
    literalCanDismiss { c with inProbation := true } = true := by
  simp [literalCanDismiss, regularCanDismiss, hItem2, hNotice, hNo42]

/-- 修法/体系补丁单调性定理：将第 40 条第（三）项纳入试用期解雇允许范围后，
对任意事实组合，不存在“正式员工可解除、试用期员工反不可解除”的反向倒挂。 -/
theorem labor_art21_patched_no_reverse_protection (c : ProbationDismissalCase) :
    systematicCanDismiss { c with inProbation := false } =
    systematicCanDismiss { c with inProbation := true } := by
  simp [systematicCanDismiss, regularCanDismiss]

/-- 多解释并列候选（`CnLaw.Interpretation`）：字面闭合列举 vs 举重以明轻体系读法。 -/
def laborArt21LiteralCand : Candidate ProbationDismissalCase :=
  { id := "labor-art21-literal-closed-list"
    provisionId := "cn_06_018:21+40(3)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国劳动合同法（2012年修正）第21条、第40条"
               effectiveDate := some 20130701
               scopeNote := "严格按第21条仅列举“第三十九条和第四十条第一项、第二项”字面解释" }
    status := .admissibleOpen
    applies := fun c => c.inProbation = true
    holds := fun c => literalCanDismiss c = true }

def laborArt21SystematicCand : Candidate ProbationDismissalCase :=
  { id := "labor-art21-a-fortiori-systematic"
    provisionId := "cn_06_018:21+40(3)"
    methods := [.systematic, .purposive, .custom "当然解释（举重以明轻）"]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "学理与实务体系读法：试用期客观情势重大变化参照第40条第3项解除"
               effectiveDate := some 20130701
               scopeNote := "待最高法劳动争议司法解释或立法修订明示" }
    status := .admissibleOpen
    applies := fun c => c.inProbation = true
    holds := fun c => systematicCanDismiss c = true }

theorem labor_art21_art40_interpretations_disagree :
    DisagreeOn (fun c => c.inProbation = true)
      laborArt21LiteralCand.holds laborArt21SystematicCand.holds := by
  refine ⟨{ inProbation := true
            art39Ground := false
            art40Item1Medical := false
            art40Item2Incomp := false
            art40Item3ObjChange := true
            noticeOrLieuPaid := true
            art42Protected := false }, rfl, Or.inr ⟨?_, ?_⟩⟩
  · simp [laborArt21SystematicCand, systematicCanDismiss, regularCanDismiss]
  · simp [laborArt21LiteralCand, literalCanDismiss]

/-!
## 三、《刑事诉讼法》（2018 修正）第 236 条第 2 款 × 第 238 条 × 第 239 条，
衔接最高法刑诉法解释（法释〔2021〕1 号）第 405 条、第 406 条：
区分“剥离司法解释后的孤立成文法字面张力”与“现行法司法解释权威规则”
-/

/-- 直接法源绑定：最高人民法院《关于适用〈中华人民共和国刑事诉讼法〉的解释》（法释〔2021〕1 号，
2021-01-26 发布，2021-03-01 施行）第 405 条（复用全仓既有待登记键 `spc-criminal-procedure-2021`）。 -/
def spcCrimProc2021Art405Source : SourceText :=
  ⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
    "2021-03-01", ArticleId.ordinary 405, "1"⟩,
   "原判事实不清、证据不足，第二审人民法院发回重新审判的案件，原审人民法院重新作出判决后，被告人上诉或者人民检察院抗诉的，第二审人民法院应当依法作出判决、裁定，不得再发回重新审判。"⟩

/-- 直接法源绑定：最高人民法院《关于适用〈中华人民共和国刑事诉讼法〉的解释》（法释〔2021〕1 号，
2021-01-26 发布，2021-03-01 施行）第 406 条，将第 238 条情形与违反第 239 条并列为独立再发回触发条件。 -/
def spcCrimProc2021Art406Source : SourceText :=
  ⟨⟨.pending "spc-criminal-procedure-2021" "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释",
    "2021-03-01", ArticleId.ordinary 406, "1"⟩,
   "第二审人民法院发现原审人民法院在重新审判过程中，有刑事诉讼法第二百三十八条规定的情形之一，或者违反第二百三十九条规定的，应当裁定撤销原判，发回重新审判。"⟩

/-- 现行法溯源说明（绑定第 406 条主法源及第 405 条、刑诉法第 236/238/239 条配套依据）。 -/
def crimProcSpcArt406Reading : Reading SourceText :=
  { source := spcCrimProc2021Art406Source
    methods := [.literal, .systematic]
    supporting := [
      ⟨spcCrimProc2021Art405Source, .authoritativeInterpretation,
        "法释〔2021〕1号第405条重申事实不清、证据不足发回重审后再上诉/抗诉不得再发回。"⟩,
      ⟨SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (ArticleId.ordinary 236) "2"
        "原审人民法院对于发回重新审判的案件作出判决后，被告人提出上诉或者人民检察院提出抗诉的，第二审人民法院应当依法作出判决或者裁定，不得再发回原审人民法院重新审判。",
        .relatedProvision, "刑诉法第236条第2款。"⟩,
      ⟨SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (ArticleId.ordinary 238) "1"
        "第二审人民法院发现第一审人民法院的审理有下列违反法律规定的诉讼程序的情形之一的，应当裁定撤销原判，发回原审人民法院重新审判：",
        .relatedProvision, "刑诉法第238条严重程序违法强制发回。"⟩,
      ⟨SourceText.inEdition ⟨"cn_09_001", "2018-10-26"⟩ (ArticleId.ordinary 239) "1"
        "原审人民法院对于发回重新审判的案件，应当另行组成合议庭，依照第一审程序进行审判。对于重新审判后的判决，依照本法第二百二十七条、第二百二十八条、第二百二十九条的规定可以上诉、抗诉。",
        .relatedProvision, "刑诉法第239条重审另行组成合议庭及一审程序规则（第406条将其单列为独立触发）。"⟩]
    conclusion := "发回重审后再次上诉/抗诉，凡重审过程存在刑诉法第238条情形之一，或者单独违反第239条的，均应依第406条撤销原判、发回重审；两项程序违法均不存在的，依第236条第2款及第405条不得再作事实不清、证据不足发回。"
    scopeNote := "仅刻画现行法（2021-03-01 施行法释〔2021〕1号后）对发回重审后再上诉程序违法的出口规则；与剥离司法解释后的孤立刑诉法字面张力严格分离。"
    externalFacts := ["案件是否系依刑诉法第236条第1款第3项发回重审后的再次上诉/抗诉；重审是否具有第238条情形之一；重审是否违反第239条。"] }

/-- 刑事二审裁判出口分类。 -/
inductive CriminalSecondInstanceOutcome where
  | affirmOrModify   -- 维持原判或依法改判（不发回重审）
  | remandForRetrial -- 裁定撤销原判、发回原审人民法院重新审判
  deriving DecidableEq, Repr

/-- 刑事二审上诉/抗诉案件事实状态：
将刑诉法第 238 条严重程序违法与违反第 239 条（如未另行组成合议庭）作为**两个独立触发字段**分别刻画，
不把第 239 条仅当作第 238 条的示例折叠。 -/
structure CriminalRemandAppealCase where
  isPostArt236Item3Remand : Bool   -- 是否系依照第236条第1款第（三）项发回重审后的再次上诉/抗诉
  hasArt238ProceduralDefect : Bool -- 原审重审过程中是否存在刑诉法第238条规定的严重程序违法情形之一
  violatesArt239RetrialRule : Bool -- 原审重审过程中是否违反刑诉法第239条规定（如未另行组成合议庭）
  deriving DecidableEq, Repr

/-! ### 3.1 剥离司法解释后的孤立成文法字面张力（研究对照对象，非现行法无合法出口） -/

/-- 孤立读取刑诉法第 236 条第 2 款（剥离最高法刑诉法解释第 406 条）：
若属依第 236 条第 1 款第（三）项发回重审后再上诉，字面禁止再发回重审。 -/
def respectsArt236Para2Isolated (c : CriminalRemandAppealCase) (o : CriminalSecondInstanceOutcome) : Prop :=
  c.isPostArt236Item3Remand = true → o ≠ .remandForRetrial

/-- 孤立读取刑诉法第 238 条（剥离最高法刑诉法解释第 406 条）：
若存在第 238 条严重违反法定诉讼程序情形，字面强制要求撤销原判、发回重审。 -/
def respectsArt238MandatoryIsolated (c : CriminalRemandAppealCase) (o : CriminalSecondInstanceOutcome) : Prop :=
  c.hasArt238ProceduralDefect = true → o = .remandForRetrial

/-- 剥离司法解释后的孤立成文法字面张力定理（明确界定为剥离司法解释的法条字面逻辑冲突，
不代表现行法无合法出口；现行法已由法释〔2021〕1 号第 406 条确立明确规则，见 3.2 节）：
若仅孤立并列刑诉法第 236 条第 2 款与第 238 条，在 `isPostArt236Item3Remand = true ∧ hasArt238ProceduralDefect = true`
情形下不存在同时满足两条字面约束的二审出口。 -/
theorem crimProc_art236_art238_isolated_statutory_deadlock
    (c : CriminalRemandAppealCase)
    (hPostRemand : c.isPostArt236Item3Remand = true)
    (hProcDefect : c.hasArt238ProceduralDefect = true) :
    ∀ o : CriminalSecondInstanceOutcome,
      ¬ (respectsArt236Para2Isolated c o ∧ respectsArt238MandatoryIsolated c o) := by
  intro o ⟨h236, h238⟩
  exact h236 hPostRemand (h238 hProcDefect)

/-- 正常无冲突对照（一）：首次上诉发生第 238 条严重程序违法时，发回重审同时满足孤立两条。 -/
theorem crimProc_first_appeal_procedural_defect_consistent :
    let c : CriminalRemandAppealCase := ⟨false, true, false⟩
    respectsArt236Para2Isolated c .remandForRetrial ∧ respectsArt238MandatoryIsolated c .remandForRetrial := by
  simp [respectsArt236Para2Isolated, respectsArt238MandatoryIsolated]

/-- 正常无冲突对照（二）：发回重审后再上诉且无第 238/239 条程序违法时，二审维持或改判同时满足孤立两条。 -/
theorem crimProc_post_remand_clean_procedure_consistent :
    let c : CriminalRemandAppealCase := ⟨true, false, false⟩
    respectsArt236Para2Isolated c .affirmOrModify ∧ respectsArt238MandatoryIsolated c .affirmOrModify := by
  simp [respectsArt236Para2Isolated, respectsArt238MandatoryIsolated]

/-! ### 3.2 现行权威规则（法释〔2021〕1 号第 405 条、第 406 条）与三项必测回归 -/

/-- 现行法释〔2021〕1 号第 406 条的再发回触发判断：
第 238 条情形与违反第 239 条任一成立即独立触发必须撤销原判、发回重审。 -/
def spcArt406RequiresRemand (c : CriminalRemandAppealCase) : Bool :=
  c.hasArt238ProceduralDefect || c.violatesArt239RetrialRule

/-- 现行正法综合裁判约束（刑诉法第 236 条第 2 款、第 238 条、第 239 条 + 法释〔2021〕1 号第 405 条、第 406 条）：
1. 重审中存在第 238 条情形之一，或者违反第 239 条规定的，二审应当发回重审（第 406 条）；
2. 已依第 236 条第 1 款第（三）项发回重审且重审中不存在第 238 条与第 239 条程序违法的，
   不得再作事实不清、证据不足的发回重审（第 236 条第 2 款、第 405 条）。 -/
def respectsPositiveLawSpcArt406 (c : CriminalRemandAppealCase) (o : CriminalSecondInstanceOutcome) : Prop :=
  (spcArt406RequiresRemand c = true → o = .remandForRetrial) ∧
  (c.isPostArt236Item3Remand = true ∧ spcArt406RequiresRemand c = false → o ≠ .remandForRetrial)

/-- 现行权威规范候选（`status := .activeAuthoritative`，直接绑定法释〔2021〕1 号第 406 条）：
回答在已依第 236 条第 1 款第（三）项发回重审后的再上诉/抗诉中，二审是否应当因重审程序违法再次发回重审。 -/
def crimProcSpcArt406ActiveCand : Candidate CriminalRemandAppealCase :=
  { id := "crimproc-spc-2021-art406-active-rule"
    provisionId := "spc-criminal-procedure-2021:406(with cn_09_001:236(2)+238+239)"
    methods := [.literal, .systematic]
    basis := { kind := .judicialInterpretation
               sourceTitle := "最高人民法院关于适用《中华人民共和国刑事诉讼法》的解释第406条（对照第405条）"
               documentNumber := "法释〔2021〕1号"
               effectiveDate := some 20210301
               scopeNote := "现行权威司法解释直接规定：重审有刑诉法第238条情形之一，或者违反第239条的，应当发回重审；无两类程序违法的，依第405条与第236条第2款不得再发回" }
    status := .activeAuthoritative
    applies := fun c => c.isPostArt236Item3Remand = true
    holds := fun c => spcArt406RequiresRemand c = true }

/-- 抽象/已排除历史对照读法（`status := .supersededByAuthority`，不属于现行规则集）：
仅保留用于说明剥离第 406 条后“绝对终局禁令优先”读法与现行权威规则的逻辑边界；
在 2021-03-01 法释〔2021〕1 号施行后，该读法已被有权司法解释明确排除。 -/
def crimProcAbstractFinalitySupersededCand : Candidate CriminalRemandAppealCase :=
  { id := "crimproc-isolated-art236-finality-superseded"
    provisionId := "cn_09_001:236(2)+238(stripped-of-spc-interp)"
    methods := [.literal, .purposive]
    basis := { kind := .counterfactualOrDraft
               sourceTitle := "剥离法释〔2021〕1号后的抽象终局优位对照（已被第406条排除）"
               effectiveDate := some 20181026
               endDate := some 20210301
               scopeNote := "仅作剥离司法解释后的孤立文本对照，不进入现行规则集" }
    status := .supersededByAuthority
    applies := fun c => c.isPostArt236Item3Remand = true
    holds := fun _ => False }

/-- 剥离司法解释后的抽象程序优位对照（`status := .counterfactual`，不冒充现行规则）：
用于与 `crimProcAbstractFinalitySupersededCand` 在抽象剥离层精确对比。 -/
def crimProcAbstractProceduralCounterfactualCand : Candidate CriminalRemandAppealCase :=
  { id := "crimproc-isolated-art238-procedural-counterfactual"
    provisionId := "cn_09_001:236(2)+238(stripped-of-spc-interp)"
    methods := [.purposive, .systematic]
    basis := { kind := .counterfactualOrDraft
               sourceTitle := "剥离司法解释后的抽象程序正义优位读法对照（现行法已由法释〔2021〕1号第406条吸纳并扩展至第239条）"
               effectiveDate := some 20181026
               scopeNote := "仅用于与抽象终局优位读法在孤立文本层面作对照，不与现行法规则混淆" }
    status := .counterfactual
    applies := fun _ => True
    holds := fun c => c.hasArt238ProceduralDefect = true }

/-- 现行法回归（一）：已依第 236 条第 1 款第（三）项发回 + 重审违反第 238 条（且未触发第 239 条）→ 必须再发回。 -/
theorem crimProc_spc_art406_regression_art238_violation :
    let c : CriminalRemandAppealCase := ⟨true, true, false⟩
    respectsPositiveLawSpcArt406 c .remandForRetrial ∧
    ¬ respectsPositiveLawSpcArt406 c .affirmOrModify ∧
    ConclusionAt [crimProcSpcArt406ActiveCand, crimProcAbstractFinalitySupersededCand] 20261225 c True := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [respectsPositiveLawSpcArt406, spcArt406RequiresRemand]
  · intro h
    have hEq := h.1 (by simp [spcArt406RequiresRemand])
    cases hEq
  · refine ⟨⟨crimProcSpcArt406ActiveCand, by simp, ⟨rfl, by decide, rfl⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simp [crimProcSpcArt406ActiveCand, spcArt406RequiresRemand]
    · exact False.elim (Bool.noConfusion hElig.1)

/-- 现行法回归（二）：已依第 236 条第 1 款第（三）项发回 + 单独违反第 239 条（即使第 238 条字段为 `false`）→ 同样必须再发回。 -/
theorem crimProc_spc_art406_regression_art239_only_violation :
    let c : CriminalRemandAppealCase := ⟨true, false, true⟩
    respectsPositiveLawSpcArt406 c .remandForRetrial ∧
    ¬ respectsPositiveLawSpcArt406 c .affirmOrModify ∧
    ConclusionAt [crimProcSpcArt406ActiveCand, crimProcAbstractFinalitySupersededCand] 20261225 c True := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [respectsPositiveLawSpcArt406, spcArt406RequiresRemand]
  · intro h
    have hEq := h.1 (by simp [spcArt406RequiresRemand])
    cases hEq
  · refine ⟨⟨crimProcSpcArt406ActiveCand, by simp, ⟨rfl, by decide, rfl⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simp [crimProcSpcArt406ActiveCand, spcArt406RequiresRemand]
    · exact False.elim (Bool.noConfusion hElig.1)

/-- 现行法回归（三）：已依第 236 条第 1 款第（三）项发回 + 第 238 条与第 239 条程序违法均不存在 → 不得再作事实不清/证据不足的发回。 -/
theorem crimProc_spc_art406_regression_no_procedural_violation :
    let c : CriminalRemandAppealCase := ⟨true, false, false⟩
    respectsPositiveLawSpcArt406 c .affirmOrModify ∧
    ¬ respectsPositiveLawSpcArt406 c .remandForRetrial ∧
    ConclusionAt [crimProcSpcArt406ActiveCand, crimProcAbstractFinalitySupersededCand] 20261225 c False := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [respectsPositiveLawSpcArt406, spcArt406RequiresRemand]
  · intro h
    exact h.2 ⟨rfl, by simp [spcArt406RequiresRemand]⟩ rfl
  · refine ⟨⟨crimProcSpcArt406ActiveCand, by simp, ⟨rfl, by decide, rfl⟩⟩, ?_⟩
    intro cand hMem hElig
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hMem
    rcases hMem with rfl | rfl
    · simp [crimProcSpcArt406ActiveCand, spcArt406RequiresRemand]
    · exact False.elim (Bool.noConfusion hElig.1)

/-- 仅限“剥离司法解释的孤立文本层”的抽象竞争对照（与现行法严格隔离）：
在发回重审后再上诉域（`isPostArt236Item3Remand = true`）内，剥离法释〔2021〕1 号第 406 条后，
抽象程序优位与抽象终局优位的分歧恰好等价于存在第 238 条严重程序违法。 -/
theorem crimProc_isolated_abstract_readings_disagree_exactly_on_deadlock :
    DisagreeOn (fun c => c.isPostArt236Item3Remand = true)
      crimProcAbstractProceduralCounterfactualCand.holds crimProcAbstractFinalitySupersededCand.holds ∧
    (∀ c : CriminalRemandAppealCase, c.isPostArt236Item3Remand = true →
      ((crimProcAbstractProceduralCounterfactualCand.holds c ↔ crimProcAbstractFinalitySupersededCand.holds c) ↔
        c.hasArt238ProceduralDefect = false)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨true, true, false⟩, rfl, Or.inl ⟨rfl, fun h => h⟩⟩
  · intro ⟨r, d, p⟩ hr
    cases d <;> simp [crimProcAbstractProceduralCounterfactualCand, crimProcAbstractFinalitySupersededCand]

/-!
## 四、《民法典》（2020 通过，2021-01-01 施行）第 409 条第 1 款 × 第 422 条：
最高额抵押权变更条款字面遗漏“未经其他抵押权人书面同意”但书
-/

/-- 抵押权变更对其他（后顺位）抵押权人产生不利影响情形。 -/
structure MortgageChangeCase where
  isMaxAmountMortgage : Bool     -- false = 第409条普通抵押权；true = 第422条最高额抵押权
  hasAdverseImpact : Bool        -- 变更内容（如提高最高债权额、延长债权确定期间）是否对其他抵押权人产生不利影响
  otherMortgageesWrittenConsent : Bool -- 其他抵押权人是否已出具书面同意
  deriving DecidableEq, Repr

/-- 字面条文对照模型：
- 第 409 条第 1 款（普通抵押权）：无不利影响，或者虽有不利影响但已获其他抵押权人书面同意，变更对其他抵押权人生效；
- 第 422 条（最高额抵押权，字面无书面同意但书）：只要有不利影响，即使已获书面同意亦字面不得产生不利影响。 -/
def mortgageChangeEffectiveLiteral (c : MortgageChangeCase) : Bool :=
  if c.isMaxAmountMortgage then
    !c.hasAdverseImpact
  else
    !c.hasAdverseImpact || c.otherMortgageesWrittenConsent

/-- 体系参照第 409 条第 1 款（或修法补齐书面同意但书）模型：普通抵押权与最高额抵押权适用统一规则。 -/
def mortgageChangeEffectiveSystematic (c : MortgageChangeCase) : Bool :=
  !c.hasAdverseImpact || c.otherMortgageesWrittenConsent

/-- 全称不对称定理：当变更对后顺位抵押权人产生不利影响且后顺位抵押权人已出具书面同意时，
第 409 条普通抵押权允许生效，而第 422 条最高额抵押权按字面反被禁止。 -/
theorem civilCode_art409_art422_written_consent_asymmetry
    (c : MortgageChangeCase)
    (hAdv : c.hasAdverseImpact = true)
    (hConsent : c.otherMortgageesWrittenConsent = true) :
    mortgageChangeEffectiveLiteral { c with isMaxAmountMortgage := false } = true ∧
    mortgageChangeEffectiveLiteral { c with isMaxAmountMortgage := true } = false := by
  simp [mortgageChangeEffectiveLiteral, hAdv, hConsent]

/-- 正常无冲突对照：当未经其他抵押权人书面同意、或者变更根本不产生不利影响时，第 409 条与第 422 条完全一致。 -/
theorem civilCode_art409_art422_agree_without_consent_or_adverse
    (c : MortgageChangeCase)
    (hNoDiff : c.hasAdverseImpact = false ∨ c.otherMortgageesWrittenConsent = false) :
    mortgageChangeEffectiveLiteral c = mortgageChangeEffectiveSystematic c := by
  rcases c with ⟨m, a, w⟩
  cases m <;> cases a <;> cases w <;> simp_all [mortgageChangeEffectiveLiteral, mortgageChangeEffectiveSystematic]

/-- 多解释并列候选（`CnLaw.Interpretation`）：第 422 条字面禁止 vs 体系参照第 409 条第 1 款书面同意例外。 -/
def civilArt422LiteralCand : Candidate MortgageChangeCase :=
  { id := "civil-art422-literal-no-consent-proviso"
    provisionId := "cn_03_001:409(1)+422"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国民法典第422条（对比第409条第1款）"
               effectiveDate := some 20210101
               scopeNote := "严格按第422条字面无书面同意但书解释" }
    status := .admissibleOpen
    applies := fun c => c.isMaxAmountMortgage = true
    holds := fun c => mortgageChangeEffectiveLiteral c = true }

def civilArt422SystematicCand : Candidate MortgageChangeCase :=
  { id := "civil-art422-systematic-art409-consent"
    provisionId := "cn_03_001:409(1)+422"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "民法典物权编体系解释：依私法自治及第409条第1款，经后顺位抵押权人书面同意可变更最高额抵押权"
               effectiveDate := some 20210101
               scopeNote := "私法自治与同章体系解释通说口径，与字面结构并列对照" }
    status := .admissibleOpen
    applies := fun c => c.isMaxAmountMortgage = true
    holds := fun c => mortgageChangeEffectiveSystematic c = true }

theorem civilCode_art409_art422_interpretations_disagree :
    DisagreeOn (fun c => c.isMaxAmountMortgage = true)
      civilArt422LiteralCand.holds civilArt422SystematicCand.holds := by
  refine ⟨⟨true, true, true⟩, rfl, Or.inr ⟨?_, ?_⟩⟩
  · simp [civilArt422SystematicCand, mortgageChangeEffectiveSystematic]
  · simp [civilArt422LiteralCand, mortgageChangeEffectiveLiteral]

/-- 防单一分支夸大验证（调用 `CnLaw.Interpretation.RobustPropertyOn` 通用元定理）：
在最高额抵押权经书面同意变更的场景下，因存在体系解释候选允许生效，
单一字面禁止分支不得宣称为跨解释稳健的绝对禁令。 -/
theorem civilCode_art422_literal_ban_not_robust_across_interpretations :
    ¬ RobustPropertyOn (fun c => c.isMaxAmountMortgage = true ∧ c.hasAdverseImpact = true ∧ c.otherMortgageesWrittenConsent = true)
      [civilArt422LiteralCand, civilArt422SystematicCand]
      (fun R => ∀ c, (c.isMaxAmountMortgage = true ∧ c.hasAdverseImpact = true ∧ c.otherMortgageesWrittenConsent = true) → ¬ R c) := by
  intro ⟨_, hAll⟩
  have hSys := hAll civilArt422SystematicCand (by simp) rfl (fun _ h => h.1)
  exact hSys ⟨true, true, true⟩ ⟨rfl, rfl, rfl⟩ rfl

end CnLaw.Findings.NationalTensionDiscoveries
