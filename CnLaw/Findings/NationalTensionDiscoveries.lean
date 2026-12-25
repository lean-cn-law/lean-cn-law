import CnLaw.Kernel.Interpretation

/-!
# 全国 300 部现行法律规范张力全量清扫：四项全新跨部门典型张力的 Lean 4 形式化证明

本模块基于对全国 300 部现行法律逐条规范库导出的全部 2,079 组同主体张力候选的系统筛查，
精选仓库既有 770 项复核总清单尚未收录、且官方逐字全文均已锁定于仓内 `corpus/` 语料的
**四项横跨民法商法、社会法与诉讼程序法的典型规范张力**，在纯 Lean 4.36.0 内核中给出
精确规则建模、全称量化定理、非空可达反例见证、正常无冲突对照，以及基于
`CnLaw.Kernel.Interpretation` 的竞争性法学解释并列分析与修法对照补丁：

1. **《公司法》（2023 修订，2024-07-01 施行）第 224 条第 3 款 × 第 225 条第 1 款**（`corpus/company_law.md`）：
   简易减资弥补亏损中，“同比例减少出资额”与“不得免除股东缴纳出资义务”在实缴比例不对称且亏损超限时形成纯算术死锁；
   同步证成同比例实缴时的正常有解对照，以及依第 224 条第 3 款“全体股东另有约定”突破同比例的合法解路径。
2. **《劳动合同法》（2012 修正，2013-07-01 施行）第 21 条 × 第 40 条第（三）项**（`corpus/labor_contract_law.md`）：
   第 21 条试用期解雇封闭列举仅含“第 39 条和第 40 条第一项、第二项”，字面漏列第 40 条第（三）项客观情势重大变化，
   导致字面读法下出现“正式员工可解除、试用期员工反不得解除”的反向保护倒挂；同步以 `Interpretation` 并列字面读法与举重以明轻体系读法。
3. **《刑事诉讼法》（2018 修正，2018-10-26 施行）第 236 条第 2 款 × 第 238 条（关联第 239 条）**（`corpus/national/cn_09_001/articles/第236条.md`、`第238条.md`、`第239条.md`）：
   因事实不清发回重审后再次上诉，若原审重审时触犯第 238 条严重违反法定诉讼程序（如未依第 239 条另行组成合议庭），
   第 238 条强制“应当发回重审”与第 236 条第 2 款刚性“不得再发回重审”构成无合法裁判出口的规范死锁；
   同步以 `Interpretation` 并列字面并发、第 238 条程序正义优位与第 236 条终局禁令优位三种读法。
4. **《民法典》（2020 通过，2021-01-01 施行）第 409 条第 1 款 × 第 422 条**（`corpus/civil_code_property.md`）：
   同章普通抵押权变更（第 409 条第 1 款）明文允许经其他抵押权人书面同意后对其他抵押权人产生不利影响，
   而最高额抵押权变更（第 422 条）字面漏列“未经其他抵押权人书面同意的”但书；同步并列字面禁止读法与体系参照第 409 条读法。

全部证明严格遵守纯内核准则：零 Mathlib、零 `sorry`、零 `admit`、零 `native_decide`、
零顶层 `set_option maxRecDepth`、零自定义 `axiom`，仅依赖标准逻辑公理
`{propext, Classical.choice, Quot.sound}`。全部结论均作为待法学专家复核的规范张力与解释对照，
不替代人类法学定性。
-/

namespace CnLaw.Findings.NationalTensionDiscoveries

open CnLaw.Interpretation

/-!
## 一、《公司法》（2023 修订）第 224 条第 3 款 × 第 225 条第 1 款：
简易减资弥补亏损“同比例减资”与“不得免除未缴出资义务”的纯算术死锁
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

/-- 典型实务反例见证：注册资本 100 万元（甲乙各认缴 50 万元 = `50_000_000` 分），
甲全额实缴 50 万元、乙实缴 0 元（未缴 50 万元），公司累计亏损 40 万元（`40_000_000` 分）。
无全体股东另有约定时，满足第 224 条第 3 款同比例与第 225 条第 1 款不免除未缴出资的方案严格无解。 -/
def companyAsymmetricWitness : SimpleReductionCase :=
  { subA := 50_000_000
    paidA := 50_000_000
    subB := 50_000_000
    paidB := 0
    lossFen := 40_000_000
    unanimousAgreement := false }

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

/-- 依第 224 条第 3 款“全体股东另有约定”突破同比例限制的合法解（或在先催缴补齐实缴后减资）：
在非对称实缴但 `lossFen ≤ paidA + paidB` 时，只要全体股东一致约定定向核减已实缴出资，恒存在合法方案。 -/
theorem company_art224_unanimous_override_always_solvable
    (c : SimpleReductionCase)
    (hValid : c.valid)
    (_hUnan : c.unanimousAgreement = true) :
    ∃ redA redB : Nat, satisfiesArt225NoUnpaidWaiver c redA redB := by
  rcases hValid with ⟨_, _, _, _, _, hBound⟩
  refine ⟨min c.lossFen c.paidA, c.lossFen - min c.lossFen c.paidA, ?_⟩
  unfold satisfiesArt225NoUnpaidWaiver
  omega

/-- 多解释并列（`CnLaw.Interpretation`）：判断给定情形是否存在可执行简易减资方案。
- 读法 A（默认法定无特约）：要求严格满足同比例 + 不免除未缴出资；
- 读法 B（全体股东另有约定，或学理主张第 225 条构成第 224 条第 3 款“法律另有规定”允许定向核减实缴部分）：仅须满足第 225 条不免除未缴出资。 -/
def companyArt225DefaultCand : Candidate SimpleReductionCase :=
  { id := "company-art224-225-pro-rata-default"
    provisionId := "cn_03_007:224(3)+225(1)"
    methods := [.literal]
    basis := { kind := .statutoryText
               sourceTitle := "中华人民共和国公司法（2023年修订）第224条第3款、第225条第1款"
               effectiveDate := some 20240701
               scopeNote := "未达成全体股东另有约定且未将第225条视为定向减资法定例外时的默认同比例口径" }
    status := .admissibleOpen
    applies := SimpleReductionCase.valid
    holds := fun c => ∃ redA redB, literalJointSolution c redA redB }

def companyArt225StatutoryExceptionCand : Candidate SimpleReductionCase :=
  { id := "company-art224-225-purposive-paid-only"
    provisionId := "cn_03_007:224(3)+225(1)"
    methods := [.systematic, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "学理体系读法：将第225条第1款解释为第224条第3款“法律另有规定”之定向核减实缴资本例外"
               effectiveDate := some 20240701
               scopeNote := "待公司法司法解释或实务口径明确，当前作为开放候选对照" }
    status := .admissibleOpen
    applies := SimpleReductionCase.valid
    holds := fun c => ∃ redA redB, satisfiesArt225NoUnpaidWaiver c redA redB }

theorem company_art224_art225_interpretations_disagree :
    DisagreeOn SimpleReductionCase.valid
      companyArt225DefaultCand.holds companyArt225StatutoryExceptionCand.holds := by
  refine ⟨companyAsymmetricWitness, ?_, Or.inr ⟨?_, ?_⟩⟩
  · exact company_art224_art225_witness_valid_and_deadlocked.1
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
## 三、《刑事诉讼法》（2018 修正）第 236 条第 2 款 × 第 238 条（关联第 239 条）：
发回重审后再上诉遇严重违反法定诉讼程序时的刚性规范死锁
-/

/-- 刑事二审裁判出口分类。 -/
inductive CriminalSecondInstanceOutcome where
  | affirmOrModify   -- 维持原判或依法改判（不发回重审）
  | remandForRetrial -- 裁定撤销原判、发回原审人民法院重新审判
  deriving DecidableEq, Repr

/-- 刑事二审上诉/抗诉案件事实状态。 -/
structure CriminalRemandAppealCase where
  isPostArt236Item3Remand : Bool   -- 是否系依照第236条第1款第（三）项发回重审后的再次上诉/抗诉
  hasArt238ProceduralDefect : Bool -- 本次一审/重审是否存在第238条五项严重程序违法（如违反第239条未另行组成合议庭）
  deriving DecidableEq, Repr

/-- 第 236 条第 2 款禁令约束：若属第 236 条第 1 款第（三）项发回重审后再上诉，不得再发回重审。 -/
def respectsArt236Para2 (c : CriminalRemandAppealCase) (o : CriminalSecondInstanceOutcome) : Prop :=
  c.isPostArt236Item3Remand = true → o ≠ .remandForRetrial

/-- 第 238 条强制命令约束：若存在第 238 条严重违反法定诉讼程序情形，应当裁定撤销原判、发回重审。 -/
def respectsArt238Mandatory (c : CriminalRemandAppealCase) (o : CriminalSecondInstanceOutcome) : Prop :=
  c.hasArt238ProceduralDefect = true → o = .remandForRetrial

/-- 字面并发规范死锁定理：当案件既系依第 236 条第 1 款第（三）项发回重审后的再次上诉，
又在重审中发生第 238 条严重程序违法（例如未依第 239 条另行组成合议庭）时，
不存在任何二审裁判出口同时满足第 236 条第 2 款禁令与第 238 条强制命令。 -/
theorem crimProc_art236_art238_literal_deadlock
    (c : CriminalRemandAppealCase)
    (hPostRemand : c.isPostArt236Item3Remand = true)
    (hProcDefect : c.hasArt238ProceduralDefect = true) :
    ∀ o : CriminalSecondInstanceOutcome,
      ¬ (respectsArt236Para2 c o ∧ respectsArt238Mandatory c o) := by
  intro o ⟨h236, h238⟩
  exact h236 hPostRemand (h238 hProcDefect)

/-- 正常无冲突对照（一）：首次上诉发生第 238 条严重程序违法时，发回重审同时满足两条。 -/
theorem crimProc_first_appeal_procedural_defect_consistent :
    let c : CriminalRemandAppealCase := ⟨false, true⟩
    respectsArt236Para2 c .remandForRetrial ∧ respectsArt238Mandatory c .remandForRetrial := by
  simp [respectsArt236Para2, respectsArt238Mandatory]

/-- 正常无冲突对照（二）：发回重审后再上诉但重审程序合法时，二审维持或改判同时满足两条。 -/
theorem crimProc_post_remand_clean_procedure_consistent :
    let c : CriminalRemandAppealCase := ⟨true, false⟩
    respectsArt236Para2 c .affirmOrModify ∧ respectsArt238Mandatory c .affirmOrModify := by
  simp [respectsArt236Para2, respectsArt238Mandatory]

/-- 两条竞争性司法/学理消解路径并列（`CnLaw.Interpretation`）：
- 读法 A（程序正义优位）：第 238 条严重程序违法不受第 236 条第 2 款限制，仍应当发回重审；
- 读法 B（审限终局优位）：第 236 条第 2 款绝对禁止二次发回，二审须依法自行作出判决或裁定。 -/
def crimProcProceduralPriorityCand : Candidate CriminalRemandAppealCase :=
  { id := "crimproc-art238-procedural-justice-priority"
    provisionId := "cn_09_001:236(2)+238"
    methods := [.purposive, .systematic]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "程序正义优位读法：重审触犯第238条严重程序违法时不受第236条第2款仅限一次发回限制"
               effectiveDate := some 20181026
               scopeNote := "对应两高刑诉法司法解释中关于原审程序违法发回次数的实务讨论，待法学复核" }
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun c => c.hasArt238ProceduralDefect = true }

def crimProcFinalityPriorityCand : Candidate CriminalRemandAppealCase :=
  { id := "crimproc-art236-finality-priority"
    provisionId := "cn_09_001:236(2)+238"
    methods := [.literal, .purposive]
    basis := { kind := .doctrinalOpinion
               sourceTitle := "审限终局优位读法：已依第236条第1款第3项发回重审一次后一律禁止再发回"
               effectiveDate := some 20181026
               scopeNote := "侧重防止久拖不决与反复发回，待法学复核" }
    status := .admissibleOpen
    applies := fun _ => True
    holds := fun c => c.hasArt238ProceduralDefect = true ∧ c.isPostArt236Item3Remand = false }

/-- 精准刻画两类消解读法的唯一分歧条件：恰好在双条件同时成立的死锁情形下，是否应当发回重审结论相反。 -/
theorem crimProc_art236_art238_priorities_disagree_exactly_on_deadlock :
    DisagreeOn (fun _ => True)
      crimProcProceduralPriorityCand.holds crimProcFinalityPriorityCand.holds ∧
    (∀ c : CriminalRemandAppealCase,
      (crimProcProceduralPriorityCand.holds c ↔ crimProcFinalityPriorityCand.holds c) ↔
      ¬ (c.isPostArt236Item3Remand = true ∧ c.hasArt238ProceduralDefect = true)) := by
  refine ⟨?_, ?_⟩
  · refine ⟨⟨true, true⟩, trivial, Or.inl ⟨rfl, ?_⟩⟩
    intro h
    exact Bool.noConfusion h.2
  · intro ⟨r, d⟩
    cases r <;> cases d <;> simp [crimProcProceduralPriorityCand, crimProcFinalityPriorityCand]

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
