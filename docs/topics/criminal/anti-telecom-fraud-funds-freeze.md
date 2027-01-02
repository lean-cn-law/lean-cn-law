# 涉案资金查询止付冻结解冻返还制度与配合义务：反电信网络诈骗法第20条

[English](../../en/topics/criminal/anti-telecom-fraud-funds-freeze.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/FundsFreeze.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-funds-freeze.md)

《反电信网络诈骗法》第20条规定：国务院公安部门会同有关部门建立完善电信网络诈骗涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度，明确有关条件、程序和救济措施。公安机关依法决定采取上述措施的，银行业金融机构、非银行支付机构应当予以配合。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“涉案资金即时查询、紧急止付、快速冻结、及时解冻和资金返还制度”“条件、程序和救济措施”的认定。

## 模型核到的边界

- **第20条第一款**：公安部会同有关部门 ∧ 建立完善资金措施制度 ∧ 明确条件程序救济。
- **第20条第二款**：公安机关依法决定 ∧ 银行/非银行支付机构配合。

## 算例与边界

- 三要件、二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“紧急止付、快速冻结、及时解冻”**：时限与程序。
2. **“资金返还”**：条件与救济。
3. **“依法决定”**：依据。

## 范围与验证

- 模型证明的是第20条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.FundsFreeze.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
