# 部门监督检查与依法规范开展：反电信网络诈骗法第28条

[English](../../en/topics/criminal/anti-telecom-fraud-supervision-inspection.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/SupervisionInspection.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-supervision-inspection.md)

《反电信网络诈骗法》第28条规定：金融、电信、网信部门依照职责对银行业金融机构、非银行支付机构、电信业务经营者、互联网服务提供者落实本法规定情况进行监督检查。有关监督检查活动应当依法规范开展。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“金融、电信、网信部门”“依照职责”“落实本法规定情况”“依法规范开展”的认定。

## 模型核到的边界

- **第28条第一句**：金融/电信/网信部门 ∧ 依照职责监督检查相关机构、经营者落实情况。
- **第28条第二句**：监督检查活动 ∧ 依法规范开展。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依照职责”**：部门分工。
2. **“落实本法规定情况”**：检查内容。
3. **“依法规范开展”**：程序要求。

## 范围与验证

- 模型证明的是第28条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.SupervisionInspection.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
