# 依法进行与保密义务：反电信网络诈骗法第5条

[English](../../en/topics/criminal/anti-telecom-fraud-lawful-confidentiality.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/LawfulConfidentiality.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-lawful-confidentiality.md)

《反电信网络诈骗法》第5条规定：反电信网络诈骗工作应当依法进行，维护公民和组织的合法权益。有关部门和单位、个人应当对在反电信网络诈骗工作过程中知悉的国家秘密、商业秘密和个人隐私、个人信息予以保密。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“依法进行”“合法权益”“国家秘密、商业秘密和个人隐私、个人信息”的认定。

## 模型核到的边界

- **第5条第一款**：依法进行 ∧ 维护合法权益。
- **第5条第二款**：有关部门和单位、个人 ∧ 知悉秘密或个人信息 ∧ 保密。

## 算例与边界

- 二要件、三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“依法进行”**：依据。
2. **“合法权益”**：范围。
3. **“国家秘密、商业秘密和个人隐私、个人信息”**：范围。

## 范围与验证

- 模型证明的是第5条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.LawfulConfidentiality.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
