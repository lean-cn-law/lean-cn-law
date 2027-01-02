# 减轻处罚：刑法第63条的法定减轻与核准减轻

[English](../../en/topics/criminal/criminal-mitigated-punishment.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean) · [映射分片](../../mapping/criminal/criminal-mitigated-punishment.md)

《刑法》第63条规定：犯罪分子具有本法规定的减轻处罚情节的，应当在法定刑以下判处刑罚；本法规定有数个量刑幅度的，应当在法定量刑幅度的下一个量刑幅度内判处刑罚。犯罪分子虽然不具有本法规定的减轻处罚情节，但是根据案件的特殊情况，经最高人民法院核准，也可以在法定刑以下判处刑罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第六十三条。
- 与既有模块不重复。
- 未纳入：“本法规定的减轻处罚情节”“法定刑以下”“下一个量刑幅度”“案件的特殊情况”“最高人民法院核准”的认定。

## 模型核到的边界

- **第63条第一款前半句（减轻处罚情节与法定刑以下）**：具有本法规定的减轻处罚情节 ∧ 在法定刑以下判处刑罚 → 要求满足。
- **第63条第一款后半句（数个量刑幅度时下一个幅度）**：具有本法规定的减轻处罚情节 ∧ 本法规定有数个量刑幅度 ∧ 在下一个量刑幅度内判处刑罚 → 要求满足。
- **第63条第二款（特殊情况经最高人民法院核准）**：不具有本法规定的减轻处罚情节 ∧ 根据案件的特殊情况 ∧ 经最高人民法院核准 → 也可以在法定刑以下判处刑罚。

## 算例与边界

- 第一款前半句二要件合取、后半句三要件合取、第二款三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“本法规定的减轻处罚情节”**：范围。
2. **“法定刑以下”**：下限与刑种转换。
3. **“下一个量刑幅度”**：数个量刑幅度的识别。
4. **“案件的特殊情况”与最高人民法院核准程序**：留待法学复核。

## 范围与验证

- 模型证明的是第63条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.MitigatedPunishmentCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/MitigatedPunishmentCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
