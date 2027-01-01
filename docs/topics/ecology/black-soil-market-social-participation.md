# 社会资本、保险业务与合作社利益联结：黑土地保护法第25条

[English](../../en/topics/ecology/black-soil-market-social-participation.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean) · [映射分片](../../mapping/ecology/black-soil-market-social-participation.md)

《黑土地保护法》第25条分三款规定社会资本投入原则与投资者保护、鼓励保险业务，以及支持合作社等建立利益联结与社会化服务机制。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：社会资本、保险业务、利益联结及规模经营的具体认定。

## 模型核到的边界

- **第25条第1款**：政策支持 ∧ 社会参与 ∧ 市场化运作 ∧ 鼓励社会资本投入 ∧ 保护投资者合法权益。
- **第25条第2款**：鼓励保险机构开展保险业务 ∧ 与黑土地保护相关。
- **第25条第3款**：建立利益联结机制 ∧ 社会化服务机制 ∧ 发展适度规模经营 ∧ 推动品质提升、品牌打造和标准化生产 ∧ 提高黑土地产出效益。

## 算例与边界

- 第1、3款各项全成立时成立；任一项否定时否定；任一项未定时未定。
- 第2款两项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“政策支持、社会参与、市场化运作”**：三项原则的具体政策工具与投资者权益保护机制。
2. **第2款“黑土地保护相关保险业务”**：保险产品范围与政策性保险衔接。
3. **第3款“适度规模经营”**：规模标准与农民权益保障。

## 范围与验证

- 模型证明的是第25条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.MarketAndSocialParticipation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/MarketAndSocialParticipation.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
