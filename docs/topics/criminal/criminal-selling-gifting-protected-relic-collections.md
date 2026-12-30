# 非法出售、私赠文物藏品罪：刑法第327条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-selling-gifting-protected-relic-collections.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean) · [映射分片](../../mapping/criminal/criminal-selling-gifting-protected-relic-collections.md)

《刑法》第327条规定：违反文物保护法规，国有博物馆、图书馆等单位将国家保护的文物藏品出售或者私自送给非国有单位或者个人的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“文物保护法规”“国有博物馆、图书馆等单位”“国家保护的文物藏品”“非国有单位或者个人”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额，自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第327条（构成要件）**：违反文物保护法规 ∧ 国有博物馆、图书馆等单位 ∧ （将国家保护的文物藏品出售 ∨ 私自送给非国有单位或者个人） → 构成要件成立。
- **第327条有期徒刑幅度**：三年以下 = 6–36 个月（拘役与对单位判处的罚金不在本模型）。

## 算例与边界

- 合取 + 择一：违反法规、单位主体与交付行为（出售或私自送给）三者均具备 → 成立；任一否定 → 否定；有未定 → 未定（例如出售与私自送给均否定、其余成立 → 否定）。
- 月数边界：5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“国有博物馆、图书馆等单位”**：主体范围（是否含国有企事业单位、其他国有机构）。
2. **“国家保护的文物藏品”**：文物藏品范围与分级。
3. **“非国有单位或者个人”**：范围与认定。
4. **对单位罚金与对直接责任人员处刑**：双罚结构在本条中的具体适用。

## 范围与验证

- 模型证明的是第327条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SellingGiftingProtectedRelicCollectionsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SellingGiftingProtectedRelicCollectionsCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
