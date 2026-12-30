# 聚众扰乱公共场所秩序、交通秩序罪：刑法第291条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-public-place-traffic-disorder.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean) · [映射分片](../../mapping/criminal/criminal-public-place-traffic-disorder.md)

《刑法》第291条规定：聚众扰乱车站、码头、民用航空站、商场、公园、影剧院、展览会、运动场或者其他公共场所秩序，聚众堵塞交通或者破坏交通秩序，抗拒、阻碍国家治安管理工作人员依法执行职务，情节严重的，对首要分子，处五年以下有期徒刑、拘役或者管制。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百九十一条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文（含第290条）不重复。
- 未纳入：“公共场所秩序”“堵塞交通或者破坏交通秩序”“国家治安管理工作人员”“依法执行职务”“情节严重”“首要分子”的认定，自首立功、数罪并罚与宣告刑裁量，拘役、管制，以及非首要分子是否受其他规范评价。

## 模型核到的边界

- **第291条（构成要件）**：聚众扰乱公共场所秩序 ∧ 聚众堵塞交通或者破坏交通秩序 ∧ 抗拒、阻碍国家治安管理工作人员依法执行职务 ∧ 情节严重 → 构成要件成立。
- **第291条（处罚对象）**：构成要件成立 ∧ 系首要分子 → 属本条处罚对象。
- **第291条有期徒刑幅度**：五年以下 = 6–60 个月。

## 算例与边界

- 四要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。
- 处罚对象：构成要件成立且系首要分子 → 属本条处罚对象；不是首要分子 → 不属本条处罚对象；首要分子未定 → 未定。
- 月数边界：5 个月否定、6 与 60 个月成立、61 个月否定。

## 待法学复核的问题

1. **构成要件是合取还是择一**：本条前半句各项行为是须同时具备的构成要件，还是择一即可，留待法学复核。
2. **“公共场所秩序”**：公共场所的范围与秩序认定。
3. **“国家治安管理工作人员”**：人员范围与“依法执行职务”的认定。
4. **“首要分子”**：认定标准及非首要分子（一般参加者）的评价。

## 范围与验证

- 模型证明的是第291条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPlaceTrafficDisorderCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPlaceTrafficDisorderCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
