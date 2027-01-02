# 聚众“打砸抢”的定罪处罚：刑法第289条的两项转致

[English](../../en/topics/criminal/criminal-smashing-and-looting.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean) · [映射分片](../../mapping/criminal/criminal-smashing-and-looting.md)

《刑法》第289条规定：聚众“打砸抢”，致人伤残、死亡的，依照本法第二百三十四条、第二百三十二条的规定定罪处罚。毁坏或者抢走公私财物的，除判令退赔外，对首要分子，依照本法第二百六十三条的规定定罪处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百八十九条。
- 与既有模块不重复。
- 未纳入：“聚众‘打砸抢’”“致人伤残、死亡”“毁坏或者抢走公私财物”“首要分子”的认定，第234条、第232条、第263条的构成要件与量刑。

## 模型核到的边界

- **第289条第一句（致人伤残、死亡）**：聚众“打砸抢” ∧ 致人伤残、死亡 → 依照第234条、第232条的规定定罪处罚。
- **第289条第二句（毁坏或者抢走公私财物）**：聚众“打砸抢” ∧ 毁坏或者抢走公私财物 ∧ 首要分子 → 除判令退赔外，依照第263条的规定定罪处罚。

## 算例与边界

- 第一句二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；两要件均成立 → 转致成立。
- 第二句三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 转致成立。

## 待法学复核的问题

1. **“聚众‘打砸抢’”**：行为形式。
2. **“致人伤残、死亡”**：与第234条、第232条的接口。
3. **“首要分子”**：认定标准。
4. **“除判令退赔外”**：民事退赔与刑事处罚的衔接。

## 范围与验证

- 模型证明的是第289条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SmashingAndLootingCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SmashingAndLootingCrime.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
