# 附加刑的种类：刑法第34条的三种种类

[English](../../en/topics/criminal/criminal-supplementary-punishments.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean) · [映射分片](../../mapping/criminal/criminal-supplementary-punishments.md)

《刑法》第34条规定：附加刑的种类如下：（一）罚金；（二）剥夺政治权利；（三）没收财产。附加刑也可以独立适用。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三十四条。
- 与既有总则模块不重复。
- 未纳入：“罚金”“剥夺政治权利”“没收财产”的认定，附加刑可以独立适用的规定，第35条对犯罪的外国人驱逐出境的规定，各附加刑的适用条件与幅度。

## 模型核到的边界

- **第34条（附加刑种类）**：属于罚金、剥夺政治权利、没收财产之一的 → 属于附加刑。

## 算例与边界

- 三种择一：任一成立 → 属于附加刑；三种均否定 → 不属于；一项未定、其余否定 → 未定。

## 待法学复核的问题

1. **“附加刑也可以独立适用”**：独立适用的条件与限制（不在本模型）。
2. **第35条驱逐出境**：是否属于附加刑（不在本模型）。
3. **各附加刑的适用条件与幅度**：留待相应模块。

## 范围与验证

- 模型证明的是第34条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SupplementaryPunishmentsCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SupplementaryPunishmentsCrime.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
