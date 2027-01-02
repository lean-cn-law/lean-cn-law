# 公共财产的范围：刑法第91条的规定

[English](../../en/topics/criminal/criminal-public-property-definition.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean) · [映射分片](../../mapping/criminal/criminal-public-property-definition.md)

《刑法》第91条规定：本法所称公共财产，是指下列财产：（一）国有财产；（二）劳动群众集体所有的财产；（三）用于扶贫和其他公益事业的社会捐助或者专项基金的财产。在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中的私人财产，以公共财产论。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第九十一条。
- 与既有总则模块不重复。
- 未纳入：“国有财产”“劳动群众集体所有的财产”“用于扶贫和其他公益事业的社会捐助或者专项基金”“管理、使用或者运输中”的认定，具体财产归属的事实判断，第92条私人财产范围。

## 模型核到的边界

- **第91条第一款（公共财产范围）**：国有财产 ∨ 劳动群众集体所有的财产 ∨ 用于扶贫和其他公益事业的社会捐助或者专项基金的财产 → 属于公共财产。
- **第91条第二款（以公共财产论）**：私人财产 ∧ 在国家机关、国有公司、企业、集体企业和人民团体管理、使用或者运输中 → 以公共财产论。

## 算例与边界

- 第一款：三类任一成立 → 公共财产；三类均否定 → 不属于；一项未定、其余否定 → 未定。
- 第二款：二要件均成立 → 以公共财产论；任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定。

## 待法学复核的问题

1. **“国有财产”“劳动群众集体所有的财产”**：范围。
2. **“用于扶贫和其他公益事业的社会捐助或者专项基金的财产”**：范围。
3. **“管理、使用或者运输中”**：认定标准。

## 范围与验证

- 模型证明的是第91条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.PublicPropertyDefinitionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/PublicPropertyDefinitionCrime.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
