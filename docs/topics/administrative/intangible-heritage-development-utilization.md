# 合理利用与扶持、税收优惠：非物质文化遗产法第37条

[English](../../en/topics/administrative/intangible-heritage-development-utilization.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean) · [映射分片](../../mapping/administrative/intangible-heritage-development-utilization.md)

《非物质文化遗产法》第37条规定发挥非遗资源特殊优势合理开发利用、开发利用时支持传承人并保护实物场所，以及地方政府扶持和单位税收优惠。

## 法源与范围

- 《中华人民共和国非物质文化遗产法》（cn_04_056，2011-02-25 通过，2011-06-01 施行）。
- 分款及分句建模，第3款两个模型共用完整引文。
- 未纳入：各项事实与法律概念的具体认定。

## 模型核到的边界

- **第37条第1款**：发挥资源特殊优势 ∧ 有效保护基础 ∧ 合理利用开发文化产品和文化服务。
- **第37条第2款**：开发利用代表性项目 ∧ 支持代表性传承人 ∧ 保护实物和场所。
- **第37条第3款前句**：县级以上地方人民政府 ∧ 对合理利用单位予以扶持。
- **第37条第3款后句**：单位合理利用代表性项目 ∧ 依法享受税收优惠。

## 算例与边界

- 各合取要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“在有效保护的基础上”**：保护与利用的界限。
2. **“合理利用”**：认定标准与监督。
3. **“税收优惠”**：具体税种与优惠方式。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.IntangibleHeritage.DevelopmentAndUtilization`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/IntangibleHeritage/DevelopmentAndUtilization.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
