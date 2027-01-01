# 施行日期：黑土地保护法第38条

[English](../../en/topics/ecology/black-soil-commencement.md) · [Lean 模型](../../../CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean) · [映射分片](../../mapping/ecology/black-soil-commencement.md)

《黑土地保护法》第38条规定本法自2022年8月1日起施行。

## 法源与范围

- 《中华人民共和国黑土地保护法》（cn_07_021，2022-06-24 通过，2022-08-01 施行）。
- 与既有 `BlackSoil` 各模块不重复。
- 未纳入：施行日期与施行事实的个案具体认定。

## 模型核到的边界

- **第38条**：合法公历日期达到2022-08-01（含当日）为施行，之前为未施行；非法公历日期失败关闭为未定。

## 算例与边界

- 2022-07-31、2022-06-24 为未施行；2022-08-01、2022-08-02、2022-12-31、2023-08-01 为施行；2022-13-01、2022-02-29 为非法日期未定。

## 待法学复核的问题

1. **“自2022年8月1日起施行”**：是否包括当日。
2. 公布日（2022-06-24）至施行日（2022-08-01）过渡期的法律适用。

## 范围与验证

- 模型证明的是第38条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Ecology.BlackSoil.Commencement`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Ecology/BlackSoil/Commencement.lean --check-downstream`：生成 9 个候选（9 有效、0 无效），拦截 9/9，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
