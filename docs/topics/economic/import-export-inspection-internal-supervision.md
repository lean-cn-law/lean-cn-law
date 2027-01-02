# 内部监督制度与主要岗位职责分离制约：进出口商品检验法第30条

[English](../../en/topics/economic/import-export-inspection-internal-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean) · [映射分片](../../mapping/economic/import-export-inspection-internal-supervision.md)

《进出口商品检验法》第30条规定内部监督制度及主要岗位职责明确、相互分离制约。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：内部监督制度、执法监督及主要岗位职责权限的具体认定。

## 模型核到的边界

- **第30条第1款**：建立健全内部监督制度 ∧ 对工作人员执法活动监督检查。
- **第30条第2款**：主要岗位职责权限明确 ∧ 相互分离相互制约。

## 算例与边界

- 各款两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“主要岗位的职责权限”**：岗位清单与权限边界。
2. **“相互分离、相互制约”**：分离标准。

## 范围与验证

- 模型证明的是第30条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.InternalSupervisionAndSeparation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/InternalSupervisionAndSeparation.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
