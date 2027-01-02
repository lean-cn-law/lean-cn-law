# 重要进口商品和大型成套设备装运前预检验、监造监装：进出口商品检验法第14条

[English](../../en/topics/economic/import-export-inspection-preshipment-supervision.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean) · [映射分片](../../mapping/economic/import-export-inspection-preshipment-supervision.md)

《进出口商品检验法》第14条规定重要进口商品和大型成套设备收货人依合同约定在出口国装运前预检验、监造或监装，主管部门加强监督，商检机构可派员参加。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：重要商品成套设备范围、合同约定检验监督、主管部门监督及派员的具体认定。

## 模型核到的边界

- **第14条**：重要商品成套设备 ∧ 依合同约定预检验监造监装 ∧ 主管部门加强监督 ∧ 商检机构根据需要可派员参加。

## 算例与边界

- 四项全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“重要的进口商品和大型的成套设备”**：范围标准。
2. **“预检验、监造或者监装”**：合同约定与法定要求关系。
3. **“主管部门加强监督”**：监督主体与方式。

## 范围与验证

- 模型证明的是第14条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.PreShipmentInspectionSupervision`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/PreShipmentInspectionSupervision.lean --check-downstream`：生成 14 个候选（14 有效、0 无效），拦截 14/14，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
