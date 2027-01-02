# 依法履职、队伍建设、培训考核与职业道德：进出口商品检验法第29条

[English](../../en/topics/economic/import-export-inspection-duty-conduct-team.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean) · [映射分片](../../mapping/economic/import-export-inspection-duty-conduct-team.md)

《进出口商品检验法》第29条规定依法履职四项要求、队伍建设与人员素质、定期培训考核及职业道德四项要求。

## 法源与范围

- 《中华人民共和国进出口商品检验法》（cn_05_008，2021-04-29 修正并施行）。
- 与既有 `ImportExportInspection` 模块不重复。
- 未纳入：依法履职、监督、队伍建设、培训考核及职业道德的具体认定。

## 模型核到的边界

- **第1款**：遵守法律 ∧ 维护国家利益 ∧ 依法定职权程序执法 ∧ 接受监督。
- **第2款第一句**：加强队伍建设 ∧ 人员良好政治业务素质。
- **第2款第二句**：定期培训考核 ∧ 考核合格方可上岗。
- **第3款**：忠于职守 ∧ 文明服务 ∧ 遵守职业道德 ∧ 不滥用职权谋私。

## 算例与边界

- 各款合取全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“依照法定职权和法定程序严格执法”**：裁量基准。
2. **“考核合格”**：考核标准与上岗资格。

## 范围与验证

- 模型证明的是第29条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判；不消除该法既有缺陷台账线索。
- `lake build CnLaw.Semantics.Economic.ImportExportInspection.DutyConductAndTeamBuilding`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/ImportExportInspection/DutyConductAndTeamBuilding.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
