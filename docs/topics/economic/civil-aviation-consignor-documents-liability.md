# 托运人提供资料文件的义务与责任：民用航空法第126条

[English](../../en/topics/economic/civil-aviation-consignor-documents-liability.md) · [Lean 模型](../../../CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean) · [映射分片](../../mapping/economic/civil-aviation-consignor-documents-liability.md)

《民用航空法》第126条规定托运人提供必需资料文件以完成交付前法定手续的义务、因资料文件缺失或瑕疵致损的责任，以及承运人无检查义务的例外。

## 法源与范围

- 《中华人民共和国民用航空法》（cn_05_024，2025-12-27 修订，2026-07-01 施行）。
- 分款及分句建模，第1款两句共用第1款完整引文。
- 未纳入：必需资料文件范围、法定手续、损失、过错及法律行政法规另有规定的具体认定。

## 模型核到的边界

- **第126条第1款第一句**：托运人提供必需资料文件以便在交付收货人前完成法定手续。
- **第126条第1款第二句**：（没有 ∨ 不充足 ∨ 不符合规定）∧ 造成损失 ∧ 非承运人或其受雇人、代理人过错。
- **第126条第2款**：非法律、行政法规另有规定 ∧ 承运人无检查义务。

## 算例与边界

- 第1款第一句、第2款：合取要件全部成立时成立；任一否定时否定。
- 第1款第二句：资料瑕疵、损失且无承运人一方过错时成立；若承运人一方有过错则不成立。

## 待法学复核的问题

1. **“必需的资料和文件”**：范围与判断时点。
2. **“承运人或者其受雇人、代理人的过错”**：受雇人、代理人范围与举证。
3. **“法律、行政法规另有规定”**：特别规定情形。

## 范围与验证

- 模型证明的是第126条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Economic.CivilAviation.ConsignorDocumentsAndLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Economic/CivilAviation/ConsignorDocumentsAndLiability.lean --check-downstream`：生成 16 个候选（16 有效、0 无效），拦截 16/16，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
