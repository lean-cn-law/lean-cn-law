# 《民法典》既有定理覆盖登记补录

[English](../../en/topics/civil-commercial/civil-code-coverage-backfill.md) · [映射分片](../../mapping/civil-commercial/civil-code-coverage-backfill.md) · [覆盖登记](../../../data/semantic_coverage/civil-code-coverage-backfill.json)

本次补登记将《中华人民共和国民法典》（cn_03_001，2020-05-28 通过）主干已有语义模块的 54 条已建模条文首次登记至覆盖台账，不修改任何 Lean 模型。

## 范围

- 涉及 30 个既有模块，覆盖合同资格、时效中止、建设工程价款优先权、买卖合同检验与质量救济、质押与留置、保证与抵押、租赁与承揽、继承遗嘱方式、人格权与侵权责任、施行日期等主题。
- 条文清单：153、172、194、200–204、278、285、465、490、502、509、533、538–543、560、561、565–567、574、580、582、620–623、752、793、795、799、801、806、807、899、900、903、912、922、937、960、1135、1138、1140、1154、1199、1200、1260。
- 未纳入：任何新增或修改的 Lean 模型、法源版本调整或条文实质复核。

## 覆盖效果

- 已登记条文：158 → 212（1260 条中 16.83%）。
- 未登记条文：1102 → 1048。

## 待复核与验证

- 各定理与条文的实质对应、既有模型是否遗漏例外或司法解释，仍需独立法学与工程复核。
- `python scripts/semantic_coverage.py --law-id cn_03_001 --json`：统计与登记一致。
- `python scripts/verify_all.py --stage topic --base origin/main`、`--stage checks --base origin/main`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：无新增或修改的 Semantics 模块。
