## 《民法典》既有定理覆盖登记补录（54 条）

本次 PR 将主干已有 30 个语义模块中已建模但未登记于覆盖台账的 54 条《中华人民共和国民法典》（cn_03_001，2020-05-28 通过）条文的公开定理证人登记至新分片 [`data/semantic_coverage/civil-code-coverage-backfill.json`](../../../data/semantic_coverage/civil-code-coverage-backfill.json)。未新增或修改任何 Lean 模型。

| 项目 | 说明 |
| --- | --- |
| 涉及条文 | 153、172、194、200–204、278、285、465、490、502、509、533、538–543、560、561、565–567、574、580、582、620–623、752、793、795、799、801、806、807、899、900、903、912、922、937、960、1135、1138、1140、1154、1199、1200、1260（共 54 条） |
| 既有模块数 | 30 个，主要位于 `Contracts`、`GeneralProvisions`、`Succession`、`Tort` |
| 登记内容 | 每条仅记录 `law_id`、`article`、已有 `module` 与公开 `theorem` 证人；不改变定理陈述或证明 |
| 覆盖效果 | 《民法典》已登记条文由 158/1260（12.54%）提升至 212/1260（16.83%），未登记条文由 1102 减至 1048 |

**复核范围。** 登记使用仓库 `semantic_coverage.py --discover-unregistered` 识别出的已建模未登记条目；各定理对具体条文的实质对应仍待独立法学与工程复核。本次仅补登记，不将既有证明视为法学确认。

**验证。** `python scripts/semantic_coverage.py --law-id cn_03_001 --json`（登记前 158、登记后 212）；`python scripts/verify_all.py --stage topic --base origin/main`；`python scripts/verify_all.py --stage checks --base origin/main`；`python scripts/check_semantics_conformance.py --base origin/main`（无新增或修改的 Semantics 模块）。
