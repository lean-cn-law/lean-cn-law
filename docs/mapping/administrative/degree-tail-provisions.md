## 《学位法》第三十六条、第三十八条、第四十二条至第四十五条：信息化、证书无效、军队学位、名誉博士、境外学位与施行（专题批次）

《中华人民共和国学位法》（cn_04_079，2024-04-26 通过，2025-01-01 施行）本批覆盖第 36 条学位信息管理信息化、第 38 条违法授予/颁证宣布无效并依教育法处理、第 42 条军队学位委员会、第 43 条名誉博士学位（三款）、第 44 条境外个人/境外授予/境外机构境内授予/证书承认（四款）、第 45 条施行日期与《学位条例》同时废止（两模型）。至此该法 45/45 条均有开放 PR 覆盖。

模块 `CnLaw.Semantics.Administrative.Degree.TailProvisions`，命名空间同。与既有 `Degree.*` 模块及前两批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第36条 | 加强信息化建设 ∧ 完善学位信息管理系统 ∧ 依法向社会提供信息服务 → 第36条要求成立。 | `art36_iff`, `art36_negated_iff`, `art36_edges` |
| 第38条 | 违法授予学位/颁发证书时，教育行政部门宣布证书无效 ∧ 依教育法处理；违法不成立视为未触发。 | `art38_iff`, `art38_negated_iff`, `art38_edges` |
| 第42条 | 军队设学位委员会 ∧ 依本法管理军队院校和科研机构学位工作 → 第42条要求成立。 | `art42_iff`, `art42_negated_iff`, `art42_edges` |
| 第43条第1款 | 学术/专门领域或科教文化交流突出贡献，或者对世界和平与人类发展重大贡献的个人，可授予名誉博士（条件规范，析取前提）。 | `art43_paragraph1_iff`, `art43_paragraph1_negated_iff`, `art43_paragraph1_edges` |
| 第43条第2款 | 具博士授予资格单位 ∧ 学位评定委员会审议通过 ∧ 报国务院学位委员会批准时，可向符合条件个人授予名誉博士；前提不成立视为未触发。 | `art43_paragraph2_iff`, `art43_paragraph2_negated_iff`, `art43_paragraph2_edges` |
| 第43条第3款 | 授予具体办法 ∧ 撤销具体办法均由国务院学位委员会制定 → 第3款要求成立。 | `art43_paragraph3_iff`, `art43_paragraph3_negated_iff`, `art43_paragraph3_edges` |
| 第44条（四款） | 境外个人申请满足条件程序时授予；境外授予适用本法；境外机构境内授予遵守中国法律法规；境外证书承认严格依国家规定。 | `art44_paragraph1_iff` 等四组定理 |
| 第45条（两模型） | 合法公历日期 ≥ 2025-01-01 为施行（精确 Ymd）；本法施行时《学位条例》同时废止（条件规范）。 | `art45_commencement_iff`, `art45_repeal_iff` 等 |

**未纳入本批。** 信息化、证书无效处理、军队学位管理、名誉博士及境外学位承认的具体认定，由外部事实或有权解释核定；第 45 条公布日为 2024-04-26，施行日 2025-01-01，非法日期失败关闭。

**适用说明。** 本批 12 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值；第 38、43 条第 1、2 款、44 条第 1–3 款和 45 条废止采用 `condition.not.or consequence`。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.Degree.TailProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/Degree/TailProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_079/articles/第036、038、042、043、044、045条.md`；全国覆盖登记见 [`data/semantic_coverage/degree-tail-provisions.json`](../../../data/semantic_coverage/degree-tail-provisions.json)。
