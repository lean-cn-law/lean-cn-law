## 《母婴保健法》第十二、十三、十五条：婚前医学检查证明、实施办法与收费减免、医学指导（专题批次）

[《中华人民共和国母婴保健法》](https://wjw.beijing.gov.cn/zwgk_20040/zcwj2022/flfg/202304/t20230407_2992827.html)（`cn_06_011`）于 2017-11-04 第二次修正，2017-11-05 施行。本专题覆盖第12条结婚登记持有婚前医学检查证明或医学鉴定证明、第13条省级政府制定实施办法及收费标准和减免（两款）、第15条医疗保健机构医学指导，共 4 个模型。

模块 `CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`，命名空间同。与既有 `MaternalInfantHealth.*` 模块、在途第21/24条 PR 及本会话第1–6条 PR 不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第12条 | 办理结婚登记 → 持有婚前医学检查证明 ∨ 医学鉴定证明；非结婚登记视为未触发。 | `art12_iff`, `art12_negated_iff`, `art12_edges` |
| 第13条第1款 | 省级政府 → 根据本地实际情况 ∧ 制定婚前医学检查制度实施办法。 | `art13_paragraph1_iff`, `art13_paragraph1_negated_iff`, `art13_paragraph1_edges` |
| 第13条第2款 | 省级政府 → 规定合理收费标准 ∧ 对边远贫困地区或交费确有困难人员给予减免。 | `art13_paragraph2_iff`, `art13_paragraph2_negated_iff`, `art13_paragraph2_edges` |
| 第15条 | 医疗保健机构 ∧ 患严重疾病或接触致畸物质 ∧ 妊娠可能危及生命安全或严重影响健康/胎儿发育 → 予以医学指导。 | `art15_iff`, `art15_negated_iff`, `art15_edges` |

**未纳入本批。** 第34–36、38、39条留待后续批次；第1–6条已由开放 PR 处理，第21、24条已有在途 PR，不重复。婚前医学检查证明/鉴定类型、合理收费标准、边远贫困地区、交费确有困难及医学指导等认定，由外部事实或有权解释核定；本批不作为立法缺陷定性。

**适用说明。** 本批 4 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。

**验证。** `lake build CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`；`python scripts/check_semantics_conformance.py --base origin/main`；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）；`python scripts/check_anti_false_negative.py --files CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean`（0 blocking）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_06_011/articles/第012、013、015条.md`；全国覆盖登记见 [`data/semantic_coverage/maternal-health-premarital-guidance.json`](../../../data/semantic_coverage/maternal-health-premarital-guidance.json)。
