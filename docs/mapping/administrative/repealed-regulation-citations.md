## 五处现行行政法规仍援引已废止的行政法规

行政法规扫描器把「被援引法规是否已废止」建立在废止登记表的 `repealed_on` 字段上，
但固定镜像中有 80 部已废止法规该字段为空，因此被静默跳过。本专题核验其中五处
**援引方现行有效、被援引法规已整体废止**的条文。

新增模块 `CnLaw.Semantics.Administrative.RepealedReference.CitedRepealedRegulations`，
命名空间 `CnLaw.Semantics.RepealedRegulationCitations`。固定语料 `lexifina/china-law@8cfb75cf`，
核验基准日 2026-12-12。

| 援引方（现行有效） | 所援引的已废止法规 | 废止依据 |
| --- | --- | --- |
| 《城镇集体所有制企业条例》第 20 条 | 《企业法人登记管理条例》 | 《市场主体登记管理条例》第 55 条（2022-03-01） |
| 《废弃电器电子产品回收处理管理条例》第 22 条 | 《公司登记管理条例》 | 《市场主体登记管理条例》第 55 条（2022-03-01） |
| 《规章制定程序条例》第 34 条 | 《法规规章备案条例》 | 《法规规章备案审查条例》第 26 条（2024-11-01） |
| 《金融机构撤销条例》第 34 条 | 《非法金融机构和非法金融业务活动取缔办法》 | 《防范和处置非法集资条例》第 40 条（2021-05-01） |
| 《医疗事故处理条例》第 60 条第 2 款 | 《计划生育技术服务管理条例》 | 2021-09-09 国务院废止决定 |

证明：`collectiveEnterprise_art20_cites_repealed`、`weee_art22_cites_repealed`、
`ruleMaking_art34_cites_repealed`、`financialRevocation_art34_cites_repealed`、
`medicalMalpractice_art60_cites_repealed`，合并结论 `all_five_cite_repealed`；
`five_distinct_repealed_targets` 证明五处分别落在五部不同法规上；
`all_five_were_valid_when_enacted` 证明这些援引在制定时指向的是当时的有效法规。

**与条号重排专题的区别**：这里条号没有位移，失效来自被援引法规的整体废止。
因此不存在「改指同法另一条」的补正路径，只能改指承继规范，或由制定机关修改条文。

模型只判断「援引方现行有效」与「被援引法规在基准日已废止」两个事实；
不判断个案应适用哪部承继规范，不认定瑕疵属于立法技术瑕疵、解释空白还是有意留白。

## 查重与覆盖说明

`results/admin_regs/faults.jsonl` 现有 57 条 `refToInactive`，但**不含本专题五处**：
扫描器 `build_repealed_registry` 只接受 `repealed_on` 非空的废止条目，
而这五部法规在 `corpus/catalog/admin_regulations_lock.json` 中 `repealed_on` 与 `repealed_by` 均为空
（`reconciliation_reason` 为 `mirror_repeal_confirmed`）。这不是个别遗漏：
99 部已废止行政法规中只有 19 部填了废止日期。

既有专题 `docs/mapping/administrative/cross-reference-renumber.md` 处理条号位移，
`docs/mapping/civil-commercial/company-law-art146-citation.md` 处理公司法第 146 条位移，
均与本专题不同。本专题是行政法规层「被援引法规整体废止」的第一批核验。
