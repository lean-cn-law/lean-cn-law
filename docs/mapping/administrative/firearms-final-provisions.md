## 《枪支管理法》第四十六至五十条：枪支定义、特别管理与附则（专题批次）

《中华人民共和国枪支管理法》（cn_04_030，2015-04-24 修正并施行）本批覆盖第 46 条枪支定义三要件、第 47 条气步枪配置与三类管理办法制定主体（三款）、第 48 条主要零部件与弹药适用范围、第 49 条枪支管理证件制定主体、第 50 条 1996-10-01 施行日期。本批完成《枪支管理法》50/50 条开放 PR 覆盖。

模块 `CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions`，命名空间同。与既有 `FirearmsControl.*` 模块及前三批次不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第46条 | 以火药或压缩气体等为动力 ∧ 利用管状器具发射金属弹丸或其他物质 ∧ 足以致人伤亡或丧失知觉 → 属于本法所称枪支；要件不全视为未触发。 | `art46_iff`, `art46_negated_iff`, `art46_edges` |
| 第47条第1款 | 为开展游艺活动 ∧ 气步枪口径≤4.5毫米（精确 Nat 十分之一毫米值≤45，边界44/45/46）→ 可以配置；同时具体管理办法须由国务院公安部门制定；两项均满足方成立。 | `art47_paragraph1_iff`, `art47_paragraph1_negated_iff`, `art47_paragraph1_edges` |
| 第47条第2款 | 影视剧道具枪支管理办法由国务院公安部门制定 ∧ 会同国务院广播电影电视行政主管部门 → 成立。 | `art47_paragraph2_iff`, `art47_paragraph2_negated_iff`, `art47_paragraph2_edges` |
| 第47条第3款 | 博物馆、纪念馆、展览馆保存或者展览枪支管理办法由国务院公安部门制定 ∧ 会同国务院有关行政主管部门 → 成立。 | `art47_paragraph3_iff`, `art47_paragraph3_negated_iff`, `art47_paragraph3_edges` |
| 第48条 | 枪支主要零部件 ∨ 用于枪支的弹药 → 适用本法有关规定；两类对象均不成立视为未触发。 | `art48_iff`, `art48_negated_iff`, `art48_edges` |
| 第49条 | 枪支管理证件经制定 ∧ 制定主体为国务院公安部门 → 成立。 | `art49_iff`, `art49_negated_iff`, `art49_edges` |
| 第50条 | 自1996-10-01起施行；有效公历日期不早于1996-10-01成立，早于否定，无效日期未决。 | `art50_effective_iff`, `art50_effective_date_boundary` |

**未纳入本批。** 本法全部条文本批次后已由开放 PR 覆盖；历史版本溯及力、开放要件“等”及具体办法内容留待法学复核与有权解释核定。第47条第1款口径 4.5 毫米按十分之一毫米整数 45 精确建模。

**适用说明。** 本批 7 个模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），日期模型另给出无效日期未决刻画；以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Administrative.FirearmsControl.FinalProvisions`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Administrative/FirearmsControl/FinalProvisions.lean --check-downstream`（生成 24 个候选：24 有效、0 无效；拦截 24/24，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_030/articles/第046、047、048、049、050条.md`；全国覆盖登记见 [`data/semantic_coverage/firearms-final-provisions.json`](../../../data/semantic_coverage/firearms-final-provisions.json)。
