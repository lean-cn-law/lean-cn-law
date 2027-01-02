## 《社区矫正法》第五十条：逃跑对象的追捕与协助

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：被裁定撤销缓刑、假释和被决定收监执行的社区矫正对象逃跑的，由公安机关追捕，社区矫正机构、有关单位和个人予以协助。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture`，命名空间 `CnLaw.Semantics.CommunityCorrections.EscapeCapture`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第50条（公安机关追捕） | 对象逃跑 ∧ 由公安机关追捕 → 第50条追捕要求成立。 | `art50_capture_iff`, `art50_capture_negated_iff`, `art50_capture_edges` |
| 第50条（协助） | 对象逃跑 ∧ 社区矫正机构、有关单位和个人予以协助 → 第50条协助要求成立。 | `art50_assistance_iff`, `art50_assistance_negated_iff`, `art50_assistance_edges` |

**未纳入本模块。** “被裁定撤销缓刑、假释”“被决定收监执行”“逃跑”“追捕”“社区矫正机构、有关单位和个人”的认定，均由外部规范或事实核定。

**适用说明。** 第50条两组规则均为二要件合取。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.EscapeCapture.lean --check-downstream`（生成 12 个候选：12 有效、0 无效；拦截 12/12，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第050条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-escape-capture.json`](../../../data/semantic_coverage/community-corrections-escape-capture.json)。
