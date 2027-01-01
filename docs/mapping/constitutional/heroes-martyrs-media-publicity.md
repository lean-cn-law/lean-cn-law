## 《英雄烈士保护法》第十九条：广播电视报刊出版及互联网信息服务提供者广泛宣传

《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）第十九条规定广播电台、电视台、报刊出版单位、互联网信息服务提供者通过播放刊登作品、发布公益广告、开设专栏等方式广泛宣传英雄烈士事迹和精神。

模块 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`，命名空间 `CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`。与既有 `HeroesMartyrs` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第19条（媒体宣传） | 媒体及互联网信息服务提供者通过所述方式 ∧ 广泛宣传英雄烈士事迹精神 → 第19条要求成立。 | `art19_media_publicity_iff`, `art19_media_publicity_negated_iff`, `art19_media_publicity_edges` |

**未纳入本模块。** 媒体及互联网信息服务提供者宣传方式与广泛宣传的具体认定，均由外部事实或有权解释核定。

**适用说明。** 第19条为两要件合取。模型给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean --check-downstream`（生成 6 个候选：6 有效、0 无效；拦截 6/6，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_02_045/articles/第019条.md`；全国覆盖登记见 [`data/semantic_coverage/heroes-martyrs-media-publicity.json`](../../../data/semantic_coverage/heroes-martyrs-media-publicity.json)。
