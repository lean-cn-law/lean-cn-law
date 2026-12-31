## 《社区矫正法》第二十六条：了解掌握情况、核实方式、配合义务与隐私保护

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正机构应当了解掌握社区矫正对象的活动情况和行为表现。社区矫正机构可以通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人应当予以配合。社区矫正机构开展实地查访等工作时，应当保护社区矫正对象的身份信息和个人隐私。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy`，命名空间 `CnLaw.Semantics.CommunityCorrections.InformationAndPrivacy`。与既有 `CommunityCorrections` 模块不重复。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第26条第一款第一句（了解掌握） | 了解活动情况 ∧ 掌握行为表现 → 第26条第一款第一句要求成立。 | `art26_understanding_iff`, `art26_understanding_negated_iff`, `art26_understanding_edges` |
| 第26条第一款第二句（核实与配合） | 通过通信联络、信息化核查、实地查访等方式核实有关情况 ∧ 有关单位和个人予以配合 → 第26条第一款第二句要求成立。 | `art26_verification_iff`, `art26_verification_negated_iff`, `art26_verification_edges` |
| 第26条第二款（隐私保护） | 开展实地查访等工作 ∧ 保护社区矫正对象的身份信息和个人隐私 → 第26条第二款要求成立。 | `art26_privacy_protection_iff`, `art26_privacy_protection_negated_iff`, `art26_privacy_protection_edges` |

**未纳入本模块。** “活动情况和行为表现”“通信联络、信息化核查、实地查访等方式”“有关情况”“有关单位和个人”“身份信息和个人隐私”的认定，均由外部规范或事实核定。

**适用说明。** 第26条三组规则均为合取结构。所有模型均给出 `.established` 与 `.negated` 双充要刻画（#3066），二者合起来穷尽三值。以上不作为立法缺陷定性。

**验证。** `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy`；`python scripts/check_semantics_conformance.py --base origin/main`（本模块 0 项架构问题）；`python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy.lean --check-downstream`（生成 18 个候选：18 有效、0 无效；拦截 18/18，存活 0 个）。公开定理 `#print axioms` 仅依赖 `propext`、`Classical.choice`、`Quot.sound`。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第026条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-information-and-privacy.json`](../../../data/semantic_coverage/community-corrections-information-and-privacy.json)。
