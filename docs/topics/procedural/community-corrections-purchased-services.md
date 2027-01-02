# 购买社会工作服务、项目委托与跨地区帮扶交流：社区矫正法第40条

[English](../../en/topics/procedural/community-corrections-purchased-services.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/PurchasedServices.lean) · [映射分片](../../mapping/procedural/community-corrections-purchased-services.md)

《社区矫正法》第40条规定：社区矫正机构可以通过公开择优购买社区矫正社会工作服务或者其他社会服务，为社区矫正对象在教育、心理辅导、职业技能培训、社会关系改善等方面提供必要的帮扶。社区矫正机构也可以通过项目委托社会组织等方式开展上述帮扶活动。国家鼓励有经验和资源的社会组织跨地区开展帮扶交流和示范活动。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“公开择优购买”“社会工作服务或者其他社会服务”“项目委托社会组织等方式”“有经验和资源的社会组织”“跨地区”的认定。

## 模型核到的边界

- **第40条第一款**：公开择优购买服务 ∧ 在教育、心理辅导、职业技能培训、社会关系改善等方面帮扶。
- **第40条第二款第一句**：项目委托社会组织等方式 ∧ 开展帮扶活动。
- **第40条第二款第二句**：国家鼓励有经验资源社会组织 ∧ 跨地区开展帮扶交流和示范活动。

## 算例与边界

- 二要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“公开择优购买”**：程序。
2. **“项目委托社会组织等方式”**：形式。
3. **“帮扶交流和示范活动”**：范围。

## 范围与验证

- 模型证明的是第40条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.PurchasedServices.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
