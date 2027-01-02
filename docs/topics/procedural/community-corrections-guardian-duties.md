# 未成年社区矫正对象监护人的监护责任：社区矫正法第53条

[English](../../en/topics/procedural/community-corrections-guardian-duties.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/GuardianDuties.lean) · [映射分片](../../mapping/procedural/community-corrections-guardian-duties.md)

《社区矫正法》第53条规定：未成年社区矫正对象的监护人应当履行监护责任，承担抚养、管教等义务。监护人怠于履行监护职责的，社区矫正机构应当督促、教育其履行监护责任。监护人拒不履行监护职责的，通知有关部门依法作出处理。

## 法源与范围

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）。
- 与既有 `CommunityCorrections` 模块不重复。
- 未纳入：“监护责任”“抚养、管教等义务”“怠于履行”“督促、教育”“拒不履行”“有关部门依法作出处理”的认定。

## 模型核到的边界

- **第53条第一款**：监护人 ∧ 履行监护责任 ∧ 承担抚养、管教等义务。
- **第53条第二款第一句**：怠于履行 ∧ 督促、教育。
- **第53条第二款第二句**：拒不履行 ∧ 通知有关部门依法处理。

## 算例与边界

- 合取结构：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“监护责任”“抚养、管教等义务”**：与民法典监护制度衔接。
2. **“怠于履行”“拒不履行”**：区分标准。
3. **“有关部门依法作出处理”**：部门与措施。

## 范围与验证

- 模型证明的是第53条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.GuardianDuties.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
