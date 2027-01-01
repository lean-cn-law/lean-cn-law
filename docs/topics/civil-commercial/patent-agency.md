# 专利代理机构委托与保密义务：专利法第18条

[English](../../en/topics/civil-commercial/patent-agency.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean) · [映射分片](../../mapping/civil-commercial/patent-agency.md)

《专利法》第18条分三款规定外国主体强制委托、中国主体任意委托及专利代理机构义务。

## 法源与范围

- 《中华人民共和国专利法》（cn_03_003，2020-10-17 修正，2021-06-01 施行）。
- 与既有 `Patent*` 各模块不重复。
- 未纳入：主体资格、依法设立、委托办理、保密责任及管理办法的具体认定。

## 模型核到的边界

- **第18条第1款**：无住所外国主体在华申请专利和办理其他专利事务的，须委托依法设立的专利代理机构。
- **第18条第2款**：中国单位或个人在国内申请专利和办理其他专利事务的，可以委托依法设立的专利代理机构。
- **第18条第3款**：遵守法律行政法规 ∧ 按被代理人委托办理事务 ∧ 公布或公告前对被代理人发明创造内容负保密责任 ∧ 具体管理办法由国务院规定。

## 算例与边界

- 第1、2款：未办理视为未触发而成立；办理且符合规定时成立；办理但否定时否定；未定按强克莱尼语义传播。
- 第3款：四项全成立时成立；任一项否定时否定；任一项未定时未定。

## 待法学复核的问题

1. **第1款“应当委托”**：是否包括境内有经常居所但境外注册主体。
2. **第3款“除专利申请已经公布或者公告的以外”**：公布或公告后保密义务是否完全终止。

## 范围与验证

- 模型证明的是第18条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.IntellectualProperty.PatentAgency`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/IntellectualProperty/PatentAgency.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
