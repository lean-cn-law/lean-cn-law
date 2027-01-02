# 联合国及其专门机构会议代表与人员的待遇：外交特权与豁免条例第24条

[English](../../en/topics/constitutional/diplomatic-privileges-un-personnel.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-un-personnel.md)

《外交特权与豁免条例》第24条规定来华参加联合国及其专门机构国际会议的外国代表、临时来华联合国官员专家及驻华代表机构人员的待遇，按中国已加入的国际公约和有关协议办理。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：联合国人员范围、有关国际公约及协议适用的具体认定。

## 模型核到的边界

- **第24条**：属于列举联合国人员范围 ∧ 其待遇按中国已加入的有关国际公约和中国与有关国际组织签订的协议办理。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“有关国际公约”**：公约清单与保留。
2. **“有关国际组织签订的协议”**：协议效力层级与适用范围。

## 范围与验证

- 模型证明的是第24条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.UNMeetingsAndPersonnel`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/UNMeetingsAndPersonnel.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
