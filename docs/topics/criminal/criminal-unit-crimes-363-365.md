# 本节单位犯罪的处罚：刑法第366条对第363、364、365条之罪的适用

[English](../../en/topics/criminal/criminal-unit-crimes-363-365.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean) · [映射分片](../../mapping/criminal/criminal-unit-crimes-363-365.md)

《刑法》第366条规定：单位犯本节第三百六十三条、第三百六十四条、第三百六十五条规定之罪的，对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照各该条的规定处罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百六十六条；辅助法源为第三百六十三条、第三百六十四条、第三百六十五条（界定“本节规定之罪”的范围）。
- 与同章其他条文不重复。
- 未纳入：第363条、第364条、第365条各自的构成要件与法定刑；“单位”“直接负责的主管人员和其他直接责任人员”的认定与罚金数额。

## 模型核到的边界

- **第366条对第363条之罪**：单位 ∧ 犯第363条规定之罪 → 对单位判处罚金，并对其直接负责的主管人员和其他直接责任人员，依照第363条的规定处罚。
- **第366条对第364条之罪**：单位 ∧ 犯第364条规定之罪 → 同上，依照第364条的规定处罚。
- **第366条对第365条之罪**：单位 ∧ 犯第365条规定之罪 → 同上，依照第365条的规定处罚。

## 算例与边界

- 单位与所犯之罪均成立 → 成立；非单位或未犯该条之罪 → 否定；有未定 → 未定。
- 三个模型分别对应三条罪名，互不替代：仅在犯第363条规定之罪时适用第363条对单位犯罪的处罚，其余同理。

## 待法学复核的问题

1. **“本节……规定之罪”**：第363条至第365条范围内各款罪名的完整范围（含第363条第2款提供书号、第364条第2款组织播放等款）。
2. **“依照各该条的规定处罚”**：直接负责的主管人员和其他直接责任人员是否适用各该条法定刑档次。
3. **单位犯罪与个人犯罪的界限**：以单位名义、为单位利益实施等情形。

## 范围与验证

- 模型证明的是第366条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.UnitCrimesSection363To365`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/UnitCrimesSection363To365.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
