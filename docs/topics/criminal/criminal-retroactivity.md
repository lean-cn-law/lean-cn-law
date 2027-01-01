# 刑法溯及力（从旧兼从轻）：刑法第12条

[English](../../en/topics/criminal/criminal-retroactivity.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/RetroactivityCrime.lean) · [映射分片](../../mapping/criminal/criminal-retroactivity.md)

《刑法》第12条规定：中华人民共和国成立以后本法施行以前的行为，如果当时的法律不认为是犯罪的，适用当时的法律；如果当时的法律认为是犯罪的，依照本法总则第四章第八节的规定应当追诉的，按照当时的法律追究刑事责任，但是如果本法不认为是犯罪或者处刑较轻的，适用本法。本法施行以前，依照当时的法律已经作出的生效判决，继续有效。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第十二条。
- 与既有模块不重复。
- 未纳入：“当时的法律”“依照本法总则第四章第八节的规定应当追诉”“处刑较轻”“生效判决”的认定。

## 模型核到的边界

- **第12条第一款第一句（旧法不认为犯罪）**：中华人民共和国成立以后本法施行以前的行为 ∧ 当时的法律不认为是犯罪 → 适用当时的法律。
- **第12条第一款第二句（从旧兼从轻）**：行为发生于中华人民共和国成立以后本法施行以前 ∧ 当时的法律认为是犯罪 ∧ 依照本法总则第四章第八节的规定应当追诉 ∧ 本法不认为是犯罪或者处刑较轻 → 适用本法；否则 → 按照当时的法律追究刑事责任；两档互斥。
- **第12条第二款（已生效判决继续有效）**：本法施行以前，依照当时的法律已经作出的生效判决 → 继续有效。

## 算例与边界

- 两档互斥：从新从轻要件成立时从旧档否定；要件未定时两档均为未定。

## 待法学复核的问题

1. **“当时的法律”**：范围（含司法解释、单行刑法）。
2. **“应当追诉”**：与第四章第八节追诉期限的衔接。
3. **“处刑较轻”**：比较标准。
4. **“生效判决”**：认定。

## 范围与验证

- 模型证明的是第12条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.GeneralProvisions.RetroactivityCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
