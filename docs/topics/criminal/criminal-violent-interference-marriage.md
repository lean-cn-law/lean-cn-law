# 暴力干涉婚姻自由：刑法第257条的构成要件、两档法定刑、有期徒刑幅度与告诉才处理

[English](../../en/topics/criminal/criminal-violent-interference-marriage.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean) · [映射分片](../../mapping/criminal/criminal-violent-interference-marriage.md)

《刑法》第257条规定：以暴力干涉他人婚姻自由的，处二年以下有期徒刑或者拘役。犯前款罪，致使被害人死亡的，处二年以上七年以下有期徒刑。第一款罪，告诉的才处理。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第二百五十七条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“以暴力”“干涉他人婚姻自由”“致使被害人死亡”的认定，告诉的主体与程序（含第98条），自首立功、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第257条第1款（构成要件）**：以暴力 ∧ 干涉他人婚姻自由 → 构成要件成立。
- **第257条两档法定刑**：构成要件成立且未致使被害人死亡 → 基本档（二年以下有期徒刑或者拘役）；构成要件成立且致使被害人死亡 → 结果加重档（二年以上七年以下有期徒刑）；两档互斥。
- **有期徒刑月数**：基本档 6–24 个月；加重档 24–84 个月。
- **第257条第3款（告诉才处理）**：不属第2款致使被害人死亡的结果加重情形（即属第一款罪）→ 告诉才处理成立；属第2款之罪 → 不适用告诉才处理。

## 算例与边界

- 以暴力 + 干涉婚姻自由 → 构成要件成立；任一否定 → 否定；暴力未定而干涉成立 → 未定。
- 两档选择：未致使死亡 → 基本档；致使被害人死亡 → 加重档；构成要件否定 → 两档均不成立。
- 月数边界：基本档 5 否定、6 与 24 成立、25 否定；加重档 23 否定、24 与 84 成立、85 否定。
- 告诉才处理：不属第2款结果加重情形 → 成立；属第2款 → 不成立；未定 → 未定。

## 待法学复核的问题

1. **“以暴力”“干涉他人婚姻自由”**：暴力程度与婚姻自由的范围（含订婚、结婚、离婚等）。
2. **第2款“致使被害人死亡”**：因果关系与罪过形态。
3. **第3款**：告诉的主体与程序（含第98条的代告诉）；第2款之罪是否属公诉。

## 范围与验证

- 模型证明的是第257条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ViolentInterferenceMarriageCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ViolentInterferenceMarriageCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
