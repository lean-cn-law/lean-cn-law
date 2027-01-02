# 战时拒不救治伤病军人罪：刑法第445条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-wartime-refusal-to-rescue-soldiers.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRefusalToRescueSoldiersCrime.lean) · [映射分片](../../mapping/criminal/criminal-wartime-refusal-to-rescue-soldiers.md)

《刑法》第445条规定：战时在救护治疗职位上，有条件救治而拒不救治危重伤病军人的，处五年以下有期徒刑或者拘役；造成伤病军人重残、死亡或者有其他严重情节的，处五年以上十年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百四十五条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“战时”“救护治疗职位”“有条件救治”“危重伤病军人”“重残、死亡”“其他严重情节”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第445条（构成要件）**：战时在救护治疗职位上 ∧ 有条件救治 ∧ 拒不救治危重伤病军人 → 构成要件成立。
- **第445条（两档法定刑）**：构成要件成立且未造成重残、死亡等 → 基本档；构成要件成立且造成伤病军人重残、死亡或者有其他严重情节 → 加重档；两档互斥。
- **第445条有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上十年以下 = 60–120 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且加重情形未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–120 档 59 个月否定、60 与 120 个月成立、121 个月否定。

## 待法学复核的问题

1. **“战时”**：与第451条“本章所称战时”的衔接。
2. **“救护治疗职位”**：人员范围。
3. **“有条件救治”**：判断标准。
4. **“危重伤病军人”**：认定标准。
5. **“重残、死亡”“其他严重情节”**：认定标准。

## 范围与验证

- 模型证明的是第445条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeRefusalToRescueSoldiersCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeRefusalToRescueSoldiersCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
