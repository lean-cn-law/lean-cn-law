# 动植物检疫徇私舞弊罪、动植物检疫失职罪：刑法第413条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-animal-plant-quarantine-malpractice.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantQuarantineMalpracticeCrime.lean) · [映射分片](../../mapping/criminal/criminal-animal-plant-quarantine-malpractice.md)

《刑法》第413条共两款：第1款，动植物检疫机关的检疫人员徇私舞弊，伪造检疫结果的，处五年以下有期徒刑或者拘役；造成严重后果的，处五年以上十年以下有期徒刑。第2款，前款所列人员严重不负责任，对应当检疫的检疫物不检疫，或者延误检疫出证、错误出证，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百一十三条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“动植物检疫机关的检疫人员”“徇私舞弊”“伪造检疫结果”“严重不负责任”“应当检疫的检疫物”“延误检疫出证”“错误出证”“严重后果”“重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第413条第1款（构成要件）**：动植物检疫机关的检疫人员徇私舞弊 ∧ 伪造检疫结果 → 构成要件成立。
- **第413条第1款（两档法定刑）**：构成要件成立且未造成严重后果 → 基本档；构成要件成立且造成严重后果 → 加重档；两档互斥。
- **第413条第1款有期徒刑幅度**：基本档五年以下 = 6–60 个月；加重档五年以上十年以下 = 60–120 个月。
- **第413条第2款（构成要件）**：前款所列人员严重不负责任 ∧ （对应当检疫的检疫物不检疫 ∨ 延误检疫出证 ∨ 错误出证） ∧ 致使国家利益遭受重大损失 → 构成要件成立。
- **第413条第2款有期徒刑幅度**：三年以下 = 6–36 个月。

## 算例与边界

- 第1款二要件合取、第2款合取 + 三选一：全部条件成立 → 成立；任一要件明确否定 → 否定；无任何要件被明确否定而有未定 → 未定。
- 两档互斥：第1款构成要件成立且严重后果未定时，两档均为未定。
- 月数边界：6–60 档 5 个月否定、6 与 60 个月成立、61 个月否定；60–120 档 59 个月否定、60 与 120 个月成立、121 个月否定；6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定。

## 待法学复核的问题

1. **“动植物检疫机关的检疫人员”**：范围。
2. **“伪造检疫结果”**：行为形式。
3. **“严重不负责任”**：认定标准。
4. **“延误检疫出证”“错误出证”**：行为形式。
5. **“严重后果”“重大损失”**：认定标准。
6. **与受贿罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第413条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.AnimalPlantQuarantineMalpracticeCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/AnimalPlantQuarantineMalpracticeCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
