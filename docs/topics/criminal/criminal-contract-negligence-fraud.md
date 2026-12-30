# 国家机关工作人员签订、履行合同失职被骗罪：刑法第406条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-contract-negligence-fraud.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean) · [映射分片](../../mapping/criminal/criminal-contract-negligence-fraud.md)

《刑法》第406条规定：国家机关工作人员在签订、履行合同过程中，因严重不负责任被诈骗，致使国家利益遭受重大损失的，处三年以下有期徒刑或者拘役；致使国家利益遭受特别重大损失的，处三年以上七年以下有期徒刑。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第四百零六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家机关工作人员”“签订、履行合同过程中”“严重不负责任”“被诈骗”“重大损失”“特别重大损失”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第406条（构成要件）**：国家机关工作人员在签订、履行合同过程中 ∧ 因严重不负责任被诈骗 ∧ 致使国家利益遭受重大损失 → 构成要件成立。
- **第406条（两档法定刑）**：构成要件成立且未致使特别重大损失 → 基本档；构成要件成立且致使特别重大损失 → 加重档；两档互斥。
- **第406条有期徒刑幅度**：基本档三年以下 = 6–36 个月；加重档三年以上七年以下 = 36–84 个月。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。
- 两档互斥：构成要件成立且特别重大损失未定时，两档均为未定。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；36–84 档 35 个月否定、36 与 84 个月成立、85 个月否定。

## 待法学复核的问题

1. **“国家机关工作人员”**：范围。
2. **“签订、履行合同过程中”**：时点与范围。
3. **“严重不负责任”**：认定标准。
4. **“重大损失”“特别重大损失”**：数额标准。
5. **与玩忽职守罪等的竞合**：留待法学复核。

## 范围与验证

- 模型证明的是第406条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ContractNegligenceFraudCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ContractNegligenceFraudCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
