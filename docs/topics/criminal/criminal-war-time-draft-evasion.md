# 战时拒绝、逃避征召、军事训练罪、战时拒绝、逃避服役罪：刑法第376条的构成要件与有期徒刑幅度

[English](../../en/topics/criminal/criminal-war-time-draft-evasion.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean) · [映射分片](../../mapping/criminal/criminal-war-time-draft-evasion.md)

《刑法》第376条共两款：第1款，预备役人员战时拒绝、逃避征召或者军事训练，情节严重的，处三年以下有期徒刑或者拘役。第2款，公民战时拒绝、逃避服役，情节严重的，处二年以下有期徒刑或者拘役。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百七十六条；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复（含第371条军事禁区、军事管理区之罪与第373条煽动军人逃离部队罪）。
- 未纳入：“预备役人员”“战时”“征召”“军事训练”“服役”“情节严重”的认定，自首立功、数罪并罚与宣告刑裁量，拘役的具体适用。

## 模型核到的边界

- **第376条第1款（构成要件）**：预备役人员 ∧ 战时拒绝、逃避征召或者军事训练 ∧ 情节严重 → 构成要件成立。
- **第376条第1款有期徒刑幅度**：三年以下 = 6–36 个月。
- **第376条第2款（构成要件）**：公民 ∧ 战时拒绝、逃避服役 ∧ 情节严重 → 构成要件成立。
- **第376条第2款有期徒刑幅度**：二年以下 = 6–24 个月。

## 算例与边界

- 两款均为三要件合取：任一要件否定 → 否定；没有否定且至少一项未定 → 未定；全部成立 → 成立。
- 月数边界：6–36 档 5 个月否定、6 与 36 个月成立、37 个月否定；6–24 档 5 个月否定、6 与 24 个月成立、25 个月否定。

## 待法学复核的问题

1. **主体身份**。第1款的 `isReservePersonnel` 可对照[预备役人员法第2条](https://tyjrswj.beijing.gov.cn/fwzl/yjyf/202301/t20230103_2889927.html)核实。仅有公民身份证明不足以认定预备役身份。第2款核对 `isCitizen`。
2. **战时**。两款均把战时纳入行为字段。刑法第451条使用“本章”一词，跨章适用仍需复核。其他行为事实已经成立、战时条件尚未查明时，相应字段取 `.undetermined`。
3. **行为范围**。第1款的 `refusesOrEvadesCallUpOrTrainingInWartime` 可对照[预备役人员法第26、32、36条](https://tyjrswj.beijing.gov.cn/fwzl/yjyf/202301/t20230103_2889927.html)核验训练及征召记录。第2款的 `refusesOrEvadesMilitaryServiceInWartime` 需核实服役义务与行为。[兵役法第57条](https://tyjrt.jl.gov.cn/gk/zcfg2022/zh_415516/202207/t20220711_8506827.html)区分登记、征集服现役、军事训练与征召。仅凭登记环节的问题，不能确认上述任一行为字段成立。
4. **情节严重**。两款分别核验 `seriousCircumstances`。主体和行为均成立时，情节严重未定则结果为 `.undetermined`，情节严重被否定则结果为 `.negated`。模型未设定严重程度的阈值。

## 范围与验证

- 模型证明的是第376条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.WartimeDraftEvasionCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main` 的结果见对应提交的 CI。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/WartimeDraftEvasionCrime.lean --check-downstream`：生成 46 个候选，本地按默认上限确定性选取 24 个，全部有效且均被拦截。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
