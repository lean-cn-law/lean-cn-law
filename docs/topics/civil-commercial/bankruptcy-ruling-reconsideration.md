# 对法院裁定的复议申请：企业破产法第66条

[English](../../en/topics/civil-commercial/bankruptcy-ruling-reconsideration.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/RulingReconsideration.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-ruling-reconsideration.md)

《企业破产法》第66条规定：债权人对人民法院依照本法第六十五条第一款作出的裁定不服的，债权额占无财产担保债权总额二分之一以上的债权人对人民法院依照本法第六十五条第二款作出的裁定不服的，可以自裁定宣布之日或者收到通知之日起十五日内向该人民法院申请复议。复议期间不停止裁定的执行。

## 法源与范围

- 《中华人民共和国企业破产法》（cn_03_020，2006-08-27 通过，2007-06-01 施行）。
- 与既有 `Bankruptcy` 模块不重复。
- 未纳入：主体资格、十五日期限与复议不停止执行的具体认定。

## 模型核到的边界

- **第66条**：符合主体条件的债权人对第65条相关裁定不服 ∧ 无财产担保债权总额 > 0 且 2×所代表债权额 ≥ 总额 ∧ 申请天数 ≤ 15 ∧ 复议期间不停止裁定执行。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“债权额占无财产担保债权总额二分之一以上”**：单一债权人与多人合计计算。
2. **“十五日内”**：期限起算与顺延。

## 范围与验证

- 模型证明的是第66条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/Bankruptcy/RulingReconsideration.lean --check-downstream`：生成 20 个候选（拦截 20/20，存活 0 个，无效变异 2 个）。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
