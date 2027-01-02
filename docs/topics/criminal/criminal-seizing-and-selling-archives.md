# 抢夺、窃取国有档案与擅自出卖、转让国有档案：刑法第329条的构成要件、有期徒刑幅度与从一重处罚规则

[English](../../en/topics/criminal/criminal-seizing-and-selling-archives.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/SeizingAndSellingArchivesCrimes.lean) · [映射分片](../../mapping/criminal/criminal-seizing-and-selling-archives.md)

《刑法》第329条规定：抢夺、窃取国家所有的档案的，处五年以下有期徒刑或者拘役。违反档案法的规定，擅自出卖、转让国家所有的档案，情节严重的，处三年以下有期徒刑或者拘役。有前两款行为，同时又构成本法规定的其他犯罪的，依照处罚较重的规定定罪处罚。本专题分离第1款抢夺、窃取国有档案罪，第2款擅自出卖、转让国有档案罪，以及第3款从一重处罚规则的构成要件与有期徒刑幅度。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第三百二十九条第一款至第三款；辅助法源为第四十五条（有期徒刑期限）与第九十九条（以上、以下、以内包括本数）。
- 与同章其他条文不重复。
- 未纳入：“国家所有的档案”“抢夺”“窃取”“违反档案法的规定”“擅自出卖”“擅自转让”“情节严重”“本法规定的其他犯罪”“处罚较重”的认定，拘役、数罪并罚与宣告刑裁量。

## 模型核到的边界

- **第1款构成要件**：抢夺国家所有的档案 ∨ 窃取国家所有的档案 → 抢夺、窃取国有档案罪构成要件成立。
- **第1款有期徒刑幅度**：五年以下为 6–60 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。
- **第2款构成要件**：违反档案法的规定 ∧（擅自出卖国家所有的档案 ∨ 擅自转让国家所有的档案）∧ 情节严重 → 擅自出卖、转让国有档案罪构成要件成立。
- **第2款有期徒刑幅度**：三年以下为 6–36 个月（第45条六个月下限、第99条“以下”包括本数）；拘役不在本模型。
- **第3款从一重处罚规则**：（有第1款行为 ∨ 有第2款行为）∧ 同时又构成本法规定的其他犯罪 → 依照处罚较重的规定定罪处罚。

## 算例与边界

- 第1款构成要件：抢夺成立或窃取成立 → 成立；两者均否定 → 否定；一项未定、另一项否定 → 未定；一项未定、另一项成立 → 成立。
- 第1款月数边界：5 否定 / 6 与 60 成立 / 61 否定。
- 第2款构成要件：违反档案法的规定、任一转让行为成立且情节严重 → 成立；两项转让行为均否定 → 否定；违反档案法规定否定 → 否定；情节严重否定 → 否定；违反档案法规定未定而其余成立 → 未定。
- 第2款月数边界：5 否定 / 6 与 36 成立 / 37 否定。
- 第3款：前两款行为任一成立且构成本法规定的其他犯罪 → 规则成立；前两款行为均否定 → 否定；不构成本法规定的其他犯罪 → 否定；前两款行为均未定而构成其他犯罪 → 未定；构成其他犯罪未定而前两款行为成立 → 未定。

## 待法学复核的问题

1. **第1款“国家所有的档案”与“抢夺”“窃取”**：档案范围（档案法）与“抢夺”“窃取”的界分。
2. **第2款“违反档案法的规定”**：所违反的档案法具体条款与“擅自出卖”“擅自转让”的认定。
3. **第2款“情节严重”**：司法解释的具体标准。
4. **第3款“本法规定的其他犯罪”“处罚较重”**：竞合时较重刑罚的比较方法与从一重处罚的适用范围。

## 范围与验证

- 模型证明的是第329条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.SeizingAndSellingArchivesCrimes`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/SeizingAndSellingArchivesCrimes.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
- 全部引文逐字核对自 `corpus/national/cn_08_001/articles/第329条.md`、`第045条.md`、`第099条.md`；全国覆盖登记见 [`data/semantic_coverage/criminal-seizing-and-selling-archives.json`](../../../data/semantic_coverage/criminal-seizing-and-selling-archives.json)。
