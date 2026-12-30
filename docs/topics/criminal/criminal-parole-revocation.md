# 假释撤销：刑法第86条的撤销事由与处理档次

[English](../../en/topics/criminal/criminal-parole-revocation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ParoleRevocationCrime.lean) · [映射分片](../../mapping/criminal/criminal-parole-revocation.md)

《刑法》第86条规定：被假释的犯罪分子，在假释考验期限内犯新罪，应当撤销假释，依照本法第七十一条的规定实行数罪并罚。在假释考验期限内，发现被假释的犯罪分子在判决宣告以前还有其他罪没有判决的，应当撤销假释，依照本法第七十条的规定实行数罪并罚。被假释的犯罪分子，在假释考验期限内，有违反法律、行政法规或者国务院有关部门关于假释的监督管理规定的行为，尚未构成新的犯罪的，应当依照法定程序撤销假释，收监执行未执行完毕的刑罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十六条。
- 与既有总则模块不重复。
- 未纳入：“假释考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“违反假释监督管理规定”“尚未构成新的犯罪”的认定，第70条、第71条数罪并罚的具体规则、第85条考验期满的处理、刑期计算。

## 模型核到的边界

- **第86条第一、二款（撤销事由）**：假释考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决 → 应当撤销假释的事由成立。
- **第86条第三款（撤销事由）**：有违反假释监督管理规定的行为 ∧ 尚未构成新的犯罪 → 应当依照法定程序撤销假释的事由成立。
- **第86条撤销后处理档次**：事由成立且因新罪或漏罪撤销 → 依照第71条或第70条实行数罪并罚；事由成立且非因新罪或漏罪撤销 → 收监执行未执行完毕的刑罚；两档互斥。

## 算例与边界

- 第一、二款：犯新罪或发现漏罪之一成立 → 成立；二者均否定 → 否定；一项未定、另一项否定 → 未定。
- 第三款：违反监督管理规定与尚未构成新罪须同时成立；任一要件否定 → 否定。
- 两档互斥：事由成立且是否因新罪或漏罪撤销未定时，两档均为未定。

## 待法学复核的问题

1. **“假释考验期限内”**：与第83条假释考验期限的衔接。
2. **“发现判决宣告以前还有其他罪没有判决”**：认定标准。
3. **“违反假释监督管理规定”**：范围。
4. **与第70条、第71条数罪并罚规则的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第86条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ParoleRevocationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ParoleRevocationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
