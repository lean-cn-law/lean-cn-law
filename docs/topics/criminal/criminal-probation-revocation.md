# 缓刑撤销：刑法第77条的撤销事由与处理档次

[English](../../en/topics/criminal/criminal-probation-revocation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean) · [映射分片](../../mapping/criminal/criminal-probation-revocation.md)

《刑法》第77条规定：被宣告缓刑的犯罪分子，在缓刑考验期限内犯新罪或者发现判决宣告以前还有其他罪没有判决的，应当撤销缓刑，对新犯的罪或者新发现的罪作出判决，把前罪和后罪所判处的刑罚，依照本法第六十九条的规定，决定执行的刑罚。被宣告缓刑的犯罪分子，在缓刑考验期限内，违反法律、行政法规或者国务院有关部门关于缓刑的监督管理规定，或者违反人民法院判决中的禁止令，情节严重的，应当撤销缓刑，执行原判刑罚。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第七十七条。
- 与既有总则模块不重复。
- 未纳入：“缓刑考验期限内”“犯新罪”“发现判决宣告以前还有其他罪没有判决”“情节严重”的认定，第69条数罪并罚的具体规则、第76条考验期满的处理、宣告刑裁量。

## 模型核到的边界

- **第77条第一款（撤销事由）**：缓刑考验期限内犯新罪 ∨ 发现判决宣告以前还有其他罪没有判决 → 应当撤销缓刑的事由成立。
- **第77条第二款（撤销事由）**：（违反缓刑监督管理规定 ∨ 违反禁止令） ∧ 情节严重 → 应当撤销缓刑的事由成立。
- **第77条撤销后处理档次**：事由成立且因新罪或漏罪撤销 → 依照第69条决定执行的刑罚；事由成立且非因新罪或漏罪撤销 → 执行原判刑罚；两档互斥。

## 算例与边界

- 第一款：犯新罪或发现漏罪之一成立 → 成立；二者均否定 → 否定；一项未定、另一项否定 → 未定。
- 第二款：（违反监督管理规定或违反禁止令）与情节严重须同时成立；任一要件否定 → 否定。
- 两档互斥：事由成立且是否因新罪或漏罪撤销未定时，两档均为未定。

## 待法学复核的问题

1. **“缓刑考验期限内”**：与第73条考验期限的衔接。
2. **“发现判决宣告以前还有其他罪没有判决”**：认定标准。
3. **“情节严重”**：第二款情节严重标准。
4. **与第69条数罪并罚规则的衔接**：不在本模型。

## 范围与验证

- 模型证明的是第77条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、刑罚裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.ProbationRevocationCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/ProbationRevocationCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
