# 追诉期限：刑法第87条的法定最高刑档次映射

[English](../../en/topics/criminal/criminal-limitation-period.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean) · [映射分片](../../mapping/criminal/criminal-limitation-period.md)

《刑法》第87条规定：犯罪经过下列期限不再追诉：（一）法定最高刑为不满五年有期徒刑的，经过五年；（二）法定最高刑为五年以上不满十年有期徒刑的，经过十年；（三）法定最高刑为十年以上有期徒刑的，经过十五年；（四）法定最高刑为无期徒刑、死刑的，经过二十年。如果二十年以后认为必须追诉的，须报请最高人民检察院核准。

## 法源与范围

- [《中华人民共和国刑法》](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html)（2023-12-29 修正，2024-03-01 施行，`cn_08_001`）第八十七条；辅助法源为第四十五条（有期徒刑期限）。
- 与既有总则模块不重复。
- 未纳入：“法定最高刑”的确定、“经过”年数的计算、核准追诉、第88条追诉期限延长与第89条追诉期限起算与中断。

## 模型核到的边界

- **第87条第一至三项（法定最高刑为有期徒刑）**：法定最高刑月数在 6–180 之间：<60 → 5 年；60–119 → 10 年；120–180 → 15 年。
- **第87条第四项（法定最高刑为无期徒刑、死刑）**：追诉期限为 20 年。

## 算例与边界

- 59 个月 → 5 年成立、10 年否定；60 个月 → 10 年成立；119 个月 → 10 年成立；120 个月 → 15 年成立；180 个月 → 15 年成立、10 年否定；5 个月 → 否定（低于第45条六个月下限）。
- 无期徒刑、死刑档：19 年否定、20 年成立、21 年否定。

## 待法学复核的问题

1. **“法定最高刑”**：指法定刑幅度的上限，具体确定方法。
2. **“经过”年数**：与第89条起算与中断的衔接。
3. **“如果二十年以后认为必须追诉的，须报请最高人民检察院核准”**：核准程序（不在本模型）。
4. **第88条不受追诉期限限制的情形**：不在本模型。

## 范围与验证

- 模型证明的是第87条所写条件在给定事实输入下的逻辑后果；要件与事实的认定、追诉裁量由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.GeneralProvisions.LimitationPeriodCrime`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/LimitationPeriodCrime.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
