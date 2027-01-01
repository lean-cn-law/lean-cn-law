# 外交代表免纳捐税及其例外：外交特权与豁免条例第16条

[English](../../en/topics/constitutional/diplomatic-privileges-agent-tax-exceptions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-agent-tax-exceptions.md)

《外交特权与豁免条例》第16条规定外交代表免纳捐税，并列明四项除外情形。

## 法源与范围

- 《中华人民共和国外交特权与豁免条例》（cn_02_011，1986-09-05 通过并施行）。
- 与既有 `DiplomaticPrivileges` 模块不重复。
- 未纳入：外交代表身份、各项捐税性质及特定服务范围的具体认定。

## 模型核到的边界

- **免税原则**：外交代表免纳捐税。
- **第(一)项**：商品或服务价格内含捐税。
- **第(二)项**：遗产捐税（亡故时中国境内动产不在此限）。
- **第(三)项**：境内私人收入捐税。
- **第(四)项**：特定服务收费。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“通常计入商品价格或者服务价格内”**：间接税界定。
2. **“其在中国境内的动产不在此限”**：动产范围与继承程序。
3. **“私人收入”**：来源地判断。

## 范围与验证

- 模型证明的是第16条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean --check-downstream`：生成 10 个候选（10 有效、0 无效），拦截 10/10，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
