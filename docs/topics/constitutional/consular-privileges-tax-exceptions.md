# 领事官员及行政技术人员免纳捐税、例外与服务人员工资：领事特权与豁免条例第17条

[English](../../en/topics/constitutional/consular-privileges-tax-exceptions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean) · [映射分片](../../mapping/constitutional/consular-privileges-tax-exceptions.md)

《领事特权与豁免条例》第17条规定领事官员和领馆行政技术人员免纳捐税并列举五项例外，领馆服务人员在领馆服务所得工资免纳捐税。

## 法源与范围

- 《中华人民共和国领事特权与豁免条例》（cn_02_019，1990-10-30 通过并施行）。
- 与既有 `ConsularPrivileges` 模块不重复。
- 未纳入：人员类别、各项捐税性质、特定服务与工资范围的具体认定。

## 模型核到的边界

- **免税原则**：领事官员和领馆行政技术人员免纳捐税。
- **第(一)至(五)项**：商品服务价格内含捐税；境内私有不动产捐税（馆舍除外）；遗产捐税（领事官员亡故境内动产免纳）；境内私人收入捐税；特定服务收费。
- **第2款**：领馆服务人员在领馆服务所得工资免纳捐税。

## 算例与边界

- 各模型为单一要件：成立 / 否定 / 未定。

## 待法学复核的问题

1. **“在中国境内私有不动产”**：与用作领馆馆舍的界限。
2. **“领事官员亡故，其在中国境内的动产”**：继承与免纳程序。
3. **“工资”**：服务人员工资来源与免税范围。

## 范围与验证

- 模型证明的是第17条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.ConsularPrivileges.TaxExemptionsAndExceptions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/ConsularPrivileges/TaxExemptionsAndExceptions.lean --check-downstream`：生成 4 个候选（4 有效、0 无效），拦截 4/4，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
