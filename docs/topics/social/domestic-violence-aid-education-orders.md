# 法律援助、加害人教育、保护令条件措施与送达执行（第19、22、27、29、32条）：反家庭暴力法专题批次

[English](../../en/topics/social/domestic-violence-aid-education-orders.md) · [Lean 模型](../../../CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean) · [映射分片](../../mapping/social/domestic-violence-aid-education-orders.md)

《反家庭暴力法》专题批次覆盖法律援助与诉讼费用缓减免、加害人法治教育与心理辅导、人身安全保护令三项条件、四类措施及送达执行分工，共 7 个模型。

## 法源与范围

- 《中华人民共和国反家庭暴力法》（cn_06_023，2015-12-27 通过，2016-03-01 施行）。
- 与既有 `DomesticViolence.*`、`FamilyViolence.*`、`ProtectionOrders.*` 及在途第8–12条 PR 不重复；本批覆盖 5 条、7 个模型。
- 第8至12条和第35至38条分别见 #4581、#5356，均不在本批。

## 模型核到的边界

- **第19条**：法律援助机构为家暴受害人提供法律援助；法院对家暴受害人缓收、减收或者免收诉讼费用。
- **第22条**规定有关组织应当对加害人进行法治教育。辅导另作判断。必要时，这些组织可以对加害人或受害人进行心理辅导。对同一人分别核实两种身份，任一确认即满足对象条件。两种身份均被排除时，不能仅凭本条取得授权。
- **第27条**：明确被申请人、具体请求、遭受家暴或者面临现实危险三项条件。
- **第29条**：保护令作出后四类措施获授权；前三类依法定列举，第四类其他措施须保护申请人人身安全；未作出保护令则措施授权不成立。
- **第32条**：保护令送达申请人、被申请人、公安机关及居委会村委会等，法院执行，公安机关及居委会村委会等协助执行。

## 算例与边界

- 第22条前半段的法治教育义务未触发时，条件式成立不能证明已开展教育。后半段另核心理辅导授权。组织符合条件且辅导确有必要时，加害人或受害人任一身份确认即可。两种身份都排除时，本条授权不成立。一种身份排除、另一种未定时，结果待定。
- 第29条下，未作出保护令时，各项措施的授权均不成立。已作出保护令时，第四类“其他措施”若不保护申请人人身安全，授权不成立。该条件尚未查明时，结果待定。

## 待法学复核的问题

1. **第19条诉讼费用缓减免**：缓收、减收、免收的具体标准与程序。
2. **第22条心理辅导**需要核实组织范围、拟受辅导人的身份、必要性的判断主体和标准。授权成立不意味着必须辅导，授权不成立也不排除另有依据。
3. **第27条第（三）项**：家庭暴力现实危险的认定标准。
4. **第29条第（四）项**：“其他措施”的开放范围。

## 范围与验证

- 模型证明的是第19、22、27、29、32条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.DomesticViolence.AidEducationAndOrders`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 7 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/AidEducationAndOrders.lean --max-mutants-per-module 77 --check-downstream` 检出的 77 个变异均有效，无存活变异。
- 公开定理 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
