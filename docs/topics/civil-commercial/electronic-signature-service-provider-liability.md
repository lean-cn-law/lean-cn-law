# 电子认证服务提供者违法行为的责令改正、吊销许可、十年禁业与公告通知：电子签名法第31条

[English](../../en/topics/civil-commercial/electronic-signature-service-provider-liability.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-service-provider-liability.md)

《电子签名法》第31条规定三类违法行为的责令改正、吊销许可、十年禁业与公告通知。

## 法源与范围

- 《中华人民共和国电子签名法》（cn_03_019，2004-08-28 通过，2019-04-23 修正）。
- 与既有 `ElectronicSignature` 模块不重复。
- 未纳入：违法行为、责令、吊销、禁业人员及公告通知的具体认定。

## 模型核到的边界

- **三类行为**：不遵守规则、未妥善保存信息、其他违法行为任一成立。
- **责令改正**：国务院信息产业主管部门责令限期改正。
- **吊销**：逾期未改正 → 吊销许可证书。
- **十年禁业**：吊销后直接负责主管人员和其他直接责任人员禁业年数 ≥ 10。
- **公告通知**：吊销后公告并通知工商行政管理部门。

## 算例与边界

- 三类行为任一成立即成立，均否定时否定。
- 禁业边界：第10年成立，第9年否定，第11年成立。

## 待法学复核的问题

1. **“其他违法行为”**：兜底范围。
2. **“直接负责的主管人员和其他直接责任人员”**：人员范围。

## 范围与验证

- 模型证明的是第31条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
