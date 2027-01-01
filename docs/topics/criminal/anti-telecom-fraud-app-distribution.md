# 移动互联网应用程序许可备案、封装分发核验与涉诈应用监测：反电信网络诈骗法第23条

[English](../../en/topics/criminal/anti-telecom-fraud-app-distribution.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/AppDistribution.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-app-distribution.md)

《反电信网络诈骗法》第23条规定：设立移动互联网应用程序应当按照国家有关规定向电信主管部门办理许可或者备案手续。为应用程序提供封装、分发服务的，应当登记并核验应用程序开发运营者的真实身份信息，核验应用程序的功能、用途。公安、电信、网信等部门和电信业务经营者、互联网服务提供者应当加强对分发平台以外途径下载传播的涉诈应用程序重点监测、及时处置。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“国家有关规定”“封装、分发服务”“真实身份信息”“应用程序功能、用途”的认定。

## 模型核到的边界

- **第23条第一款**：设立移动应用 ∧ 向电信主管部门办理许可或备案。
- **第23条第二款**：提供封装分发服务 ∧ 登记核验开发运营者身份 ∧ 核验功能用途。
- **第23条第三款**：相关部门/运营者 ∧ 加强对分发平台以外途径涉诈应用监测处置。

## 算例与边界

- 二、三、二要件合取。

## 待法学复核的问题

1. **“封装、分发服务”**：范围。
2. **“应用程序的功能、用途”**：核验标准。
3. **“分发平台以外途径”**：认定。

## 范围与验证

- 模型证明的是第23条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.AppDistribution.lean --check-downstream`：生成 22 个候选（22 有效、0 无效），拦截 22/22，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
