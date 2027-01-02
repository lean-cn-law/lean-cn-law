# 婚前医学检查证明、实施办法与收费减免、医学指导（第12、13、15条）：母婴保健法专题批次

[English](../../en/topics/social/maternal-health-premarital-guidance.md) · [Lean 模型](../../../CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean) · [映射分片](../../mapping/social/maternal-health-premarital-guidance.md)

《母婴保健法》专题批次覆盖第12条结婚登记证明、第13条省级政府实施办法和收费减免、第15条医疗保健机构医学指导，共4个模型。

## 法源与范围

- 《中华人民共和国母婴保健法》（cn_06_011，2017-11-04 第二次修正，2017-11-05 施行）。
- 与既有 `MaternalInfantHealth.*` 模块、在途第21/24条 PR 及第1–6条 PR 不重复；本批覆盖 3 条、4 个模型。
- 未纳入：第34–36、38、39条留待后续批次。

## 模型核到的边界

- **第12条**：男女双方在结婚登记时应持有婚前医学检查证明或者医学鉴定证明；两种证明任一成立即可。
- **第13条第1款**：省、自治区、直辖市人民政府根据本地区实际情况制定婚前医学检查制度实施办法。
- **第13条第2款**：省级政府规定合理收费标准，对边远贫困地区或交费确有困难人员给予减免。
- **第15条**：医疗保健机构对患严重疾病或接触致畸物质、妊娠可能危及孕妇生命安全或严重影响孕妇健康/胎儿正常发育的，予以医学指导。

## 算例与边界

- 条件模型在主体或触发事实否定时视为未触发（成立），主体和前提成立而义务未履行时否定，事实未定时未定。
- 第12条两种证明任一成立即成立；两种证明均否定时否定；一项未定且另一项否定时未定。

## 待法学复核的问题

1. **第12条证明类型**：婚前医学检查证明与医学鉴定证明的适用范围及有效期。
2. **第13条第2款“合理收费标准”**：判断标准与收费项目。
3. **边远贫困地区与“交费确有困难”**：认定与减免幅度。
4. **第15条“严重疾病”“致畸物质”**：具体范围及医学指导内容。

## 范围与验证

- 模型证明的是第12、13、15条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.MaternalInfantHealth.PremaritalAndMedicalGuidance`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 4 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/MaternalInfantHealth/PremaritalAndMedicalGuidance.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
