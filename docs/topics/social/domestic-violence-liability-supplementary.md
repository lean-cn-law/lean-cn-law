# 未报案处分、国家工作人员责任、参照适用与施行日期（第35–38条）：反家庭暴力法专题批次

[English](../../en/topics/social/domestic-violence-liability-supplementary.md) · [Lean 模型](../../../CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean) · [映射分片](../../mapping/social/domestic-violence-liability-supplementary.md)

《反家庭暴力法》专题批次覆盖第35条未依第14条报案的处分、第36条国家工作人员处分与刑事责任、第37条家庭成员以外共同生活的人之间暴力参照适用、第38条2016-03-01施行日期，完成本法 38/38 条开放 PR 覆盖。

## 法源与范围

- 《中华人民共和国反家庭暴力法》（cn_06_023，2015-12-27 通过，2016-03-01 施行）。
- 与既有 `DomesticViolence.*`、`FamilyViolence.*`、`ProtectionOrders.*` 及在途第8–12条 PR 不重复；本批覆盖 4 条、5 个模型；本批后全法 38/38 条均有开放 PR 覆盖。

## 模型核到的边界

- **第35条**：列举机构及其工作人员未依第14条向公安机关报案且造成严重后果，由上级主管部门或者本单位对直接负责主管人员和其他直接责任人员依法给予处分。
- **第36条**：负有反家暴职责的国家工作人员玩忽职守、滥用职权、徇私舞弊，依法给予处分；构成犯罪依法追究刑事责任。
- **第37条**：家庭成员以外共同生活的人之间实施暴力行为，参照本法规定执行。
- **第38条**：自2016年3月1日起施行；2016-02-29否定，2016-03-01及之后成立，非法日期未决。

## 算例与边界

- 条件模型主体或前提否定时视为未触发（成立），主体和前提成立而后果未履行时否定，事实未定时未定。
- 第38条施行日边界：2016-02-29（平/闰年合法日）否定，2016-03-01成立，2015-12-27公布日否定，2016-02-30非法日期未决。

## 待法学复核的问题

1. **第35条第14条报案义务**：报案义务主体、时限和“严重后果”标准。
2. **第36条犯罪构成**：玩忽职守、滥用职权、徇私舞弊的罪与非罪界限。
3. **第37条“共同生活的人”**：与家庭成员外延的区分及参照范围。
4. **第38条历史过渡**：施行前后行为适用。

## 范围与验证

- 模型证明的是第35–38条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.DomesticViolence.LiabilityAndSupplementary`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 5 个模型均给出 `.established` 与 `.negated` 双充要刻画，日期模型另给出无效日期未决刻画。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/LiabilityAndSupplementary.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
