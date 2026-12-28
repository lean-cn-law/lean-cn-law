# 受益人变更：生效、保险人抗辩与事故后的请求

模块 `CnLaw.Semantics.CivilCommercial.Insurance.BeneficiaryChange`，命名空间 `CnLaw.Semantics.Insurance.BeneficiaryChange`。依据[最高人民法院关于适用《中华人民共和国保险法》若干问题的解释（三）](https://www.court.gov.cn/fabu/xiangqing/282631.html)第十条第一至三款、第十一条（单款）。原解释法释〔2015〕21号，2015年9月21日通过、同年12月1日施行；[法释〔2020〕18号](https://www.court.gov.cn/fabu/xiangqing/282631.html)于2020年12月23日通过，公告落款为2020年12月29日，最高人民法院网页标注发布时间为12月31日，自2021年1月1日起施行，附件为修正后重新公布的全文。模型锚定该修正版本；后续变动、具体案件时际适用须另核。该全文第十条第三款与[2015年公布原文](https://www.court.gov.cn/zixun/xiangqing/16100.html)在“同意”后是否有“的”字上存在差异。模型依2020年附件原文，未据此推断差异成因或法律效果的变化。

`combined` 四个分量依次为：支持自发出时生效的主张、支持保险人不对其发生效力的抗辩、投保人未经同意的变更无效、事故后变更的新受益人请求给付不予支持。成立、否定、待核表达各项特定规则的适用状态，不代表相反实体结论；事实须由外部结合证据确定。第十条第三款不因为已经通知而被治愈；未通知也不自动使行为对所有人无效。事故后请求不支持不等于变更在所有关系中无效。

第一分量把第十条第一款与第三款结合：只要变更人作为投保人的身份成立，即要求同意；该身份待核时，同意不足可能使输出待核。这是显式建模处理，并非对所有其他无效事由的穷尽。主体可以同时具有投保人与被保险人身份；两者同一时同意如何认定须法学复核。第二分量忠实表示未通知且保险人提出特定抗辩的规则，不预判与无效分量并存时的实际诉讼处理。通知、收到书面通知和批注不能互相替代；本模型不建模保险法第四十一条的批注义务，相关既有模型在 `PersonalInsuranceContracts.lean`。事故先后待核时不推定发生在事故后；同时发生、证明责任、其他无效事由和保险金最终归属另行判断。

司法解释身份采用待登记键 `insurance_interpretation_iii` 和准确全名，不以保险法 `cn_03_010` 冒充解释，也不声称全国法条覆盖或 NormVerify 完成。`combined_established`、`combined_negated` 和 `combined_pending` 对所有分量给出全称条件；`coexistence`、`no_consent`、`unknown_consent`、`unknown_time`、`notified_does_not_cure` 和 `post_accident_claim` 固定重要边界。`sources_exact`、`quotations_exact` 和 `combined_sources` 固定法源位置、原文与组合依赖。以上证明是给定模型下的演绎，不代替法律事实认定或专家复核。
