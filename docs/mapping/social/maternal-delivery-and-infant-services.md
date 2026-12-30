## 助产履职与产后母婴保健

[母婴保健法](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml)第21、24条，2017年11月4日第二次修正，[修正决定](https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm)自2017年11月5日起施行。分别查人员履职、向产妇提供的指导、婴儿当期服务和机构分阶段开展的工作。

模块和定理前缀为 `CnLaw.Semantics.Social.MaternalInfantHealth.DeliveryAndInfantServices`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第21条 | 医师或助产人员各按助产分工，遵守规程、提高助产技术和服务质量，并落实预防、减少产伤的措施。 | `delivery_gap_iff`、`delivery_gap_excluded` |
| 第21条 | 分别检验单一身份、职责范围外、遵规情况不明和单独缺少服务质量改进的情形，并锁定法源。 | `separate_professional_roles`、`delivery_source` |
| 第24条第1款 | 逐项核对医疗保健机构向产妇提供的科学育儿、合理营养和母乳喂养指导。 | `guidance_gap_iff`、`guidance_gap_excluded` |
| 第24条第2款 | 分别查该机构对该婴儿当期应做的体格检查和预防接种。未到接种期时接种状态不改变本期判断。 | `infant_gap_iff`、`infant_gap_excluded`、`vaccination_not_due` |
| 第24条第2款 | 逐步开展的服务按本阶段要求核查，分别考察新生儿疾病筛查、婴儿多发病防治、常见病防治及其他适用项目。 | `progress_gap_iff`、`progress_gap_excluded` |
| 第24条 | 产妇指导、婴儿本期服务与机构进度可分别有缺口。核验两款出处。 | `care_and_guidance_diverge`、`infant_and_program_diverge`、`service_sources` |
