# 电子认证服务提供者的责任与十年禁业期间

[English](../../en/topics/civil-commercial/electronic-signature-service-provider-liability.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/ElectronicSignature/ServiceProviderLiability.lean) · [映射分片](../../mapping/civil-commercial/electronic-signature-service-provider-liability.md)

[《中华人民共和国电子签名法》第三十一条](https://www.miit.gov.cn/jgsj/zfs/fl/art/2022/art_e3f623f70c23497e88a941170093446a.html)（`cn_03_019`，2019-04-23 修正）。

## 规则与范围

先核对不遵守认证业务规则、未妥善保存认证信息、其他违法行为是否有一项成立。其余模型分别核对责令限期改正、逾期未改正后的吊证、本条的禁业期间以及吊证后的公告和通知。各项事实独立输入，一项措施应当采取并不证明已经采取。

对本条所涉逾期未改正并吊销证书的情形，禁业年数只填写第三十一条对直接负责的主管人员和其他直接责任人员规定的期间。十年才相符。九年缩短了期间，十一年超出了本条规定的期间。模型不计算禁业起止日期，不判断这段时间内是否实际从业，也不合并其他独立依据的限制。

年数核验采用条件式。已排除本条吊证事实，或年数恰好为十时，条件式成立。仅在本条吊证事实成立且年数不等于十时，条件式被否定。不能从条件式成立反推已吊证、禁业已生效或当事人实际守法。

## 算例与边界

- 固定本条吊证事实成立，依次填入 9、10、11 年，结果为否定、成立、否定。一般定理覆盖所有自然数年限。
- 本条吊证事实待核时，9 年和 11 年的条件式待核。10 年时年数本身相符，吊证事实仍待核。
- 已知吊证但未同时完成公告和通知，公告通知要求未满足。它与年数核验分别判断。

## 如何核验

`lake build CnLaw.Semantics.CivilCommercial.ElectronicSignature.ServiceProviderLiability`
