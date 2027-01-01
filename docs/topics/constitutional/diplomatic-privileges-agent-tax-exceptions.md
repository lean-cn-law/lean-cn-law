# 外交代表免纳捐税及四项例外

[English](../../en/topics/constitutional/diplomatic-privileges-agent-tax-exceptions.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/DiplomaticPrivileges/DiplomaticAgentTaxExceptions.lean) · [映射分片](../../mapping/constitutional/diplomatic-privileges-agent-tax-exceptions.md)

[《中华人民共和国外交特权与豁免条例》第十六条](https://www.mfa.gov.cn/web/lbfw_673061/fgzl_673083/202201/t20220114_10495611.shtml)（`cn_02_011`，1986-09-05 通过并施行）。

## 规则与范围

要核对的是同一笔款项能否直接按第十六条免纳。先确认相关时点的外交代表身份及本条适用范围，查明款项属于捐税，再逐项检查四种例外。四项均被排除才能适用本条免税。查明任一例外即可排除本条免税，其他例外可以并存或待核。若已知事实尚不足以决定结果，则保留待核。

通常计入商品或服务价格的捐税适用第一项。第二项原则上涵盖遗产捐税，但外交代表亡故且财产是其在中国境内的动产时，该项不适用。第三项要求捐税针对私人收入，且收入来源于中国境内。第四项要求为该代表提供特定服务，并就该服务收取费用。

身份、期间、财产归属、收入来源地和收费事实须由外部核实。第二十条等涉及的其他享受主体、第二十一条的限制、条约和其他税收依据另核。排除第十六条免税仍不能单独确定纳税义务和金额。

## 算例与边界

- 其他例外均不成立，相关外交代表亡故。对其在中国境内的动产征收的遗产捐税不落入第二项，本条免税成立。只把动产换为同地不动产，第二项成立，本条免税不成立。
- 已确认境内动产归该代表所有，唯亡故事实待核，第二项和总结果均待核。只把动产属性改为待核也须保留待核。财产已确认为不动产时，亡故事实待核不妨碍第二项成立。
- 第二项已排除，但另有通常计入服务价格的捐税，第一项仍可排除本条免税。特定服务收费已经查实时，第二项待核也不影响第四项的判断。

## 如何核验

`lake build CnLaw.Semantics.Constitutional.DiplomaticPrivileges.DiplomaticAgentTaxExceptions`
