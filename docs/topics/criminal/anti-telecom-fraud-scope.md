# 地域与主体适用范围：反电信网络诈骗法第3条

[English](../../en/topics/criminal/anti-telecom-fraud-scope.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/Scope.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-scope.md)

[《中华人民共和国反电信网络诈骗法》第三条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

## 规则与范围

第一款核对两种活动。其一是在境内实施电信网络诈骗，其二是中华人民共和国公民在境外实施电信网络诈骗。第二款核对境外的组织、个人是否针对境内实施电信网络诈骗，或者为他人针对境内实施诈骗提供产品、服务等帮助。

国籍、活动实施地和主体所在地须分别查明。`isPrcCitizen` 是第一款的身份事实，`organizationOrIndividualOutsidePrc` 是第二款的地域事实。两款针对同一事件，任一款成立就存在本条适用路径。两款均排除才排除整条。两款均未确定成立而仍有待核项时，整条待核。

合并查询只回答本条是否提供适用路径。第二款要求依照本法有关规定处理和追究责任。具体处罚、犯罪构成和实际追责情况仍须另行判断。

## 算例与边界

- 一名在境外的中国公民仅为他人针对境内实施诈骗提供帮助。就其本人未实施诈骗这一组事实，第一款排除，第二款成立，整条仍有适用路径。改变该人的中国公民身份，保持其余事实不变，第二款结论相同。
- 第一款已排除，主体在境外且未直接针对境内实施诈骗。帮助事实待核时，整条待核。帮助事实也被否定时，两款均排除。

## 如何核验

`lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.Scope`
