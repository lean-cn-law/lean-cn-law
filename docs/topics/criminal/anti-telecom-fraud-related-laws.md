# 相关法律的适用：反电信网络诈骗法第49条

[English](../../en/topics/criminal/anti-telecom-fraud-related-laws.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/RelatedLaws.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-related-laws.md)

[《中华人民共和国反电信网络诈骗法》第49条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_4d2f14016988480e979f4cd49251e07a.html)（`cn_08_004`，2022-09-02 通过，2022-12-01 施行）。

## 规则与范围

在《反电信网络诈骗法》适用的前提下，先判断事项是否涉及反诈工作中的有关管理和责任制度，再查本法对此是否没有规定。两项均成立就应启动补充适用。即使还没有选定候选条文，这个要求也已经成立。本法已有规定时，仅排除第四十九条的补充路径。

每次为同一事项和查询日核对一条候选。网络安全法、个人信息保护法、反洗钱法等可分别查询。模型保留法名标识、版别键、条号和外部提供的条文期间，按起日含当日、止日不含当日核对。无止日表示输入记录未列终止日。没有候选、字段缺失、日期无效或期间不成立时，候选核对待定。事项不符或日期在有效期间外则排除该候选。事项、日期匹配后，还须核实相关性。最终结果还要求转致条件成立，任一确定否定均可排除。

事项、缺口、版别真实性、条文存在及效力期间均需外部核实。查询日应处在本法适用范围内。这里不登记其他法律的版本体系，不代替对个案事实、过渡规则及目标法实体条件的判断。

## 算例与边界

- 假设金融机构客户身份核验事项存在本条所说的缺口。未选目标时，转致要求成立，候选结果待核。
- 分别输入[2006 年反洗钱法](https://www.mofcom.gov.cn/zcfb/zgdwjjmywg/art/2006/art_4ab5ff087c1241daad0b4bd8f724e030.html)第16条和[2024 年修订的反洗钱法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_cfcc31edf0a64744bb5d7ff1307c0356.html)第28条作为检索线索，假定相关性已核实。2024 年 12 月 31 日只有前者落在所给期间内，2025 年 1 月 1 日只有后者符合。这组输入不主张两条规范内容相同。
- 改查个人信息处理而沿用原事项的候选记录，事项不匹配。把日期改成 2024 年 2 月 30 日则待核。有独立适用依据的法律仍须另查。

## 如何核验

`lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.RelatedLaws`
