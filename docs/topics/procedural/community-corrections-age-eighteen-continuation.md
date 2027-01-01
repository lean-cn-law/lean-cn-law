# 在矫正期间年满十八周岁继续按未成年人规定执行：社区矫正法第58条

[English](../../en/topics/procedural/community-corrections-age-eighteen-continuation.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/CommunityCorrections/AgeEighteenContinuation.lean) · [映射分片](../../mapping/procedural/community-corrections-age-eighteen-continuation.md)

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：未成年社区矫正对象在社区矫正期间年满十八周岁的，继续按照未成年人社区矫正有关规定执行。

## 规则与范围

判断第五十八条是否适用，要同时确认当事人是未成年社区矫正对象，并且在本次矫正期间满十八周岁。两项均成立就应继续适用未成年人社区矫正有关规定。任一项被否定，本条不触发这项义务。其余情况待核。出生日期、期间起止及具体执行情况由外部核实。

履行和违反分开判断。义务已发生且实际继续适用，才能确认履行。义务已发生且确认没有继续适用，才能确认违反。义务被排除时，两项均不成立。只知道当前年龄不足以还原满十八周岁的时间。

## 算例与边界

- 甲十七岁接受社区矫正，在矫正期间满十八周岁。乙满十八周岁后才开始矫正。即使两人现在都是十八岁，也只有甲触发本条。
- 如果机构确认没有继续为甲适用相关规定，义务仍成立，履行被否定，违反成立。如果执行记录不明，义务同样成立，履行和违反都待核。
- 当前年龄十七岁未过算术阈值，十八岁和二十五岁都已达到。这个比较本身不证明矫正期间的事件。

## 如何核验

`lake build CnLaw.Semantics.Procedural.CommunityCorrections.AgeEighteenContinuation`
