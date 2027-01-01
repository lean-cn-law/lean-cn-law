# 对法院裁定的复议申请：企业破产法第66条

[English](../../en/topics/civil-commercial/bankruptcy-ruling-reconsideration.md) · [Lean 模型](../../../CnLaw/Semantics/CivilCommercial/Bankruptcy/RulingReconsideration.lean) · [映射分片](../../mapping/civil-commercial/bankruptcy-ruling-reconsideration.md)

[《中华人民共和国企业破产法》第六十六条](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_d60b9e67b65240e4a739143cca5b57a6.html)（`cn_03_020`，2007-06-01 施行）。

## 规则与范围

先辨明裁定依据。对第六十五条第一款裁定，债权额不影响本条申请权。对第二款裁定，申请人债权额须占无财产担保债权总额的二分之一以上。将两个金额统一按分计，比较债权额的两倍和总额，无需舍入。金额待核或总额为零时，第二款比例待核。多人能否合计及债权额如何认定留待另查。

两类裁定都要求申请人是债权人、对该裁定不服，且在裁定宣布之日或收到通知之日起十五日内向作出裁定的人民法院申请。输入依法折算的天数。起算事件、顺延及实际是否申请另查。

本条复议期间已经开始、尚未结束时，裁定的执行不因复议停止。此项单独判断，不据此推断实际执行情况或其他停止执行事由。

## 算例与边界

- 债权人不服裁定，债权额 100 分、总额 1,000 分，第 10 天申请。第一款裁定通过，第二款裁定未达比例。
- 对第二款裁定，500/1,000 在第 15 天可以申请，到第 16 天超期。499/1,000 不足半数。总额 1,001 分时至少需要 501 分。
- 第一款裁定即使金额未知也不受影响。裁定种类未知、其他条件齐备时，申请权待核。
- 复议已经结束，本项期间效果不再适用，申请权的判断不变。

## 如何核验

`lake build CnLaw.Semantics.CivilCommercial.Bankruptcy.RulingReconsideration`
