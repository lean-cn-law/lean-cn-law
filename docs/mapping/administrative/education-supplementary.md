---

## 教育法附则的规定权限和施行日

依据[教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202107/t20210730_547843.html)第 84 至 86 条，采用 2021 年 4 月 29 日第三次修正、[4 月 30 日起施行](https://www.moe.gov.cn/jyb_xxgk/moe_1777/moe_1778/202104/t20210430_529302.html)的文本。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Education.SpecialSchoolsAndCommencement`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第84条第1款 | 军事学校教育由中央军事委员会根据本法原则规定。机关正确时仍须核对本法原则。 | `military_test`、`authority_alone_insufficient` |
| 第84条第2款 | 宗教学校教育由国务院另行规定。事项待核时不能仅凭制定机关错误认定不符。 | `religious_test`、`separate_rule_matters` |
| 第85条 | 境外组织或个人在中国境内办学或合作办学，核对本条办法是否由国务院制定。 | `measures_scope`、`measures_mismatch` |
| 第85条 | 境外办学地点或只有一般交流时，排除本条事项。制定机关待核不影响事项本身。 | `activity_and_territory` |
| 第86条 | 有效日期分别与原法和第三次修正决定的施行日比较。早于相应起点即为未到，当日或以后即为已到。 | `valid_date`、`valid_date_before` |
| 第86条 | 缺失或无效日期的两项比较均待核。 | `date_missing_or_invalid` |
| 第86条 | 原法自1995年9月1日起施行。第三次修正决定另自2021年4月30日起施行。分别包含当日。 | `two_starts` |
| 第84、85、86条 | 核对四处法源的版本及条款次序，区分第84条两款。 | `provision_order` |
