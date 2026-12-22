## 债券受托管理人能否代表同一批持有人参加两种程序

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesInvestor.ProtectionRemedies`，命名空间 `CnLaw.Semantics.SecuritiesInvestor.TrusteeMandates`。

《中华人民共和国证券法》（`cn_03_013`，2019-12-28 修订公布，2020-03-01 施行）第92条第3款，见[固定镜像](../../../CnLawNational/N/CivilCommercial/S013/Part002.lean#L52)。沿用[受托管理人的共同条件](securities-investor-remedies.md)，两项结果按民事诉讼、清算程序排列。

| 条款 | 适用条件与结果 | 定理 |
| --- | --- | --- |
| 92(3) | 受托管理人身份成立、发行人未按期兑付本息时，全部或部分持有人均可委托。以自己名义代表所查持有人提起或参加程序，逐项核对已接受的委托是否覆盖该程序。仅授权诉讼且明确排除清算时，诉讼条件成立，清算条件不成立。 | `securities_trustee_by_procedure` |

身份未核实为真时两项均待核。身份成立后，逾期事实或对应授权任一被否定，该项即否。两者均成立才肯定，其余待核。授权范围有争议时留待核实，不推定必须分别出具委托书，也不判断法院受理或对未委托人的效力。
