## 《社区矫正法》第六十条：对社区矫正工作人员及其近亲属的侵害行为

[《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）：社区矫正对象殴打、威胁、侮辱、骚扰、报复社区矫正机构工作人员和其他依法参与社区矫正工作的人员及其近亲属，构成犯罪的，依法追究刑事责任；尚不构成犯罪的，由公安机关依法给予治安管理处罚。

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.StaffRetaliation` · 命名空间 `CnLaw.Semantics.CommunityCorrections.StaffRetaliation`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第60条刑事责任 | 共同前提成立且构成犯罪。 | `art60_criminal_liability_iff`, `art60_criminal_liability_negated_iff`, `art60_criminal_liability_edges` |
| 第60条治安管理处罚 | 共同前提成立且已确定尚不构成犯罪。 | `art60_public_security_penalty_iff`, `art60_public_security_penalty_negated_iff`, `art60_public_security_penalty_edges` |
| 分流互斥 | 同一事件共用犯罪判断，不能同时选中两条路径。 | `art60_paths_exclusive` |
| 追责与处罚的落实 | 按刑事、治安顺序分别核对路径成立且已落实。 | `art60_implementation_iff`, `art60_implementation_negated_iff`, `art60_implementation_edges` |

两条路径只比较同一行为在同一时点的处理。先核实三项事实。行为人须为社区矫正对象，实施了殴打、威胁、侮辱、骚扰或报复中的至少一种行为，受害者为社区矫正机构工作人员、其他依法参与社区矫正工作的人员或上述人员的近亲属。

在这三个前提都成立时，犯罪成立就依法追究刑事责任，明确尚不构成犯罪就由公安机关依法给予治安管理处罚。犯罪认定待核时，两条路径均待核。共同前提中有一项被否定，两条路径均被排除。犯罪状态相反也能单独排除一条路径。

另有两个分量分别核验刑事追责和治安处罚是否已依法落实。各分量要求对应路径适用且实际处理成立。否定结果须与是否适用对照，不能直接推断失职。行为、身份、构成犯罪及实际处理的事实均须另行查明。

**法源引文核验。** 本模块全部引文逐字核对自 `corpus/national/cn_04_072/articles/第060条.md`；全国覆盖登记见 [`data/semantic_coverage/community-corrections-staff-retaliation.json`](../../../data/semantic_coverage/community-corrections-staff-retaliation.json)。
