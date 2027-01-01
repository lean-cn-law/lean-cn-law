## 《反食品浪费法》第二十四至二十七条、第三十一、三十二条：厨余垃圾减量、营养支持、举报、地方办法与施行（专题批次）

[《中华人民共和国反食品浪费法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_5f92392ecaa14e048bd9a673715c20ca.html)（`cn_04_074`，[主席令第七十八号](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=88907)，2021-04-29 公布并施行）。

模块 `CnLaw.Semantics.Administrative.FoodWaste.FinalProvisions` · 命名空间 `CnLaw.Semantics.FoodWaste.FinalProvisions`

| 条款 | 前提、结论与边界 | 证明 |
| --- | --- | --- |
| 第24条 | 产生厨余垃圾的单位、家庭和个人依法履行源头减量义务。 | `art24_iff`, `art24_negated_iff`, `art24_edges` |
| 第25条 | 核对营养监测、知识普及、科学饮食引导和降低疾病风险的目标。 | `art25_iff`, `art25_negated_iff`, `art25_edges` |
| 第26条第一款 | 县级以上政府采取措施支持防止食品浪费的科研、技术开发等活动。 | `art26_support_iff`, `art26_support_negated_iff`, `art26_support_edges` |
| 第26条第二款 | 属于政府采购有关商品和服务的，应有利于防止食品浪费。另证不在范围时的全部取值。 | `art26_procurement_iff`, `art26_procurement_negated_iff`, `art26_procurement_edges`, `art26_procurement_outside` |
| 第26条第三款 | 国家实行有利于防止食品浪费的税收政策。 | `art26_tax_iff`, `art26_tax_negated_iff`, `art26_tax_edges` |
| 第27条第一句 | 发现浪费事实，拟向有关部门和机关举报，属本条授权范围。 | `art27_report_right_iff`, `art27_report_right_negated_iff`, `art27_report_right_edges` |
| 第27条第二句 | 部门和机关接到举报的，应当及时且依法处理。 | `art27_iff`, `art27_negated_iff`, `art27_edges` |
| 第31条 | 省、自治区、直辖市或者设区的市、自治州根据具体情况和实际需要制定地方具体办法。 | `art31_iff`, `art31_negated_iff`, `art31_edges` |
| 第32条 | 合法日期达到公布日即已施行。非法日期保留待定。 | `art32_iff`, `art32_negated_iff`, `art32_edges` |

本批核对第24至27条和第31、32条。第24条、第26条第二款和第27条第二句分别以产生厨余垃圾、政府采购有关商品和服务、部门或机关接到举报为适用前提。前提否定时，条件式成立只表示未触发义务。前提成立且履行被否定，条件式才被否定。

第26条第二款中，若不清楚是否属于有关政府采购，但已知采购有利于防止浪费，条件式仍成立。若适用范围未明且有利性被否定或待核，结果待定。下表列出全部九种情形。

| 是否属于有关政府采购 | 有利 | 确定不符合要求 | 有利性待核 |
| --- | --- | --- | --- |
| 是 | 成立 | 否定 | 待定 |
| 否 | 成立 | 成立 | 成立 |
| 待核 | 成立 | 待定 | 待定 |

第25条将降低疾病风险理解为营养工作的目标，不要求证明疾病发生率实际下降。第26条第一、三款分别核对支持措施和国家税收政策。第27条把拟向有关部门和机关举报的权利与接报后的处理义务分开。第31条限定在条文列举的地方。该批不认定具体采购性质、履行事实、税收工具或处理时限。

[`data/semantic_coverage/food-waste-final-provisions.json`](../../../data/semantic_coverage/food-waste-final-provisions.json)。
