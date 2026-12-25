## 《消费者权益保护法》第二章消费者的权利（第7至15条）

[《中华人民共和国消费者权益保护法》](https://www.samr.gov.cn/zfjcj/tzgg/art/2023/art_615af9ed6bcd4974bf853dd2e02bc663.html)（2013-10-25 第二次修正，2014-03-15 施行，`cn_03_006`，版次键 `2013-10-25`）第二章「消费者的权利」整章第7至15条（9 条、16 款）：人身财产安全保护、知情与具体信息请求、自主选择、公平交易与拒绝强制交易、依法获赔、依法结社、消费知识权利与自我保护义务、人格尊严与个人信息保护、监督与检举控告批评建议。本专题为该章新增独立深度模型与逐款对照投影，与既有第十六至十九条经营者义务专题分模块、分条号不重叠。

模块 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2` · 命名空间 `CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`。

| 条款 | 前提、结果与边界 | 证明 |
| --- | --- | --- |
| 第七条 | 消费者在购买、使用商品和接受服务时享有人身、财产安全不受损害的权利，并有权要求商品服务符合安全要求。模型分量一计算人身安全与财产安全均未受损状态（强克莱尼合取：任一明确受损即否定，另一项待核不改结论），分量二计算消费场景成立且商品服务符合安全要求的合规状态；区分未受损事实与要求权本身，受损不消灭法定权利。 | `art7_safety_rule_exact`, `art7_safety_intact_iff`, `art7_safety_intact_negated_iff`, `art7_compliant_offering_iff`, `art7_compliant_offering_negated_iff`, `art7_boundary_cases` |
| 第八条 | 知情权分两款核对：真实知情状态要求消费关系成立且告知真实；信息请求范围用成员判定函数判定所求项目是否属于已核定适用集合。明列枚举保留 `ciOtherRelevant` 对应「等有关情况」的开放尾项，不把例示清单当封闭穷尽集合。 | `art8_true_info_rule_exact`, `art8_true_info_iff`, `art8_true_info_negated_iff`, `info_scope_member_true_iff`, `info_scope_member_false_iff`, `info_scope_member_cases`, `art8_truth_boundary_cases` |
| 第九条 | 自主选择的有效条件为自主作出决定、未受经营者强迫且在可供选择的商品或服务范围内三项同时满足（强克莱尼合取：强迫明确成立即否定，即使自主程度待核）。 | `art9_choice_exact`, `art9_choice_established_iff`, `art9_choice_negated_iff`, `art9_choice_undetermined_iff`, `art9_choice_boundary_cases` |
| 第十条 | 明列公平交易条件（质量保障、价格合理、计量正确）合取状态与交易未受强制状态分列；`ftOtherFairCondition` 对应「等公平交易条件」开放尾项。强制交易存在时未受强制分量为否定，是否拒绝交易由消费者决定。 | `art10_fair_trade_exact`, `art10_named_conditions_iff`, `art10_named_conditions_negated_iff`, `art10_unforced_state_iff`, `art10_unforced_state_negated_iff`, `art10_boundary_cases` |
| 第十一条 | 因购买、使用商品或接受服务受到人身或财产损害即触发依法获得赔偿请求要件：人身损害与财产损害按析取处理（任一明确成立即满足损害项，另一项待核不影响），再与消费致害范围合取。只判定请求要件触发，不判定赔偿数额。 | `art11_compensation_exact`, `art11_compensation_established_iff`, `art11_compensation_negated_iff`, `art11_compensation_boundary_cases` |
| 第十二条 | 依法成立社会组织的权利包含法定成立条件与维护消费者自身合法权益宗旨两项条件（强克莱尼合取）；具体登记程序与社会组织法人资格另依行政法规核定。 | `art12_association_exact`, `art12_association_established_iff`, `art12_association_negated_iff`, `art12_association_boundary_cases` |
| 第十三条 | 第1款为消费者获得消费知识的权利，第2款为消费者自我保护义务（义务记录类型为 `duty`），两者分开建模。义务模型将「掌握知识与使用技能」与「正确使用商品并提高自我保护意识」分列两个独立分量，防止漏项或分量复制。 | `art13_duty_exact`, `art13_knowledge_skill_iff`, `art13_knowledge_skill_negated_iff`, `art13_use_awareness_iff`, `art13_use_awareness_negated_iff`, `art13_duty_boundary_cases` |
| 第十四条 | 人格尊严与民族风俗习惯尊重合成为一个分量，消费场景下个人信息依法保护构成另一个独立分量；未列明场景或缺乏保护事实时保持三值逻辑边界。 | `art14_dignity_info_exact`, `art14_dignity_custom_iff`, `art14_dignity_custom_negated_iff`, `art14_info_in_scene_iff`, `art14_info_in_scene_negated_iff`, `art14_boundary_cases` |
| 第十五条 | 监督权与检举控告批评建议分开：第2款允许针对经营者侵害消费者权益行为，也允许针对国家机关及工作人员违法失职行为提出检举控告。任一目标明确存在即触发检举控告（析取），两目标并存为另一分量（合取），两分量在混合输入下严格不同。 | `art15_supervision_exact`, `art15_any_target_established_iff`, `art15_any_target_negated_iff`, `art15_both_targets_established_iff`, `art15_both_targets_negated_iff`, `art15_or_vs_and_boundary_cases` |

## 未纳入范围与适用边界

- 商品或服务安全标准、质量、价格合理性、损害与消费行为因果关系、经营者告知内容真实性、人格侵权与个人信息违法的具体认定，均作为外部事实输入，由证据或审理者核定。
- 第8条第2款「等有关情况」与第10条第2款「等公平交易条件」保留开放尾项，具体未列明事项是否属于同类合理范围不作封闭截断。
- 消费者九项法定权利的存在不以经营者实际履行义务为前提；模型中的否定状态指对应事实/合规分量不满足，不等于该法定权利被剥夺。

## 三值逻辑与核验口径

所有 `FactStatus` 规则采用强克莱尼语义：合取在任一合取项明确为否时即为否定（即使另一项未定），仅当无明确否定且至少一项未定时为待定；析取在任一析取项明确为是时即为成立（即使另一项未定）。每条规则均给出函数等式、成立与否定双充要定理及混合状态边界算例。

## 验证与来源

- 模块构建：`lake build CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`
- 单模块核验：`python scripts/normverify_fast.py --module CnLaw.Semantics.CivilCommercial.ConsumerProtection.ConsumerRightsChapter2`（16 个逐款类型化投影全部通过，第7至15条均为 `complete`，实质字符映射与抽取覆盖一一相等）
- 架构门禁：`python scripts/check_semantics_conformance.py --base origin/main`
- 变异复验：`python scripts/semantic_mutation_check.py --file CnLaw/Semantics/CivilCommercial/ConsumerProtection/ConsumerRightsChapter2.lean --max-mutants-per-module 0 --check-downstream --fail-on-survived`
- 全部 50 条公开定理经 `#print axioms` 核查，仅依赖标准公理 `propext`、`Classical.choice`、`Quot.sound`。
- 法源引文逐字核对自 `corpus/consumer_protection_law.md`；全国覆盖登记见 [`data/semantic_coverage/consumer-rights-chapter2.json`](../../../data/semantic_coverage/consumer-rights-chapter2.json)。
