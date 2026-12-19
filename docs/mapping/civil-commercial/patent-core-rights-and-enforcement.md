## 专利法核心权利、程序与侵权救济（新增九模块）

《中华人民共和国专利法》（2020 年第四次修正，2021 年 6 月 1 日起施行）第 5 至 76、78 至 80 条中的九组专题规则，位于 `CnLaw/Semantics/CivilCommercial/IntellectualProperty/`。法源为[国家知识产权局公布的 2020 年修正文本](https://www.cnipa.gov.cn/art/2020/11/23/art_524_171347.html)，语料 `corpus/patent_law.md` 全文收录 82 条。

**全文收录与实证范围的区分。** 语料全文收录 82 条，不表示全部条文均已形式化登记。本专题的实证覆盖仅为下表九个模块及其条文：第 5、6 至 14、16、19、20、22 至 27、29 至 38、41、43 至 46、49、52 至 64、65 至 76、78 至 80 条；第 1 至 4、15、17、18、21、28、39、40、42、47、48、50、51、77 条不在本专题九模块的核验范围内，其中第 77 条由主线既有模块登记。以下结论仅限于模块列明的规则条件与算术关系，不构成对个案有效性、侵权成立或赔偿数额的裁断。

| 模块 | 覆盖条文 | 核验内容 | 代表定理 |
|---|---|---|---|
| `PatentRights` | 5、11、12、13、19、20、25 | 不授予专利权的情形、实施行为禁止、许可合同与再许可、临时保护使用费、保密审查、诚信原则与滥用禁止、法定排除客体 | `article5_excluded_iff`、`invention_exploitation_prohibited_iff`、`license_contract_required_iff`、`provisional_fee_due_iff`、`article25_excluded_iff` |
| `PatentOwnership` | 6 至 10、14、16 | 职务发明认定与归属、压制禁止、合作委托归属、重复授权与先申请、转让登记、共有行使、署名与标识 | `service_invention_iff`、`default_vesting_iff`、`duplicate_patent_barred_iff`、`transfer_effective_iff`、`default_coowner_exploitation_iff` |
| `PatentEligibility` | 22、23、24 | 新颖性/创造性/实用性、外观设计授权条件、六个月宽限期 | `patentable_iff`、`design_grantable_iff`、`grace_iff` |
| `PatentApplication` | 26、29、30、31、33 | 申请文件与遗传资源来源、优先权期间、优先权副本期限、单一性、修改界限 | `filing_documents_iff`、`priority_claim_iff`、`invention_copy_is_sixteen_months`、`application_unity_iff` |
| `PatentExamination` | 34、35、37、38、41 | 公布期限、实质审查请求、审查意见答复、驳回、复审三个月期限 | `publication_due_iff`、`request_in_time_iff`、`rejection_required_iff`、`reexamination_timely_iff` |
| `PatentProcedures` | 27、32、36、43 至 46 | 外观设计文件、撤回、参考资料、年费与终止、无效宣告请求与审查、三个月起诉期限、法院通知义务与履行 | `design_filing_documents_iff`、`withdrawal_permitted_iff`、`annual_fee_due_iff`、`invalidation_request_permitted_iff`、`third_party_notice_duty_iff`、`third_party_notice_performed_iff` |
| `PatentPublicMeasures` | 49、52、60、62、78 至 80 | 发明专利推广应用、开放许可纠纷、强制许可的通知登记公告与终止、使用费、泄密及公职人员责任 | `state_promotion_permitted_iff`、`compulsory_decision_notification_complete_iff`、`compulsory_fee_obligation_satisfied_iff`、`prohibited_department_promotion_iff` |
| `PatentCompulsoryLicense` | 53、54、57 至 59、61、63 | 强制许可事由、半导体与公共健康限制、国内供应要求、曾请求许可的证明、非独占性、三个月起诉期限 | `non_implementation_ground_iff`、`compulsory_ground_iff`、`semiconductor_allowed_iff`、`domestic_supply_required_iff`、`evidence_required_iff`、`judicial_review_timely_iff` |
| `PatentEnforcement` | 64 至 76 | 保护范围、纠纷处理途径、举证责任、现有技术抗辩、假冒专利处罚、处理措施、管辖、赔偿、诉前保全、诉讼时效、不视为侵权情形、药品专利链接 | `judicial_or_administrative_remedy_available_iff`、`infringement_limitation_timely_iff`、`method_burden_on_manufacturer_iff`、`statutory_damages_permitted_iff`、`enumerated_non_infringement_iff` |

**第 65 条的两种前提。** 第 65 条规定，不愿协商或者协商不成的，专利权人或者利害关系人可以向人民法院起诉，也可以请求管理专利工作的部门处理。`judicialOrAdministrativeRemedyAvailable` 只判断途径是否开放，以 `unwillingToConsult` 与 `consultationFailed` 的三值析取为条件；是否已经选择起诉或者请求行政处理，由 `lawsuitChosen`、`departmentHandlingRequested` 另行记录，`remedyPathTaken` 给出两条途径已选其一或同时有记录的判断。协商已经失败但尚未选择任何途径时，途径本身仍属开放；不能再把“已选择途径”当作途径开放的必要条件。

**第 74 条的时间粒度。** 第 74 条第 1 款的三年时效以外部核定的最终期限与主张日比较，最终期限为已扣除中止、中断与顺延后的公历序数日（`finalDeadline`），不再以“经过的整年数”判定。`infringement_limitation_on_deadline` 与 `infringement_limitation_day_after_deadline` 分别证明主张日恰在届满日与届满次日的结果，`infringement_limitation_after_deadline` 覆盖一切超期情形。第 2 款临时保护使用费保留起算点选择：授权前已知悉的从授权之日起算，否则从知道或者应当知道他人使用之日起算；两种起算分别使用各自核定的最终期限（`deadlineFromGrant`、`deadlineFromKnowledge`），并各在届满日当天与次日给出证明（`provisional_fee_limitation_on_deadline_from_grant`、`provisional_fee_limitation_day_after_deadline_from_grant`、`provisional_fee_limitation_on_deadline_from_knowledge`、`provisional_fee_limitation_day_after_deadline_from_knowledge`）。

**第 46 条第 2 款的通知义务与履行。** 已就无效或者维持专利权的决定起诉并进入诉讼、且无效宣告请求程序的对方当事人存在时，法院负有通知该对方当事人作为第三人参加诉讼的义务（`thirdPartyNoticeDuty`，以 `inLawsuit` 与 `counterpartyExists` 的合取判断）；该义务是否存在不取决于法院是否已经通知。`thirdPartyNoticePerformed` 只在义务确证时评价法院是否已经履行通知，未通知只否定履行，不否定义务；已经通知也不表示对方当事人已实际参加诉讼。`third_party_notice_three_states_complete` 固定诉讼已提起、对方当事人存在，对法院通知的肯定、否定、未定三态给出完整输出：义务均为成立，履行分别为成立、否定、未定。行政阶段（第 46 条第 1 款）的通知是另一独立事实，不能代替第 2 款的法院通知；`invalidation_examination_notice_undetermined` 证明行政阶段通知未定时，审查完成仍为未定，不转为否定。

**边界。** 是否落入保护范围、是否属于现有技术或现有设计、是否构成假冒专利、损失、利益与许可使用费的核定、是否采取保全措施以及药品专利链接的实体判断，均由外部事实给定或由其他程序解决；三值逻辑下“未定”不等于“否定”。
