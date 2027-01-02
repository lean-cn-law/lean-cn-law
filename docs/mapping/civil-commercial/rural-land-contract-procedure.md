## 土地承包的程序、期限、合同与登记

模块 `CnLaw.Semantics.CivilCommercial.RuralLand.RuralLandContractProcedure` · 命名空间 `CnLaw.Semantics.RuralLand.ContractProcedure`。

《中华人民共和国农村土地承包法》（2018 年 12 月 29 日第二次修正，2019 年 1 月 1 日起施行）第二章第二节、第三节第 19 至 26 条。原文取自仓库语料 `corpus/rural_land_contract_law.md`。模型位于 [`RuralLandContractProcedure.lean`](../../../CnLaw/Semantics/CivilCommercial/RuralLand/RuralLandContractProcedure.lean)。

| 条文 | 核验要点 | 代表定理 |
|---|---|---|
| 第 19 条 | 承包方案经村民会议三分之二以上成员或者三分之二以上村民代表同意，二者任一通过；先校验总数非正与同意人数不超过应到人数，再用整数交叉比较给出边界；同意数超过总数属不自洽输入，不通过。 | `twoThirds_iff`、`twoThirds_exact_three`、`twoThirds_three_one`、`twoThirds_hundred_boundary`、`twoThirds_rejects_votes_exceeding_total`、`proposalApproved_iff` |
| 第 20 条 | 五步完成状态采用强 Kleene 三值合取：任一步被否定则程序不成立，无否定而有待核则待定；五步均成立时，再核对按时间先后记录的实际办理顺序。只有实际记录与法定顺序（选举工作小组、拟订公布方案、村民会议讨论通过、公开组织实施、签订合同）一致才成立；先实施后开会通过等倒置、遗漏或重复均不成立。 | `procedureComplete_eq_established_iff`、`procedureComplete_negated_of_step_negated`、`procedureComplete_undetermined_of_pending`、`procedure_statutory_order_complete`、`procedure_reversed_order_rejected`、`procedure_pending_step`、`procedure_pending_first_step`、`procedure_incomplete_without_contract`、`procedure_incomplete_without_approval` |
| 第 21 条 | 耕地 30 年，草地 30 至 50 年，林地 30 至 70 年；届满后耕地再延长 30 年，草地、林地按同一区间相应延长；三类上限严格递增。 | `termInRange_iff`、`farmland_term_iff`、`grassland_bounds`、`forestland_bounds`、`termMax_ladder`、`extension_clauses` |
| 第 22 条 | 应当签订书面承包合同；一般条款六项逐项核对，缺项不满足条款齐备；"一般包括"缺项的效力后果不在本模块判断。 | `clauses_length`、`clausesSatisfied_iff`、`clausesSatisfied_missing`、`written_required` |
| 第 23 条 | 合同自成立之日起生效，承包方自生效时取得土地承包经营权；登记不进入取得要件。 | `managementRightAcquired_iff`、`acquisition_equals_effectiveness`、`registration_does_not_alter_acquisition` |
| 第 24 条 | 颁证与登记造册同时成立为登记完成；证书列入具有承包经营权的全部家庭成员，遗漏任一成员不满足；收取工本费以外的其他费用即违法。 | `certListsMembers_iff`、`certListsMembers_missing`、`registrationComplete_iff`、`feeLawful_iff`、`other_fee_unlawful` |
| 第 25 条 | 合同生效后，因承办人、负责人变动或者集体经济组织分立、合并而变更或解除的，落入禁止；仅有变动事由而无行为不构成。 | `changeGround_iff`、`variationProhibited_iff`、`personnel_change_prohibited`、`division_prohibited`、`ground_alone_not_variation` |
| 第 26 条 | 主体范围为国家机关或者其工作人员，任一类身份成立即可，两类身份不要求同时具备；在主体合格的前提下，分别判断“利用职权”与“干涉承包或者变更、解除合同”，二者均成立才落入禁止。仅国家机关实施、仅国家机关工作人员实施、两类身份均被否定、主体身份待核及职权利用待定分别有定理刻画。 | `officialInterference_iff`、`state_organ_alone_prohibited`、`staff_alone_prohibited`、`no_qualified_subject_no_prohibition`、`pending_subject_prohibition_pending`、`pending_one_subject_prohibition_pending`、`no_act_no_prohibition`、`pending_authority_abuse` |

**实施口径与解释空白。** 第 20 条不以五步状态齐备替代实际履行顺序：`procedureComplete` 另取按时间先后列出的实际办理记录，评审反例（选举、拟订公布、公开实施、讨论通过、签订合同）即使五步状态均成立也被 `procedure_reversed_order_rejected` 否定。各步骤的实体合法性及实际时间先后由外部证据核定后作为输入；遗漏或重复办理记录的效力不在本模型内，本判断亦不认定承包合同效力。第 21 条的期限阶梯（30、30 至 50、30 至 70）与届满延长属政策性预留（立法有意留白），不作立法缺陷登记。第 22 条"一般包括"六项条款的表述不当作效力性强制规定，缺项后的补充与效力后果留待其他规范填补（待补解释空白）。第 24 条"按规定"收取证书工本费的具体标准由其他规定确定（待补解释空白）；本模块仅判是否存在工本费以外的收费。第 25 条禁止变动的民事效力与损害赔偿不在此判断。全模块未登记立法技术瑕疵。

**核验底稿。** 零 `sorry`、`admit`、`native_decide`、自定义 `axiom`；公理仅 `{propext, Classical.choice, Quot.sound}`。结论以 `CnLaw.Semantics.RuralLand.ContractProcedure` 命名空间下的定理为准。
