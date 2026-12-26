## 《海商法》船舶所有权：四项权能、登记对抗、融资租赁与建造中归属

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeShipOwnership`。

第二章第一节「船舶所有权」第七至第十条，4 条，落地 `MaritimeShipOwnership.lean`（34 条定理）。本模块补齐此前 15 个海商法业务模块只引用而未正式建模的覆盖空缺：第八条只被 `MaritimeShipCharter` 在 docstring 中引用，第十三条（抵押权）由 `MaritimeShipSecurity` 承接，第四条（登记取得国籍）已在 `MaritimeBasic`，均不冲突。

### 第七条：四项权能是合取而不是可选清单

`OwnershipPowers` 承载占有、使用、收益、处分四项 Bool 事实，`ownsShip` 取四者合取。`ownership_needs_all_four` 给出充要条件，`all_four_powers_yield_ownership` 给出齐备即成立，`ownership_fails_if_any_power_missing` 把四种缺失情形一次证成：缺任一权能都不是条文意义上的船舶所有权。条文用顿号并列四项、没有「或者」，故不是可择一的权利束，而是四项并列的构成要素。

### 第八条第一款：登记不是生效要件，登记要件的功能是对抗

四种变动（设立、变更、转让、消灭）由 `ownershipChangeRequiresRegistration` 全部登记为须登记，`all_four_ownership_changes_need_registration` 与 `no_ownership_change_is_exempt` 证明无豁免样态。

登记与对抗分离成两个命题：

- `ownershipChangeEffective` 恒为真：未登记的所有权变动在当事人之间仍然有效（`registration_is_not_validity_requirement`、`unregistered_change_still_effective_but_unopposable`）；
- `ownershipMayOpposeGoodFaithThirdParty registered goodFaith := registered || !goodFaith`：未登记且第三人善意时不可对抗（`unregistered_cannot_oppose_good_faith`），已登记可以对抗（`registered_can_oppose_good_faith`），第三人非善意时未登记并不当然不能对抗（`unregistered_may_oppose_bad_faith`）；完整刻画为 `opposable_iff_registered_or_not_good_faith` 与 `opposable_against_good_faith_iff_registered`。

「未经登记，不得对抗善意第三人」是一条蕴含命题；善意第三人的认定（时点、知情范围、举证）不由条文给出，作为外部 Bool 输入。这是登记对抗主义而非登记生效主义的标准读法，条文本身只写了「应当登记」+「不得对抗」，两层结构由本模块显性化。

### 第八条第二款：融资租赁的两项救济是选择关系

- 出租人的所有权适用同一登记对抗规则：`financeLeaseLessorMayOpposeGoodFaithThirdParty` 复用 `ownershipMayOpposeGoodFaithThirdParty`，`finance_lease_lessor_registration_rule` 证明未登记不可对抗善意第三人、已登记可以；
- 承租人支付租金义务：`financeLeaseRentDuty` 恒真（`finance_lease_charterer_must_pay_rent`），不因出租人未登记而消灭；
- 触发条件：`financeLeaseArrearsRemedyTrigger` 取「已经催告 ∧ 合理期限经过 ∧ 仍不支付」的合取，`finance_lease_remedy_trigger_iff` 给出充要条件，`finance_lease_no_remedy_before_conditions` 证明缺任一条件均不触发；
- 两项救济：`FinanceLeaseRemedy` 枚举请求全部租金与解除合同收回船舶，`lessorMayChoose` 对两项返回同一触发条件；`finance_lease_remedies_share_trigger` 证明二者地位对称，`finance_lease_two_remedies_are_electable` 证明触发后两项都可选。法条用「也可以」连接，故是**可择一的选择关系**，不是必须并用的并列关系，也不是有先后顺位的累积救济。

### 第八条第三款：转让的书面形式

`transferWritingRequired written := written` 只以书面与否为判据：`written_transfer_satisfies_form`、`oral_transfer_fails_form`、`transfer_writing_requirement_iff` 证明书面合同满足、口头转让不满足、且形式要件恰为书面。

### 第九条：共有登记与三类主体的查询权

共有人三类主体（法人、非法人组织、自然人）由 `CoOwnerKind` 枚举，`coOwnerKindEligible` 对三类均为真（`all_three_coowner_kinds_eligible`）。共有以人数判定：`isCoOwnedShip ownerCount := 2 ≤ ownerCount`（「两个以上」含本数 2），`coownership_registration_required` 证明共有人数为二以上即须登记，`single_owner_is_not_coowned` 证明单一所有人不触发共有登记。未登记共有同样不得对抗善意第三人（`unregistered_coownership_cannot_oppose_good_faith`）。

查询权主体三类：`OwnershipQuerySubject` 枚举船舶权利人、利害关系人、有关国家机关，`mayQueryOwnershipRegister` 对三类均为真（`all_three_query_subjects_may_query`、`query_right_held_by_all_three_subjects`）。条文本款对三类主体作同一「可以依法查询」处理，**未规定**三类之间的查询范围差异，故本模块按统一有权建模，并把「依法」的具体条件列为外部事实。

### 第十条：建造中船舶所有权归属的条件优先结构

`ConstructionAgreement` 区分有约定（clear）、没有约定（absent）、约定不明确（unclear）；`ConstructionOwner` 区分造船人与其他主体。`constructionShipOwner` 实现条件优先：

```
constructionShipOwner clear agreed   = agreed
constructionShipOwner absent agreed  = .shipbuilder
constructionShipOwner unclear agreed = .shipbuilder
```

`clear_agreement_controls` 证明约定明确时按约定，`absent_or_unclear_goes_to_shipbuilder` 证明两者均归造船人，`construction_owner_cases` 给出三分支展开，`agreement_prevails_only_when_clear` 证明约定的非造船人归属只在明确约定时出现（约定不明等同于没有约定）。

### 发现的解释空白

- 第八条第二款「合理期限」的长度未规定，以 `reasonablePeriodElapsed` 外部事实承载，不预设天数；
- 同款「未经登记」未指明是船舶所有权登记还是融资租赁登记，按与第一款同一的船舶所有权登记处理；
- 第九条第二款「依法查询」的条件、程序与三类主体查询范围是否有差异未规定；
- 第十条未规定建造中船舶所有权协议的形式，也未给「约定不明确」的认定标准；
- 第八条第一款「善意」的认定标准未在条文内规定。

上述均属待补解释空白或外部事实，不当作立法技术瑕疵。

### 核心定理索引

| 专题节 | 定理 |
|---|---|
| 第七条：四项权能是合取而不是可选清单 | `ownership_needs_all_four`、`all_four_powers_yield_ownership`、`ownership_fails_if_any_power_missing` |
| 第八条第一款：登记不是生效要件，登记要件的功能是对抗 | `all_four_ownership_changes_need_registration`、`no_ownership_change_is_exempt`、`registration_is_not_validity_requirement`、`unregistered_change_still_effective_but_unopposable`、`unregistered_cannot_oppose_good_faith`、`registered_can_oppose_good_faith`、`unregistered_may_oppose_bad_faith`、`opposable_iff_registered_or_not_good_faith`、`opposable_against_good_faith_iff_registered` |
| 第八条第二款：融资租赁的两项救济是选择关系 | `finance_lease_lessor_registration_rule`、`finance_lease_charterer_must_pay_rent`、`finance_lease_remedy_trigger_iff`、`finance_lease_no_remedy_before_conditions`、`finance_lease_remedies_share_trigger`、`finance_lease_two_remedies_are_electable` |
| 第八条第三款：转让的书面形式 | `written_transfer_satisfies_form`、`oral_transfer_fails_form`、`transfer_writing_requirement_iff` |
| 第九条：共有登记与三类主体的查询权 | `all_three_coowner_kinds_eligible`、`coownership_registration_required`、`single_owner_is_not_coowned`、`unregistered_coownership_cannot_oppose_good_faith`、`all_three_query_subjects_may_query`、`query_right_held_by_all_three_subjects` |
| 第十条：建造中船舶所有权归属的条件优先结构 | `clear_agreement_controls`、`absent_or_unclear_goes_to_shipbuilder`、`construction_owner_cases`、`agreement_prevails_only_when_clear` |

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeShipOwnership.lean` | `maritime_law` | 2025-10-28 | 第 7、8、9、10 条 | 34 |

本模块以第七条为主法源，第八、九、十条以 `supporting` 登记；`moduleJudgments` 登记 16 项实质判断（`coveredArticleCount`、`coveredArticle`、`ownsShip`、`ownershipChangeRequiresRegistration`、`ownershipMayOpposeGoodFaithThirdParty`、`ownershipChangeEffective`、`financeLeaseArrearsRemedyTrigger`、`lessorMayChoose`、`financeLeaseRentDuty`、`financeLeaseLessorMayOpposeGoodFaithThirdParty`、`transferWritingRequired`、`coOwnerKindEligible`、`isCoOwnedShip`、`coOwnershipRequiresRegistration`、`mayQueryOwnershipRegister`、`constructionShipOwner`），`statuteModel` 的模型值就是该元组，故法源与判断闭合于同一依赖闭包。

### 不建模的部分

登记机关的审查标准与登记程序、查询程序、融资租赁合同的成立与效力（由合同法一般规范调整）、船舶身份判断本身（复用 `MaritimeBasic.Ship`/`isShip`）、期间代数与 SDR 换算（复用 `MaritimeCore`）均不重复建，属外部事实、他法或共享内核。
