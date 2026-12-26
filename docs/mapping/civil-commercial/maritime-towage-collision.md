## 《海商法》第七章海上拖航合同与第八章船舶碰撞：例外免责、碰撞责任四分与对第三人二分

模块 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision`，命名空间 `CnLaw.Semantics.CivilCommercial.Maritime.MaritimeTowageAndCollision`。

第七章（第一百六十四至一百七十三条，10 条）与第八章（第一百七十四至一百七十九条，6 条）共 16 条。本批落地 `MaritimeTowageAndCollision.lean`（117 条定理），覆盖两章全部 16 条。

### 拖航合同的成立、义务与终止

第一百六十四条把海上拖航合同拆成四个要件：承拖方用拖轮、经海路、从一地拖至另一地、被拖方支付拖航费。`towageContractOk` 对四个布尔项取合取，`towage_contract_all_elements` 给出正确组合，四个反例定理证明缺任何一项都不成立；第二款的港区内拖轮服务由 `harborTugCovered` 排除（`harbour_tug_service_excluded`）。第一百六十五条的书面形式由 `towageWrittenOk` 检验（`oral_towage_fails`、`written_towage_ok`），七项约定事项由 `towageTerms` 枚举，长度恰为 7（`towage_terms_count`）。

第一百六十六条是**双向**的适拖义务：承拖方七项（谨慎处理、适航、适拖、配员、索具、供应品、其他装置设备）与被拖方五项（准备、谨慎处理、适拖、如实说明、提供适拖证书及有关文件）各自都是合取。`tug_duties_all_required` 与 `towed_duties_all_required` 把「列举事项」还原为「全要件」，`tug_missing_care_fails`、`towed_missing_certificates_fails` 等给出单点缺失的反例。`towageDutiesBothOk` 证明两方义务并立。

第一百六十七、一百六十八条按起拖前 / 起拖后分段：不可抗力或者其他不能归责于双方的原因致不能履行 / 不能继续履行的，双方均可解除、互不赔偿（`terminationAllowed`、`terminationMutualExemption`）；起拖前已付拖航费全额退还（`prestart_refund_full`），起拖后按实际完成部分确定（`earnedFee`：`earned_fee_zero_completed`、`earned_fee_full_completed`）。`termination_fee_differs_by_phase` 证明同一组数字在两个阶段给出不同数额。第一百六十九条的拟制履行以「不能拖至目的地」与「在目的地的邻近地点或者拖轮船长选定的安全港口、锚泊地交付并移交被拖方或者其代理人」为条件（`alternativeDelivery`）。第一百七十条的留置权由 `towageLienExists` 刻画，`towageLienObjectIsTowed` 把标的锁定为被拖物。

### 第一百七十一条：拖航内部过错责任、两项免责与任意性

- **过错比例**：`proportionalShare loss own other = loss * own / (own + other)`。单方过错由过错方全赔（`single_fault_bears_full_loss`）；双方过错按过错程度比例，份额合计守恒于损失以可整除为条件（`both_fault_shares_conserved`、`both_fault_pair_conserves`）。过错份额以具体数字落地（`share_30_of_100`、`share_70_of_100`）。份额永不超过损失（`share_capped_by_loss`）。
- **两项免责**：`TugExemptGround`（航海过错、救助过错）经承拖方证明才成立（`tug_exemption_requires_proof`、`nautical_fault_exempts_tug_when_proved`、`salvage_fault_exempts_tug_when_proved`）。免责只及于「被拖方的损失」，承拖方自己的损失不得援用（`exemption_only_against_towed_party_claim`）。
- **任意性**：第三款「仅在合同没有约定或者没有不同约定时适用」由 `towageRuleEffective` 拆成「法定结论」与「另有不同约定」两个变量（`towage_rules_default_only`、`towage_rules_apply_without_agreement`）。

### 第一百七十二条：拖航对第三人的连带责任

与第八章的碰撞规则不同，拖航对第三人**不分财产与人身**，一律连带：`towageThirdPartyLiability` 对两种损害类型都返回全额（`towage_joint_liability_property`、`towage_joint_liability_injury`）。内部追偿由 `towageContributionRight` 表示；`towage_contribution_conservation` 证明全额赔付后追偿额等于对方份额，`towage_contribution_30_70` 给出 30 比 70 时追偿 70 的算例。追偿权的法定性只在合同另有约定时让位（`towageContributionDefault`）。本模块把第一句的对外连带读作不因合同而变（`towageExternalJointAlways`、`towage_external_joint_not_derogable_by_contract`），把「除合同另有约定外」限定在第二句追偿权上。

### 第一百七十三条：定性转换（`requalifyAsCarriage`）

第一百七十三条不是对拖航合同的补充，而是**制度转换**：三个要件齐备时，整个拖带视为海上货物运输。`requalifyAsCarriage ownerTowsOwnOrOperatedBarge carriesCargo seaFromPortToPort` 取三者合取：

1. 拖轮所有人拖带其所有的或者经营的驳船（不是他人的驳船）；
2. 驳船载运货物；
3. 经海路由一港运至另一港。

`all_three_conditions_requalify` 证明要件齐备时转换成立，`no_cargo_stays_towage`、`unrelated_barge_stays_towage`、`same_port_not_requalified` 分别给出三项反例；`regimeOfTowage` 把结果落在「海上拖航合同（第七章）」与「海上货物运输（第四章）」二值上（`requalified_is_carriage`、`nonrequalified_is_towage`）。

### 第八章：船舶碰撞责任的四分法

`collisionOwnShare` 把第一百七十六、一百七十七、一百七十八条第一款压进一个六分支函数：

| 情形 | 条文 | 后果 | 定理 |
|---|---|---|---|
| 不可抗力或者其他不能归责于任何一方的原因 | 176 | 互不赔偿（0） | `no_fault_no_liability` |
| 无法查明的原因 | 176 | 互不赔偿（0） | `unknown_cause_no_liability` |
| 一船的过错 | 177 | 过失方全赔 | `one_ship_fault_fully_liable` |
| 互有过错 | 178(1) 前段 | 按过错程度比例 | `both_faults_proportional_30_70`、`both_faults_proportional_70_30` |
| 过错程度相当 | 178(1) 后段 | 平均（loss/2） | `equal_faults_average` |
| 互有过错但比例无法判定 | 178(1) 后段 | 平均（loss/2） | `ratio_unknown_average` |

**关键区分**：「无法查明的原因」（176）与「互有过错但比例无法判定」（178）不是同一件事。前者连是否存在过错都无法确定，结果为 0；后者已经查明双方均有过错，只是比例不明，结果为平均。`unknown_cause_vs_ratio_unknown` 证明两者数额不同（100 的损失下 0 与 50）；`unknown_cause_equals_no_fault_outcome` 证明「原因不明」与「双方无过失」在数额上相同而事实前提不同；`equal_fault_and_unknown_ratio_same_outcome` 证明「过错程度相当」与「比例无法判定」数额相同。比例之和的规范化由构造保证（分母为 `own + other`），只有可整除时份额之和才恰等于损失；反转的整除前提由 `both_fault_pair_conserves` 显式给出。

第一百七十四条的四要件（接触、损害、海上或者与海相通的可航水域、船舶）由 `collisionOccurrenceOk` 刻画，缺一即有反例（`contact_required_for_collision` 等）；第二款把非军事、非政府公务船艇纳入（`nonMilitaryCraftCovered`）。第一百七十五条的施救义务以「不严重危及本船和船上人员安全」为条件（`collisionRescueDuty`），通知义务列船名、船籍港、出发港、目的港四项（`collisionNoticeItems` 长度 4），并限于「尽可能」（`collisionNoticeDuty`）。第一百七十九条把「操纵不当或者不遵守航行规章、虽无接触但造成损失」扩展适用本章（`noContactExtension`，三个定理给出成立与两项反例）。

### 第一百七十八条：对第三人财产（按份）与人身（连带）的二分

`HarmKind`（财产损失、人身伤亡）是两种损害类型。第一百七十八条第二款第一句先处理「碰撞造成的船舶以及船上货物和其他财产的损失」，按第一款比例分担（`bothShipsPropertyLiability`、`ship_and_cargo_loss_follows_fault_ratio`）。对第三人则分岔：

- **第三人财产**：`collisionThirdPartyLiability .propertyLoss loss ownShare = ownShare`，各船只赔自己的比例；`property_liability_capped` 表明任何不超过自己份额的支付都在责任上限内；`collisionContribution .propertyLoss = 0`，按份责任没有内部追偿（`property_no_contribution`）。
- **第三人人身伤亡**：`collisionThirdPartyLiability .personalInjury loss ownShare = loss`，每一方对外负担全额（连带）；全额赔付后扣自己份额，剩余即追偿额（`collisionContribution .personalInjury`、`injury_contribution_after_full_payment`）；`full_payer_net_burden_is_own_share` 证成追偿守恒：全额付款方追回对方份额后净负担恰好是自己的份额。
- **二分的核心定理**：`liability_dichotomy` 在 `ownShare < loss` 时证明 `财产责任 = ownShare < loss = 人身责任`，即同一碰撞、同一比例下对外责任严格不同。

跨章比较：`thirdPartyPropertyLiability` 把第七章拖航的「连带（全额）」与第八章碰撞的「按份（自己份额）」并排，`chapter_seven_and_chapter_eight_property_differ` 证明两者在同一份额小于全额时不同。

### 与船舶担保物权的交叉

碰撞损害赔偿请求进入船舶优先权。`collisionSecurityOrder` 直接复用 `MaritimeShipSecurity.securityPrecedes`，`collision_does_not_change_security_order` 证明碰撞中的比例责任不改变四类担保物权的受偿序，`collision_maritime_lien_precedes_ship_lien` 给出优先权先于船舶留置权的具体位次。

### 发现的待补解释空白（均不作立法技术瑕疵）

1. **平均责任的取整（第一百七十八条第一款末句）**：损失为奇数时，floor 与 ceiling 两种读法金额不同（`average_rounding_readings_diverge`），且 floor 读法两份份额之和不能守恒（`average_floor_does_not_conserve`）。条文未定取整口径。
2. **「无法查明的原因」与「比例无法判定」的交界**：查明一船有过错、但无法查明另一船是否也有过错时，按 176 的零责任读法与按 178 的平均读法后果相反（`unclear_mutual_fault_classification_changes_outcome`）。
3. **第一百七十三条重新定性的合同范围**：视为海上货物运输是整个合同转为货物运输，还是只把驳船载货段转性，条文未定；`requalificationScope` 的两种读法数值不同（`requalification_scope_readings_differ`）。
4. **第一百七十二条「除合同另有约定外」的射程**：该句紧接第二句追偿权；能否以合同削弱第一句对第三人的连带责任，涉及合同相对性，条文未明。本模块采用外部连带不变、内部追偿可另约的读法，并另以定理留出另一读法的空间。

### 法源与模型登记

| 模块 | 法源编号 | 版本 | 登记条文 | 定理数 |
|---|---|---|---|---|
| `MaritimeTowageAndCollision.lean` | `maritime_law` | 2025-10-28 | 第 164 至 179 条 | 117 |

主法源取第一百七十八条（碰撞比例责任与对第三人二分），其余十五条以 `supporting` 登记；`moduleJudgments` 登记 46 项实质判断，`statuteModel` 的模型值即该元组，故法源与判断闭合于同一依赖闭包。

### 不建模的部分

港区内对船舶的拖轮服务由第一百六十四条第二款排除，不在本章；第一百七十三条定性转换为海上货物运输后的承运人具体权利义务由 `MaritimeCargoCarriage` 与 `MaritimeCargoDocuments` 承担；船舶优先权内部各类请求的位次由第二十二条、第二十三条与 `MaritimeShipSecurity` 处理；「谨慎处理」「适拖状态」「安全港口」「过错程度」「能否证明」等行为标准与事实认定属外部事实。
