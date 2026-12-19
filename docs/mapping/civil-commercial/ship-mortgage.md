## 海商法船舶抵押权（第11—20条）

《中华人民共和国海商法》 · cn_03_005 · 2026-05-01 修订施行 · 核对 2026-12-19

模块 CnLaw.Semantics.CivilCommercial.Maritime.ShipMortgage · 命名空间 CnLaw.Semantics.CivilCommercial.Maritime.ShipMortgage

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 11 | 优先受偿权以「债务人不履行到期债务」或「发生当事人约定的实现抵押权情形」为触发（析取 or 主导，任一成立即触发，均未成立保持未定）；仅为权利可主张条件，不证明已受偿。 | `priorityCompensationTrigger_both_negated`, `priorityCompensationTrigger_established_iff`, `priorityCompensationTrigger_first_sufficient`, `priorityCompensationTrigger_undetermined` |
| 12 | 设立主体限于船舶所有人或其授权的人（资格限定 fail-closed），且应当签订书面合同（羁束义务）；两项合取，任一否成立则设立要件不成立。 | `establishmentQualification_established`, `establishmentQualification_identity`, `establishmentQualification_undetermined`, `establishmentRequirements_established_iff`, `establishmentRequirements_fail_closed`, `establishmentRequirements_one_undetermined`, `writtenContractDuty_established`, `writtenContractDuty_identity` |
| 13 | 登记对抗主义：未经登记不得对抗善意第三人，为禁止/对抗规范恒等映射（不用 .not 倒置），仅针对善意第三人、不否定当事人间效力；登记义务与共同办理为羁束义务（合取 fail-closed）；登记项目「主要」为开放列举不臆断穷尽；公众查询为监督性权利不编码义务。 | `jointRegistrationDuty_established_iff`, `jointRegistrationDuty_fail_closed`, `publicInspectionRight_identity`, `registrationDuty_identity`, `unregisteredNoAdversary_identity`, `unregisteredNoAdversary_no_unregistered`, `unregisteredNoAdversary_unregistered_triggers` |
| 14 | 建造中的船舶可以设立抵押权（裁量授权，非义务）；办理登记应当依照规定提交文件（羁束义务）；授权与义务分列。 | `shipbuildingMortgagePermission_identity`, `shipbuildingMortgagePermission_is_permission_not_duty`, `shipbuildingSubmitFilesDuty_identity` |
| 15 | 合同未另有约定时抵押人应当对抵押船舶保险（羁束义务，约定例外取反门控）；未保险时抵押权人有权代保（裁量授权非义务），保险费由抵押人负担（费用归属，术语相对性：投保主体与费用负担主体分列）。 | `mortgageeInsuranceRight_identity`, `mortgageeInsuranceRight_uninsured_triggers`, `mortgagorInsuranceDuty_established_iff`, `mortgagorInsuranceDuty_fail_closed` |
| 16 | 共有船舶设抵押：按份共有须持三分之二以上份额共有人同意、共同共有须全体共有人同意（门槛不同，术语相对性分列），均以共有人未另有约定为前提（约定例外取反门控），门槛未达不静默视为同意；抵押权不因共有权分割而受影响（追及效力恒等）。 | `jointOwnershipConsent_established_iff`, `jointOwnershipConsent_fail_closed`, `mortgageSurvivesPartition_identity`, `shareBySharesConsent_established_iff`, `shareBySharesConsent_fail_closed` |
| 17 | 抵押船舶可以转让（裁量授权，当事人另有约定取反门控）；抵押权不受转让影响（追及效力恒等映射）；授权维度与效力维度分列。 | `mortgageTransferPermission_established_iff`, `mortgageTransferPermission_fail_closed`, `mortgageUnaffectedByTransfer_identity` |
| 18 | 被担保债权转让的，抵押权一并转让（从属性恒等映射）；但书「法律另有规定或当事人另有约定除外」取反门控，存在例外时不静默绝对化。 | `mortgageFollowsClaim_established_iff`, `mortgageFollowsClaim_fail_closed` |
| 19 | 同一船舶两个以上抵押权的三项顺位规则各自建模为「适用前提 ∧ 顺位事实已核定」合取（fail-closed）：（一）均已登记按登记时间先后；（二）已登记先于未登记；（三）均未登记按担保债权比例；不引入有限枚举，避免把多条抵押权状态误设为单一布尔量。 | `registeredBeforeUnregisteredPriority_established_iff`, `registeredBeforeUnregisteredPriority_fail_closed`, `registeredByTimePriority_established_iff`, `registeredByTimePriority_fail_closed`, `unregisteredByClaimRatioPriority_established_iff`, `unregisteredByClaimRatioPriority_fail_closed` |
| 20 | 物上代位：以抵押船舶毁损、灭失或被征收为触发（择一 or 主导），抵押权人可就保险金、赔偿金、补偿金等优先受偿，以代位金已获得为合取必要条件（fail-closed）；「可以优先受偿」为授权许可不编码义务。 | `subrogationPriority_established_iff`, `subrogationPriority_fail_closed`, `subrogationPriority_trigger_or_first` |

所引原文逐字核对仓库固定镜像 CnLawNational.N.CivilCommercial.S005（Part001，条目 i_15—i_30 对应 s_11—s_20，Layer-2 霍菲尔德规范层；施行日 2026-05-01）。官方全文经中国人大网（npc.gov.cn，t20251028_449061.html）与主席令第五十八号（t20251028_449032.html）逐字双向核对一致。海商法 1992-11-07 通过、2025-10-28 第十四届全国人大常委会第十八次会议修订（主席令第五十八号）、2026-05-01 施行，现行 16 章 310 条；第11—20条「船舶抵押权」自制定以来条号延续，本专题采用 2025 修订版条号。三值语义复用 Organization.FactStatus 强克莱尼：negated 主导 and、established 主导 or、not 保持 undetermined；范围外返回未定，不编码为禁止或义务否定。反隐藏冲突：登记对抗效力与抵押权本身效力分列（禁止规范恒等映射不倒置，仅针对善意第三人）；「应当」羁束义务与「可以」裁量授权分列；约定例外取反门控；共有船舶按份三分之二与共同共有全体两种门槛术语相对性分列；债权转让从属性但书取反；三项清偿顺位规则各自合取 fail-closed 不臆断；物上代位择一 or 主导。登记项目「主要」为开放列举不臆断穷尽。主体资格、登记状态、善意第三人、合同约定、共有形态与份额、债权转让、登记时间、顺位事实、毁损灭失事实均由外部核定。法大大睿契 MCP 本轮实测工具未检出（连续不可用），改用官方全文与镜像逐字语料；未使用任何案号识别工具。
