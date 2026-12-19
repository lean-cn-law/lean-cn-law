## 生态环境法典生态环境损害赔偿与公益诉讼

[《中华人民共和国生态环境法典》](https://github.com/lexifina/china-law)（`cn_07_001`，2026-08-15 施行）第1070、1073–1075条，并以第147条第2–4款界定“符合本法规定的社会组织”、法院受理义务及诉讼牟利禁止。所引原文逐字取自仓库固定镜像锚点 `lexifina/china-law@8cfb75cfc5`，条文结构与现行骨架 `CnLawNational/S/Ecology/S001` 核对。

模块 `CnLaw.Semantics.Ecology.EcologicalCode.EcoDamageLiability`，命名空间 `CnLaw.Semantics.Ecology.EcologicalCode.EcoDamageLiability`。

| 条款 | 判断与边界 | 定理 |
| --- | --- | --- |
| 1070 | 污染环境、破坏生态等造成他人民事权益损害的，本法已有规定时适用本法，本法未作规定时才转致民法典。两条法源路径互斥；无他人民事权益损害不进入本条；本法是否规定未核实时不推断转致民法典。转致只确定法源，不对民法典侵权责任构成要件、归责原则、举证责任或赔偿范围作实体判断。 | `civilLiabilityReferral_thisCode_iff`, `civilLiabilityReferral_civilCode_iff`, `civilLiabilityReferral_mutually_exclusive`, `civilLiabilityReferral_no_private_damage`, `civilLiabilityReferral_gap_unknown_not_civil_code` |
| 1073(1) | 国家损失赔偿的磋商主体限定为设区的市级以上地方人民政府，或者其指定的部门、机构；仅由部门、机构求偿但未获符合层级地方政府指定的，不享有磋商权限。须先满足违反法律规定、污染环境破坏生态等给国家造成损失。磋商未达成一致后政府才可以起诉；“可以”为权限，且未进行磋商时不得依第1款直接起诉。 | `stateClaimantEligible1073_iff`, `art1073_undesignated_department_no_power`, `governmentSuitPower1073_iff`, `governmentSuitPower1073_requires_failed_negotiation` |
| 1073(2) | 人民检察院补充起诉资格以责任前提与第1款适格主体为前提，并在“前款主体不进行磋商”或者“磋商未达成一致且不提起诉讼”时成立；前款主体已起诉或磋商已达成一致时被排除。若案件中特定主体不适格，不凭其不行为推定检察院资格成立或否定，保留未定。“可以”为裁量性权限，不是必须起诉义务。 | `procuratorateSuitPower1073_iff`, `procuratorateSuitPower1073_no_negotiation`, `procuratorateSuitPower1073_blocked_by_government_suit`, `procuratorateSuitPower1073_ineligible_claimant_undetermined` |
| 1074(1) | 海洋生态环境损害求偿主体须同时属于行使海洋生态环境监督管理权的部门并依照本法取得该项监督管理权；一般地方人民政府或未获授权的部门不享有本条求偿与起诉权限。本条以污染海洋环境、破坏海洋生态给国家造成损失为前提，未另设第1073条的“违反法律规定”文字前提，也未将“责任人不承担赔偿责任”设为部门起诉的前置条件。 | `marineDamage1074_iff`, `marineDepartmentPower1074_iff`, `art1074_no_authority_no_power`, `art1074_non_marine_department_no_power` |
| 1074(2) | 人民检察院补充起诉资格须同时具备海洋损害与国家损失、前款适格部门、责任人不承担损害赔偿责任及前款部门不提起诉讼。责任人已承担赔偿责任或前款部门已起诉时检察院资格不成立；特定主体非前款授权部门时保留未定。“可以”为权限，不是必须起诉义务。 | `procuratorateSuitPower1074_iff`, `procuratorateSuitPower1074_performance_blocks`, `procuratorateSuitPower1074_ineligible_department_undetermined` |
| 1075 | 民事公益诉讼原告限于人民检察院或者符合第147条第2款规定的社会组织；须以违反法律规定、污染环境破坏生态等损害社会公共利益为前提。人民检察院原告资格不另受社会组织登记与五年条件限制；未登记、专门性不足、连续不足五年、有违法记录的社会组织以及个人或其他主体不享有本条原告资格。“可以依法起诉”为原告资格而非起诉义务。 | `plaintiffStanding1075_iff`, `procuratorateStanding1075_iff`, `socialOrganizationStanding1075_iff`, `plaintiffStanding1075_unqualified_social_org`, `plaintiffStanding1075_other_plaintiff` |
| 147(2) | “符合本法规定的社会组织”须同时满足：依法在设区的市级以上人民政府民政部门登记；专门从事生态环境保护公益活动；连续五年以上；无违法记录。“连续五年以上”以连续满五年为最低门槛，含第五年，连续四年不成立。第147条第1款鼓励性规定不建成社会组织义务。 | `fiveYearsOrMore_iff`, `socialOrganizationQualifies147_iff`, `socialOrganizationQualifies147_five_year_boundary` |
| 147(3) | 符合前款规定的社会组织提起民事公益诉讼，人民法院应当依法受理；受理义务触发而法院未依法受理的构成本款义务违反。不满足“符合前款规定的社会组织”时不产生本款受理义务违反。 | `courtAcceptanceDuty147_iff`, `courtAcceptanceViolation147_iff` |
| 147(4) | 提起诉讼的社会组织不得通过诉讼牟取经济利益；仅针对已经提起诉讼的社会组织，未起诉不构成本款禁止违反。 | `socialOrgProfitViolation147_iff` |

每次核查同一损害事实、求偿主体与诉讼阶段。未核定或证据冲突的事实保留未定；只判断本专题条文规定的资格与触发条件，不判断具体行政区划层级归类、指定文件效力、实际损害数额、生态修复费用、管辖与诉讼费用，也不代替民法典的实体责任判断或行政诉讼、刑事诉讼程序。第147条第1款鼓励条款与第32条制度性宣示未建为私人义务或禁止。本文为形式化建模说明，待法学复核；未声称独立法学复核或 CI 已通过。
