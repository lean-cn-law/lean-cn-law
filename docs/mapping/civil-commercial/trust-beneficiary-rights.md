## 信托法受益人资格与受益权（第43—48条）

《中华人民共和国信托法》 · cn_03_016 · 2001-10-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.CivilCommercial.Trust.BeneficiaryRights` · 命名空间 `CnLaw.Semantics.CivilCommercial.Trust.BeneficiaryRights`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 43① | 受益人主体范围为开放列举（自然人／法人／依法成立的其他组织），主体是否属该范围由外部核定，未定不编码为资格排除。 | `beneficiaryEligible_identity`, `beneficiaryEligible_unknown_not_excluded` |
| 43③ | 受托人得为受益人但不得为同一信托的唯一受益人；禁止以『是唯一受益人』为触发，事实未定不臆断；委托人可为唯一受益人以 supporting 并列（术语相对性）。 | `trusteeSoleBeneficiaryBarred_identity`, `trusteeSoleBeneficiaryBarred_not_sole_no_bar` |
| 44 | 文件无另外规定时法定生效时点默认适用；文件有规定时默认不适用、改从文件（非受益权否定）；例外未定保持未定。 | `statutoryVestingApplies_established_iff`, `statutoryVestingApplies_override_defers`, `statutoryVestingApplies_unknown_stays` |
| 45 | 均等比例为共同受益人且文件未规定分配比例／方法两项合取的兜底默认（negated 主导、fail-closed）；文件已有规定从文件。 | `coBeneficiaryEqualShare_established_iff`, `coBeneficiaryEqualShare_negated_dominates`, `coBeneficiaryEqualShare_both_undetermined` |
| 46① | 受益人可以放弃受益权（裁量授权非义务）；放弃是否作出由外部核定，未声明不编码为义务违反。 | `waiverDeclared_identity`, `waiverDeclared_unknown_stays` |
| 46② | 全体受益人放弃致信托终止（羁束）；非全体仅表示本路径未触发，不等于确定不终止（第53条另定，范围外未定）。 | `terminationByAllWaiver_identity`, `terminationByAllWaiver_unknown_not_denied` |
| 46③ | 部分放弃的受益权按文件规定的人→其他受益人→委托人或其继承人顺位归属；在先顺位未定时保持未定、不越级（fail-closed）。 | `waiverAttributionOrder_first_priority`, `waiverAttributionOrder_first_undetermined_blocks`, `waiverAttributionOrder_second_priority`, `waiverAttributionOrder_third_fallback`, `waiverAttributionOrder_all_absent` |
| 47 | 受益权清偿债务以不能清偿且无限制性规定合取为条件（裁量授权，negated 主导、fail-closed）；有禁止规定时取反。 | `debtSatisfactionPermitted_established_iff`, `debtSatisfactionPermitted_restriction_bars`, `debtSatisfactionPermitted_both_undetermined` |
| 48 | 受益权依法转让继承以依法且无文件限制合取为条件（裁量授权，negated 主导）；文件有限制时取反。 | `transferPermitted_established_iff`, `transferPermitted_doc_restriction_bars`, `transferPermitted_both_undetermined` |

所引原文逐字核对中国人大网现行全文（主席令第五十号、国务院公报 2001 年第 20 号）与仓库固定镜像逐条规范层（CnLawNational.N.CivilCommercial.S016，施行日 2001-10-01），全法 74 条。2001-04-28 通过、2001-10-01 施行，施行以来未作修正，第43—48条无条号位移。镜像引文截断披露：第46条第3款 quotation 止于引导句『按下列顺序确定归属：』，三个顺位列举记于 scopeNote 并按官方全文核对，不伪造引文字句。事实未定时按强克莱尼三值语义传播，范围外返回未定而非义务否定；裁量授权（可以）与羁束义务（应当／不得）分列，必要条件一律 fail-closed。待外部核定：主体类型、是否唯一受益人、文件例外、分配规定、放弃声明、各顺位归属人、不能清偿、限制性规定、依法形式。
