## 证券投资者的交易保护、举证与代表诉讼

模块 `CnLaw.Semantics.CivilCommercial.SecuritiesInvestor.Remedies`，命名空间 `CnLaw.Semantics.SecuritiesInvestor.Remedies`。

[《中华人民共和国证券法》第六章](https://www.csrc.gov.cn/fujian/c105584/c1288028/content.shtml)（cn_03_013）于2019-12-28修订公布，2020-03-01施行。[证监会法规库](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335)标示现行有效。2026-12-19核查，未检出2026-08-28后通过的修废决定，[修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。所引分句与固定镜像 `lexifina/china-law@8cfb75cf/法律/证券法` 一致。

| 条款 | 条件和边界 | 证明 |
| --- | --- | --- |
| 88(2) | 投资者拒绝提供信息，或有其他不按明示要求提供信息的情形，均触发证券公司告知后果和按规定拒绝销售、提供服务的共同义务条件。只查触发，不查履行。 | `securities_information_response` |
| 89(2) | 普通投资者与证券公司发生纠纷即触发公司举证义务。合规和不存在误导、欺诈等情形均须证明。一项确定不能证明即触发本款赔偿责任，只有一项待核而另一项已证时，赔偿待定。 | `securities_proof_burden`, `securities_unfinished_proof` |
| 90(3)–(4) | 直接或变相有偿公开征集股东权利均受禁止。赔偿另查违法征集与损失的因果关系，公司或股东一方受损即可。双方无损时即使违反禁令也缺少损害要件。 | `securities_paid_without_damage`, `securities_solicitation_damage` |
| 92(3) | 发行人未能按期兑付债券本息，受托管理人可以接受委托。以自己名义代表持有人提起或参加民事诉讼或清算程序还须实际获委托。部分委托即可，权限限于委托人。 | `securities_bond_representation` |
| 94(1) | 普通投资者与证券公司发生证券业务纠纷并提出调解请求，公司不得拒绝。同一纠纷尚未请求调解时，第89条举证义务仍成立。未触发本句不推断公司可拒绝。 | `securities_mediation_conditions`, `securities_mediation_and_burden` |
| 95(3) | “以上”含本数，初次有效委托49人不足，50、51人均达标。为个人登记还须经证券登记结算机构确认且未有效明示退出。人数未知时人数条件未定，但已退出或确认条件明确不成立可独立否定该人的登记条件。 | `securities_initial_registration`, `securities_delegation_boundary`, `securities_missing_count` |
| 88–95 | 限表列条款。主体或场景不符、未核时各项均未定。 | `securities_remedy_scope` |

同一事实的证据冲突按未定输入。普通身份、证明能力、违法性、损失归因、委托效力和退出效力由外部核定。未定仅在可能改变结果时传递。否定只涉及所查条件，不判最终免责或赔偿数额。

[最高人民法院关于证券纠纷代表人诉讼若干问题的规定](https://www.court.gov.cn/zixun/xiangqing/245501.html)第42条规定自2020-07-31施行。依第32、34至36条，初次人数取权利登记公告期间特别授权的权利人数。个人退出按程序核定，不能用诉中退出后的剩余人数倒推初始资格。模型不计算退出期限，不判法院实际登记或持续资格。以上为选款证明，未发现足以认定立法缺陷的冲突。
