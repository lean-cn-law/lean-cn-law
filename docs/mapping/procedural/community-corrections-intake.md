---

## 社区矫正决定机关、执行地与接收

[《中华人民共和国社区矫正法》](https://mzt.fujian.gov.cn/gk/zcfg/flfggz/202004/t20200401_5227017.htm) · cn_04_072 · 通过 2019-12-28 · 施行 2020-07-01 · 核对 2026-12-17

模块 `CnLaw.Semantics.Procedural.CommunityCorrections.Intake` · 命名空间 `CnLaw.Semantics.CommunityCorrections.Intake`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 17.1、17.4 | 管制、缓刑、假释、暂予监外执行四类决定作出时均须确定执行地。决定机关限人民法院、监狱管理机关、公安机关；后两者仅批准暂予监外执行，不能判处管制、宣告缓刑或裁定假释。 | `court_decides_all`, `noncourt_only_outside_prison`, `police_cannot_impose_control` |
| 17.2–3 | 执行地以居住地为原则，多地居住时可以确定经常居住地；居住地、经常居住地无法确定或不适宜时，改按有利于接受矫正、融入社会的原则确定。多地居住且无需兜底时居住地与经常居住地两条依据同时成立，经常居住地为可选而非强制；无法确定或不适宜是否成立未核实时，依据判断保留未定（单地居住时经常居住地依据恒否定）。九种多地与兜底状态的三路径结果已逐项锁定。 | `fallback_forces_principle`, `habitual_requires_multiple`, `single_residence_route`, `unknown_fallback_stays_open`, `place_routes_all_states` |
| 18 | 决定机关根据需要可以委托社区矫正机构或有关社会组织调查评估，须同时覆盖社会危险性与对所居住社区的影响；评估进行时居民委员会、村民委员会等组织应当提供必要协助，未进行时协助义务未触发（与已提供严格区分）；所提意见仅供决定时参考，永不取得决定效力且不改变决定机关权限。完整性与意见均以评估实际进行为前提：未进行时不产生完整评估或参考意见；是否进行未定时，仅在两方面均无确定缺失时完整性保留未定，任一方面确定未覆盖时完整性即否定。完整性否定当且仅当未进行或任一方面确定未覆盖，未定当且仅当无确定缺失且至少一项未定。未委托不当然构成违反本条。 | `assessor_eligible`, `assessment_complete_iff`, `assessment_completeness_negated_iff`, `assessment_completeness_undetermined_iff`, `assistance_required_when_conducted`, `opinion_is_reference_only`, `unconducted_assessment_not_complete` |
| 19 | 决定须按照刑法、刑事诉讼法等法律规定的条件和程序进行，两项缺一不可；决定机关还须进行教育、告知应当遵守的规定、违反规定的法律后果，并责令按时报到；告知否定当且仅当四项中存在确定缺项，未定当且仅当无确定缺失且至少一项未定。 | `decision_basis_iff`, `notice_complete_iff`, `notice_negated_iff`, `notice_undetermined_iff`, `notice_missing_consequences` |
| 22 | 执行地社区矫正机构接收时须核对法律文书、核实身份、办理接收登记、建立档案，并宣告犯罪事实、执行社区矫正的期限与应当遵守的规定；接收否定当且仅当七项中存在确定缺项（仅漏宣告期限亦否定）；未定当且仅当七项均无确定缺失且至少一项未定，身份核实未明仅在其他六项均无确定缺失时使接收保留未定。 | `intake_complete_iff`, `intake_negated_iff`, `intake_undetermined_iff`, `intake_missing_archive` |

所引分句已逐字核对福建省民政厅公布的法律全文。各项判断限于同一对象的一次决定或一次接收；证据冲突或未核实的事实记为未定，已确定缺失的必要项仍可否定合取。本专题与同法第20、21条的通知、报到与移送时限衔接，不重复建模。

刑法、刑事诉讼法规定的具体实体条件与程序、居住地与经常居住地的认定标准、受托社会组织的资格，须另行核对。原文抽取结果与模型的独立对照、法学复核均待开展，未主张立法缺陷。
