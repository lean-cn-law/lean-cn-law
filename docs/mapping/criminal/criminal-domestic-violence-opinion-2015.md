# 《法发〔2015〕4号》反家暴犯罪意见形式化映射

- **模块路径**：`CnLaw/Semantics/Criminal/GeneralProvisions/DomesticViolenceCriminalOpinion2015.lean`
- **命名空间**：`CnLaw.Semantics.Criminal.GeneralProvisions.DomesticViolenceCriminalOpinion2015`
- **主法源**：《最高人民法院 最高人民检察院 公安部 司法部关于依法办理家庭暴力犯罪案件的意见》（`法发〔2015〕4号`，2015-03-02 印发，全文 25 项，待登记标识 `fafa_2015_4`）
- **桥接主干**：`AbuseOfFamilyMembersCrime`（《刑法》第 260 条）、`PersonalRightsAndSelfDefense`（《刑法》第 20 条）

## 一、核心规则与定理映射表

| 项号范围 | 核心模型与定理 | 法学含义与核验边界 |
| :--- | :--- | :--- |
| 第 6、9 项 | `art6DvTrackRouting`、`art9ProxyProsecutionAllowed`、`art6_art9_verified` | 刑治民三轨分流；近亲属与人民检察院分层代为告诉（受强制威吓支合取“告诉才处理”要件） |
| 第 17 项 | `art17AbuseAggravatedCircumstances`、`art17AbuseVsIntentionalHarm`、`art17AbandonmentVsHomicide`、`art17_charge_boundaries_and_art260_bridge` | 虐待四类“情节恶劣”桥接第 260 条；区分虐待加重档 vs 故意伤害/杀人、遗弃罪（一般规则）vs 故意杀人罪 |
| 第 19–20 项 | `art19DvSelfDefenseBridge`、`art20LongTermDvMitigation`、`art19_art20_verified` | 反家暴正当防卫/双要件过当桥接第 20 条；长期家暴三元合取方可“可以”认故意杀人“情节较轻” |
| 第 22–23 项 | `art22_23ProtectiveMeasuresAndGuardianshipRevocation`、`art22_23_verified` | 告知申请撤销施暴人监护资格、违抗人身安全保护裁定构成犯罪追刑责（不含第 21 项禁止令） |

## 二、规范边界声明

- 与在审《反家庭暴力法》条文 PR 保持零重叠；不替代司法机关对“手段残忍”“情节不是特别恶劣”及“既往家暴严重程度”之综合事实认定。
- 三值强克莱尼判定函数中，未定值仅在可能决定当前输出时保持待查，不被静默坍缩为否定（强克莱尼并非刑事证明标准）。
