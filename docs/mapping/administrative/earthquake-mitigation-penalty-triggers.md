## 防震减灾法法律责任触发、罚款幅度与处置分流

《中华人民共和国防震减灾法》 · cn_04_033 · 2008-12-27修订、2009-05-01施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.EarthquakeMitigation.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Administrative.EarthquakeMitigation.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 82 | 不依法作出行政许可或者办理批准文件、发现违法行为或者接到举报后不予查处、其他未依照本法规定履行职责，三类行为任一成立即触发对直接负责的主管人员和其他直接责任人员依法给予处分。 | `article82_established`, `article82_gates`, `article82_characterization` |
| 83 | 未按照法律、法规和国家有关标准进行地震监测台网建设时，触发责令改正，触发采取相应的补救措施，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。 | `article83_established`, `article83_gates`, `article83_characterization` |
| 84 | 有第84条第1款所列行为之一时，触发责令停止违法行为并恢复原状或者采取其他补救措施；该行为造成损失时，另触发依法承担赔偿责任。 | `article84_established`, `article84_gates`, `article84_characterization` |
| 84 | 单位有第84条第1款所列违法行为且情节严重时，触发二万元以上二十万元以下罚款。 | `article84UnitFineTrigger_established`, `article84UnitFineTrigger_gates`, `article84UnitFineTrigger_characterization` |
| 84 | 拟定罚款在二万元以上二十万元以下时幅度合规确立；恰为二万元与恰为二十万元均在内。 | `article84UnitFineBand_established`, `article84UnitFineBand_gates`, `article84UnitFineBand_characterization` |
| 84 | 个人有第84条第1款所列违法行为且情节严重时，触发二千元以下罚款。 | `article84IndividualFineTrigger_established`, `article84IndividualFineTrigger_gates`, `article84IndividualFineTrigger_characterization` |
| 84 | 拟定罚款为正数且不超过二千元时幅度合规确立；恰为二千元在内。 | `article84IndividualFineBand_established`, `article84IndividualFineBand_gates`, `article84IndividualFineBand_characterization` |
| 84 | 第84条情形构成违反治安管理行为时，触发由公安机关依法给予处罚。 | `article84PublicSecurity_established`, `article84PublicSecurity_gates`, `article84PublicSecurity_characterization` |
| 86 | 外国的组织或者个人未经批准在中华人民共和国领域和中华人民共和国管辖的其他海域从事地震监测活动时，触发责令停止违法行为，触发没收监测成果和监测设施，并触发并处罚款。 | `article86_established`, `article86_gates`, `article86_characterization` |
| 86 | 情节不严重时拟定罚款在一万元以上十万元以下合规，情节严重时拟定罚款在十万元以上五十万元以下合规；恰为十万元在两档均合规，情节未定时恰为十万元仍合规、其余两档并集内金额保留未定。 | `article86FineBand_established`, `article86FineBand_gates`, `article86FineBand_characterization` |
| 86 | 外国人有第86条第1款规定行为时，触发缩短其在中华人民共和国停留的期限或者取消其在中华人民共和国居留的资格；情节严重时，另触发限期出境或者驱逐出境。 | `article86ForeignIndividual_established`, `article86ForeignIndividual_gates`, `article86ForeignIndividual_characterization` |
| 88 | 向社会散布地震预测意见、地震预报意见或者其评审结果，或者在地震灾后过渡性安置、地震灾后恢复重建中扰乱社会秩序，且构成违反治安管理行为时，触发由公安机关依法给予处罚。 | `article88_established`, `article88_gates`, `article88_characterization` |
| 89 | 地震灾区的县级以上地方人民政府迟报、谎报或者瞒报地震震情、灾情等信息时，触发由上级人民政府责令改正，并触发对直接负责的主管人员和其他直接责任人员依法给予处分。 | `article89_established`, `article89_gates`, `article89_characterization` |
| 90 | 侵占、截留或者挪用地震应急救援、地震灾后过渡性安置或者地震灾后恢复重建的资金、物资时，触发责令改正并追回被侵占、截留、挪用的资金、物资，触发对单位给予警告或者通报批评，触发对直接负责的主管人员和其他直接责任人员依法给予处分；有违法所得时另触发没收违法所得。 | `article90_established`, `article90_gates`, `article90_characterization` |
| 91 | 违反本法规定且构成犯罪时，触发依法追究刑事责任；是否构成犯罪未定时刑事责任保留未定。 | `article91_established`, `article91_gates`, `article91_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S033），全法共93条。既有登记第85、87条不重证；第84条第1款列举各项在镜像引文中缺失（引文止于冒号），本专题只以「有该款所列行为之一」为入参、不逐项建模列举内容；第92条定义、第93条施行不在本专题内。并列主体、并列行为、并列处置逐项独立入参，附加事实未定时只影响依赖该事实的结论、未定不塌陷为否定，金额以人民币分整数计。待法学复核：第82条处分种类、第83条补救措施内容、第84条列举各项认定与损失赔偿数额、第86条批准程序与情节严重认定、第88条治安处罚种类、第89条处分种类、第90条警告与通报批评的选择及违法所得核定、第91条罪名与刑罚。
