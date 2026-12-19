## 行政处罚法法律责任触发与处置分流

《中华人民共和国行政处罚法》 · cn_04_026 · 1996-03-17通过、2021-01-22修订本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.AdministrativePenalty.LiabilityTriggers` · 命名空间 `CnLaw.Semantics.Administrative.AdministrativePenalty.LiabilityTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 76 | 行政机关实施行政处罚，有没有法定的行政处罚依据、擅自改变行政处罚种类或者幅度、违反法定的行政处罚程序、违反第二十条关于委托处罚的规定、执法人员未取得执法证件情形之一，触发责令改正与依法给予处分，五项情形逐项独立入参；对符合立案标准的案件不及时立案，触发依照前款规定责令改正与依法给予处分。 | `article76Paragraph1_established`, `article76Paragraph1_gates`, `article76Paragraph1_characterization`, `article76Paragraph2_established`, `article76Paragraph2_gates`, `article76Paragraph2_characterization` |
| 77 | 不使用罚款、没收财物单据或者使用非法定部门制发的罚款、没收财物单据，触发当事人有权拒绝与有权予以检举，四项行为逐项独立入参；使用非法定部门制发的单据另触发对使用的非法单据予以收缴销毁与依法给予处分，不使用单据时是否另行处分不在本模型结论内。 | `article77Refusal_established`, `article77Refusal_gates`, `article77Refusal_characterization`, `article77IllegalDocuments_established`, `article77IllegalDocuments_gates`, `article77IllegalDocuments_characterization` |
| 78 | 行政机关违反第六十七条的规定自行收缴罚款，或者财政部门违反第七十四条的规定向行政机关返还罚款、没收的违法所得或者拍卖款项，触发责令改正与依法给予处分；两类主体四项行为逐项独立入参，任一确立时结论即确立。 | `article78_established`, `article78_gates`, `article78_characterization` |
| 79 | 截留、私分或者变相私分罚款、没收的违法所得或者财物，触发予以追缴与依法给予处分，情节严重构成犯罪另触发依法追究刑事责任，三类行为与三类对象逐项独立入参；执法人员利用职务上的便利索取或者收受他人财物、将收缴罚款据为己有，构成犯罪触发依法追究刑事责任，情节轻微不构成犯罪触发依法给予处分，构成犯罪确立时处分不触发、未定时两路均保留未定。 | `article79Paragraph1_established`, `article79Paragraph1_gates`, `article79Paragraph1_characterization`, `article79Paragraph2_established`, `article79Paragraph2_gates`, `article79Paragraph2_characterization` |
| 80 | 使用或者损毁查封、扣押的财物，对当事人造成损失，触发依法予以赔偿与依法给予处分；使用、损毁与查封、扣押四项组合逐项独立入参，赔偿数额条文未定不在本结论内。 | `article80_established`, `article80_gates`, `article80_characterization` |
| 81 | 违法实施检查措施或者执行措施，给公民人身或者财产造成损害、给法人或者其他组织造成损失，触发依法予以赔偿与依法给予处分，情节严重构成犯罪另触发依法追究刑事责任；两类措施与四类损害损失逐项独立入参。 | `article81_established`, `article81_gates`, `article81_characterization` |
| 82 | 对应当依法移交司法机关追究刑事责任的案件不移交，以行政处罚代替刑事处罚，触发责令改正与依法给予处分，情节严重构成犯罪另触发依法追究刑事责任；应当移交、不移交、代替处罚逐项独立入参。 | `article82_established`, `article82_gates`, `article82_characterization` |
| 83 | 对应当予以制止和处罚的违法行为不予制止或者不予处罚，致使公民、法人或者其他组织的合法权益、公共利益或者社会秩序遭受损害，触发依法给予处分，情节严重构成犯罪另触发依法追究刑事责任；不予制止、不予处罚与五类损害逐项独立入参。 | `article83_established`, `article83_gates`, `article83_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S026），全法共86条。既有登记第13、14、32、33、36、51、60、63、64、72条不重证；第76条第1款镜像引文止于依法给予处分、列举五项镜像未逐项收录，以明示限定外部事实入参未逐项引用原文；第84条外国人等适用、第85条期限工作日与第86条施行不在本专题内。并列行为、并列主体、并列对象、并列处置逐项独立入参，情节严重、构成犯罪、情节轻微等附加事实未定时只影响依赖该事实的结论、未定不塌陷为否定。待法学复核：第77条不使用单据时处分的触发、第79条第2款索取收受财物与将收缴罚款据为己有的并列口径、第83条不予制止与不予处罚的并列口径。
