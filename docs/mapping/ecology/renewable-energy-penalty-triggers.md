## 可再生能源法优惠贷款资格、监督检查与法律责任触发、罚款幅度

《中华人民共和国可再生能源法》 · cn_07_014 · 2009-12-26修正、2010-04-01施行本 · 核对 2026-12-18

模块 `CnLaw.Semantics.Ecology.RenewableEnergy.PenaltyTriggers` · 命名空间 `CnLaw.Semantics.Ecology.RenewableEnergy.PenaltyTriggers`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 25 | 项目列入国家可再生能源产业发展指导目录、符合信贷条件且为可再生能源开发利用项目时，金融机构可以提供有财政贴息优惠贷款的资格条件成立；「可以」不编码为必须提供。 | `article25_established`, `article25_gates`, `article25_characterization` |
| 27 | 主体为电力企业时，触发真实、完整地记载和保存可再生能源发电有关资料的义务，并触发接受电力监管机构检查和监督的义务。 | `article27_established`, `article27_gates`, `article27_characterization` |
| 27 | 电力监管机构进行检查时，触发依照规定的程序进行的义务，并触发为被检查单位保守商业秘密和其他秘密的义务。 | `article27Inspection_established`, `article27Inspection_gates`, `article27Inspection_characterization` |
| 28 | 有第28条所列行为之一时，触发责令改正与对负有责任的主管人员和其他直接责任人员依法给予行政处分；该行为构成犯罪时另触发依法追究刑事责任，构成犯罪未定不污染前两项。列举各项在镜像引文中缺失，只以所列行为之一入参。 | `article28_established`, `article28_gates`, `article28_characterization` |
| 29 | 电网企业未按照规定完成收购可再生能源电量并造成可再生能源发电企业经济损失时，触发承担赔偿责任与责令限期改正；拒不改正时另触发经济损失额一倍以下罚款，拒不改正未定不污染前两项。 | `article29_established`, `article29_gates`, `article29_characterization` |
| 29 | 拟定罚款为正数且不超过可再生能源发电企业经济损失额时幅度合规；恰为经济损失额在内，经济损失额为零时不存在正数合规罚款，金额以人民币分整数计、任一为负数保留未定。 | `article29FineBand_established`, `article29FineBand_gates`, `article29FineBand_characterization` |
| 31 | 石油销售企业未按照规定将符合国家标准的生物液体燃料纳入其燃料销售体系并造成生物液体燃料生产企业经济损失时，触发承担赔偿责任与责令限期改正；拒不改正时另触发经济损失额一倍以下罚款，拒不改正未定不污染前两项。 | `article31_established`, `article31_gates`, `article31_characterization` |
| 31 | 拟定罚款为正数且不超过生物液体燃料生产企业经济损失额时幅度合规；恰为经济损失额在内，经济损失额为零时不存在正数合规罚款，金额以人民币分整数计、任一为负数保留未定。 | `article31FineBand_established`, `article31FineBand_gates`, `article31FineBand_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Ecology.S014），全法共33条。既有登记第20、21、24、30条不重证；第26条在镜像引文中仅存末句「具体办法由国务院规定」、前句缺失，本专题不建模第26条；第28条列举各项在镜像引文中缺失（引文止于冒号），只以「有该条所列行为之一」为入参、不逐项建模列举内容；第32条定义、第33条施行不在本专题内。并列主体、并列行为、并列处置逐项独立入参，附加事实未定时只影响依赖该事实的结论、未定不塌陷为否定，金额以人民币分整数计。待法学复核：第25条目录与信贷条件认定及贴息比例、第27条资料范围与保存期限及检查程序与秘密范围、第28条列举各项认定与行政处分种类及罪名刑罚、第29条收购完成认定与经济损失核定及零损失时罚款、第31条纳入销售体系认定与经济损失核定及零损失时罚款。
