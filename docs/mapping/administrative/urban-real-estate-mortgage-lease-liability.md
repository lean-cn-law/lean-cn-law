## 城市房地产管理法转让剩余年限、预售再转让、抵押与租赁、中介机构与法律责任分流

《中华人民共和国城市房地产管理法》 · cn_04_021 · 2020-01-01施行本（2019年第三次修正） · 核对 2026-12-18

模块 `CnLaw.Semantics.Administrative.UrbanRealEstate.MortgageLeaseLiability` · 命名空间 `CnLaw.Semantics.Administrative.UrbanRealEstate.MortgageLeaseLiability`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 42 | 房地产转让时，土地使用权出让合同载明的权利与义务随之转移；权利转移与义务转移分列两项，转让未确立时两项均保留未定、不编码为不转移。 | `article42_established`, `article42_gates`, `article42_characterization` |
| 43 | 以出让方式取得并转让房地产后，剩余年限为约定使用年限减去已经使用年限；超用如实负值、不钳制为零，负年限非法返回无结果。 | `article43_established`, `article43_gates`, `article43_characterization` |
| 44 | 受让人改变原出让合同约定的土地用途时，必须取得原出让方和市、县人民政府城市规划行政主管部门的同意，签订变更协议或者重新签订出让合同，并相应调整土地使用权出让金；两方同意互不替代，变更协议与重新签订并列任一即可。 | `article44_established`, `article44_gates`, `article44_characterization` |
| 46 | 商品房预售中，预购人将购买的未竣工的预售商品房再行转让时，该问题落入由国务院规定的范围；预售、预购人、未竣工与再行转让四项同时确立才触发。 | `article46_established`, `article46_gates`, `article46_characterization` |
| 47 | 抵押人以其合法的房地产以不转移占有的方式向抵押权人提供债务履行担保时，落入本条房地产抵押的定义；合法、不转移占有与提供担保互不替代。 | `article47Definition_established`, `article47Definition_gates`, `article47Definition_characterization` |
| 47 | 债务人不履行债务时，抵押权人依法以抵押的房地产拍卖所得的价款优先受偿的权利触发；债务人未履行、抵押权人主体与依法拍卖价款三项同时确立才触发。 | `article47Priority_established`, `article47Priority_gates`, `article47Priority_characterization` |
| 48 | 依法取得的房屋所有权连同该房屋占用范围内的土地使用权一并作为抵押财产时，落入本款可以设定抵押权的范围；房屋所有权与占用范围内土地使用权须连同，缺一不触发本款许可。 | `article48Para1_established`, `article48Para1_gates`, `article48Para1_characterization` |
| 48 | 土地使用权以出让方式取得时，落入本款可以设定抵押权的范围；以划拨方式取得的土地使用权不由本款触发，其拍卖价款处理见第51条模型。 | `article48Para2_established`, `article48Para2_gates`, `article48Para2_characterization` |
| 49 | 办理房地产抵押时，凭土地使用权证书与房屋所有权证书两证办理才满足本条要求；两证互不替代，任一未定保留未定。 | `article49_established`, `article49_gates`, `article49_characterization` |
| 50 | 房地产抵押中，抵押人与抵押权人签订书面抵押合同时满足本条要求；双方主体与书面形式互不替代。 | `article50_established`, `article50_gates`, `article50_characterization` |
| 53 | 房屋所有权人作为出租人将其房屋出租给承租人使用、由承租人向出租人支付租金时，落入本条房屋租赁的定义；出租人主体、出租使用与支付租金互不替代。 | `article53_established`, `article53_gates`, `article53_characterization` |
| 54 | 房屋租赁中，出租人与承租人签订书面租赁合同，约定租赁期限、租赁用途、租赁价格、修缮责任等条款以及双方的其他权利和义务，并向房产管理部门登记备案时，满足本条要求；明示四类条款、其他权利义务与登记备案互不替代。 | `article54_established`, `article54_gates`, `article54_characterization` |
| 55 | 住宅用房租赁执行国家和房屋所在城市人民政府规定的租赁政策触发第一项要求；租用房屋从事生产或者经营活动、由租赁双方协商议定租金和其他租赁条款触发第二项协商议定，两路分列、住宅政策一路未定不污染生产经营协商一路。 | `article55_established`, `article55_gates`, `article55_characterization` |
| 56 | 以营利为目的，房屋所有权人将以划拨方式取得使用权的国有土地上建成的房屋出租时，应当将租金中所含土地收益上缴国家；营利目的、划拨国有土地上建成房屋、出租三项同时确立才触发。 | `article56_established`, `article56_gates`, `article56_characterization` |
| 57 | 机构为房地产咨询机构、房地产价格评估机构、房地产经纪机构或者其他房地产中介服务机构之一时，落入本条房地产中介服务机构的范围；三类明示机构与「等」所涵盖的其他机构并列独立入参。 | `article57_established`, `article57_gates`, `article57_characterization` |
| 58 | 设立房地产中介服务机构，向工商行政管理部门申请设立登记并领取营业执照后，方可开业；申请登记与领取营业执照互不替代，未领取不编码为可以开业。 | `article58Para2_established`, `article58Para2_gates`, `article58Para2_characterization` |
| 64 | 违反本法第十一条或者第十二条规定，擅自批准出让或者擅自出让土地使用权用于房地产开发时，由上级机关或者所在单位给予有关责任人员行政处分的触发成立；两条违反依据与两种擅自行为并列独立入参，任一分支确立时其余未定不污染。 | `article64_established`, `article64_gates`, `article64_characterization` |
| 65 | 违反本法第三十条规定、未取得营业执照擅自从事房地产开发业务时，责令停止房地产开发业务活动、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核并处罚款权限触发，不编码为必须罚款。 | `article65_established`, `article65_gates`, `article65_characterization` |
| 67 | 违反本法第四十条第一款规定转让房地产时，责令缴纳土地使用权出让金、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核权限触发，不编码为必须罚款。 | `article67_established`, `article67_gates`, `article67_characterization` |
| 69 | 违反本法第五十八条规定、未取得营业执照擅自从事房地产中介服务业务时，责令停止房地产中介服务业务活动、没收违法所得与可以并处罚款三项处置触发；「可以并处罚款」只核权限触发，不编码为必须罚款。 | `article69_established`, `article69_gates`, `article69_characterization` |
| 70 | 没有法律、法规依据向房地产开发企业收费时，上级机关责令退回所收取钱款触发第一项；情节严重另触发由上级机关或者所在单位给予直接责任人员行政处分第二项，情节严重未定不污染退回一路。 | `article70_established`, `article70_gates`, `article70_characterization` |
| 71 | 房产管理部门或者土地管理部门工作人员玩忽职守或者滥用职权并构成犯罪时，依法追究刑事责任触发第一项；不构成犯罪时给予行政处分触发第二项，两路以构成犯罪与否分流、互不替代。 | `article71Para1_established`, `article71Para1_gates`, `article71Para1_characterization` |
| 71 | 房产管理部门或者土地管理部门工作人员利用职务上的便利，索取他人财物或者非法收受他人财物为他人谋取利益并构成犯罪时，依法追究刑事责任触发第一项；不构成犯罪时给予行政处分触发第二项，索取与非法收受并列独立入参。 | `article71Para2_established`, `article71Para2_gates`, `article71Para2_characterization` |
| 72 | 在城市规划区外的国有土地范围内取得房地产开发用地的土地使用权，从事房地产开发、交易活动或者实施房地产管理时，参照本法执行；开发、交易与管理并列独立入参，参照执行不编码为直接适用本法全部规定。 | `article72_established`, `article72_gates`, `article72_characterization` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N.Administrative.S021），全法共73条。既有登记第26、38、39、40、41、45、51、52、62、68条不重证；他人在审专题涉及的第38、39、40、45、66条不在本专题内；第58条第1款设立条件镜像引文止于列举前，本专题收窄不建模并披露；第1、73条不在本专题内。多条引文在镜像中分段或者止于分号前，逐条范围说明写明取段与后段编码方式。并列主体、并列行为、并列处置逐项独立入参，析取为强克莱尼语义，未定只在可能影响结果时传播；剩余年限整数年、超用负值如实给出。待法学复核：第42条权利义务转移与登记衔接、第43条剩余年限负值处理与续期收回、第44条出让金调整数额、第46条国务院再行转让规定内容、第47条优先受偿顺位、第54条登记备案缺口效力与「等条款」范围、第55条租赁政策内容、第56条土地收益核定、第57条「等」范围、第58条设立条件补齐、第64条后段刑事责任衔接、第65、67、69条罚款数额与违法所得核定、第70条情节严重认定、第71条罪名刑罚与处分档次、第72条参照执行范围。
