---

## 民办学校受教育者的权益和申诉

按[民办教育促进法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html)第 33、43 条及[第三次修正的施行依据](https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml)核对。缺口成立表示所查义务有欠缺，申诉权成立表示所选主体可循该途径申诉。

模块和定理前缀为 `CnLaw.Semantics.Administrative.PrivateEducation.StudentRightsAndComplaints`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第33条第1款 | 按民办学校侵害本校受教育者合法权益这一情形核对保障缺口。 | `rights_gap_iff`、`rights_gap_excluded` |
| 第33条第2款 | 查明是否建立学籍管理制度及制度是否符合国家规定。 | `register_gap_iff`、`register_gap_excluded` |
| 第33条第2款 | 对具体奖励或处分核实是否符合国家规定。制度和个案可以得出不同结果。 | `measure_gap_iff`、`measure_gap_excluded`、`management_paths_diverge` |
| 第43条 | 民办学校侵犯受教育者的合法权益时，受教育者或其亲属可向教育行政部门或其他有关部门申诉。 | `complaint_right_iff`、`complaint_right_excluded`、`petition_condition_is_infringement` |
| 第43条 | 有关部门接到该事项的申诉后应当及时处理。核查迟延不要求先查明侵害。 | `handling_gap_iff`、`handling_gap_excluded`、`handling_independent_of_merits` |
| 第33条第2款、第43条 | 具体处分不合规定、侵害待核、申诉已经到达可同时出现。 | `sanction_and_pending_merits` |
| 第43条 | 亲属有权申诉与已经提出并送达申诉分开判断。 | `relative_can_complain_before_filing` |
| 第33、43条 | 五处引文对应本法的条款和版本。 | `complaint_sources` |
