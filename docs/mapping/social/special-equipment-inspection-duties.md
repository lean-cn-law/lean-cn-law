## 特种设备检验检测中，谁须报告隐患，谁能提出投诉

模块 `CnLaw.Semantics.Social.SpecialEquipment.InspectionDuties`，命名空间 `CnLaw.Semantics.SpecialEquipment.InspectionDuties`。

[《中华人民共和国特种设备安全法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)（cn_06_022）于 2013-06-29 通过并公布，2014-01-01 施行。2026-12-19 逐句核对市场监管总局全文，所引文字与固定镜像 `lexifina/china-law@8cfb75cf/法律/特种设备安全法` 一致。查阅[现行有效法律目录](https://www.samr.gov.cn/fgs/sjdt/art/2026/art_93a4fbac2ce14ab6baab60b0cd452ef4.html)并检索 2026-08-28 之后的修废信息，未见新版通过或废止决定。[2026-11-06 修改十五部法律的决定](https://legalinfo.moj.gov.cn/zhfxfzzx/fzzxyw/202611/t20261108_541570.html)未涉及本法。

每次核对同一事项。主体或业务范围不符、尚未确认时，所问结论待核。范围内区分成立、不成立和待核。下表只判断列明的条件和义务，不推导处罚或免责。

| 条款 | 判断与边界 | 证明 |
| --- | --- | --- |
| 51(1) | 人员从业前须经考核并取得相应资格。否认考核却确认依该考核取得资格时，原始合取不成立，人员结论因证据冲突待核。 | `equipment_qualification_iff`、`equipment_qualification_conflict` |
| 51(2) | 按“以上”含本数，同一时点在 1 家执业未触及禁令，2、3 家均触及。家数不明时禁令判断待核，已知变更仍须依法办手续。先后任职不累加。 | `equipment_practice_count`、`equipment_practice_threshold`、`equipment_practice_scope` |
| 52(1) | 检验检测工作须同时符合法律、行政法规和安全技术规范。任一项明确违反，即使另一项不明也不能认定全部合规。 | `equipment_work_standards` |
| 53(2) | 机构或其人员在作业中发现严重事故隐患，须及时告知相关单位并立即报告主管部门。已及时告知但未立即报告，只有报告一项欠缺。未发现不能证明设备安全。 | `equipment_hazard_trigger`、`equipment_hazard_omissions` |
| 54 | 生产、经营、使用单位须依安全技术规范向机构及其人员提供相关资料和必要条件。只交资料而未提供必要条件，配合要求仍未满足。 | `equipment_materials_and_conditions` |
| 55(1) | 机构及其人员对作业中知悉的商业秘密负保密义务。即使受检单位已完成两项配合，资料是否属商业秘密仍须另查，属性未知且已在作业中知悉时结论待核。 | `equipment_secrecy_scope`、`equipment_materials_secrecy` |
| 56 | 限检验机构或其检验人员与相应生产、经营、使用单位。利用检验工作并故意刁难，单位有权向主管部门投诉。部门已收到此类投诉而故意尚待查明时，投诉权依据待核，及时调查处理义务已触发。仅从事检测时两项待核。 | `equipment_complaint_right`、`equipment_complaint_receipt` |

“及时”“立即”、隐患严重程度、秘密属性和故意均由外部核实，不设统一时限。未核验机构准入、变更手续履行、服务质量、报告出具和监督抽查、资料真实性责任或经营限制。第 56 条按接诉启动调查的程序顺序建模，具体投诉是否属于该条仍需核实。
