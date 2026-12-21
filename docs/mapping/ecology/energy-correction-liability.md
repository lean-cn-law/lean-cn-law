## 节能违法的改正程序与后续责任

模块 `CnLaw.Semantics.Ecology.EnergyEnforcement.CorrectionAndLiability`，命名空间 `CnLaw.Semantics.EnergyEnforcement`。

[《中华人民共和国节约能源法》](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_0cfc85aa82984eb2b10a5c8b63368bf0.html)（`cn_07_011`）按[第二次修正决定](https://swj.beijing.gov.cn/swdt/tzgg/201912/t20191218_1276859.html)于2018-10-26公布修正并施行。2026-12-19核对市场监管总局正文，六处引文与固定镜像 `lexifina/china-law@8cfb75cf/法律/节约能源法` 一致。检索2026-08-28以来的修改决定，未发现本法另行修订或废止。

| 条款 | 改变结果的事实与责任界限 | 证明 |
| --- | --- | --- |
| 73.2 | 应备案未备案或使用不合规标识，任一违反即应由市场监督管理部门责令限改。逾期不改罚1万至3万元。 | `energy_label_conduct`, `energy_label_grounds` |
| 74 | 用能单位配备或使用能源计量器具不合规，市场监督管理部门应责令限改。逾期不改罚1万至5万元。 | `energy_meter_conduct`, `energy_meter_grounds` |
| 77 | 违法向本单位职工免费供能或实行能源消费包费制，节能主管部门应责令限改。逾期不改罚5万至20万元。与第74条仅在5万元这一点重合。 | `staff_energy_conduct`, `staff_energy_grounds`, `energy_meter_supply_intersection` |
| 78 | 电网企业未依法安排合规机组并网或未执行国家上网电价规定，国家电力监管机构应责令改正。即使没有造成发电企业经济损失，改正要求仍在，赔偿事由不成立。 | `grid_energy_conduct`, `grid_energy_order`, `grid_energy_loss` |
| 81 | 公共机构采购用能产品、设备，未按名录优先采购或采购明令淘汰品，政府采购监督管理部门应警告，可并处罚款。对直接负责的主管人员和其他直接责任人员处分并通报。同一人两类身份均肯定时个人结论待核。 | `energy_purchase_conduct`, `energy_purchase_warning`, `energy_purchase_personnel`, `energy_remedies_scope` |
| 84 | 重点用能单位的岗位管理违法成立，节能主管部门应责令改正。责令后拒不改正罚1万至3万元。仅知逾期且拒改未核，罚款待定。 | `energy_key_conduct`, `energy_key_correction`, `energy_refusal_required`, `energy_delay_vs_refusal` |
| 73.2、74、77、84 | 分别核对行为、应责令、实际责令和后续违抗。金额按整数分独立核对，“以上”“以下”按含本数理解，任一端点外1分即越界。 | `energy_default_routes`, `energy_correction_scope`, `energy_correction_bands` |

每次核对同一主体、同一事项。主体不适用或身份未核时，单列行为判断，责任待核。事实分成立、否定和未定，单项证据冲突记未定。未责令却记录针对该命令的违抗，或行为已否却记录相应责令或违抗，罚款待核。第78条两种违反均否却归因于该违反的损失，赔偿待核。

期限是否已过且仍未改由外部核定，条文未给统一天数。第84条由外部核定设岗、聘任及向两类部门备案的整体违法性，不从单项缺失直接推出处罚。第73条只查第2款。主管机关按条文固定，不判断具体机构权限、处罚竞合、实际金额或个案免责。
