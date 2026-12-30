## 特种设备施工告知、验收后移交与监督检验

依[特种设备安全法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html)第23至25条和[主席令第四号](https://zjw.sh.gov.cn/cmsres/35/3522cd08e108431780041a9543d90a13/66f2f11fae651fe8d433494e6d5f2413.pdf)。一次只查同一设备、同一过程。分别判断告知、移交是否合格，归档和监督检验有无缺口，出厂或交付使用是否受禁。

模块和定理前缀为 `CnLaw.Semantics.Social.SpecialEquipment.ConstructionAndHandover`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第23条 | 施工单位就安装、改造或修理作出的同一告知，检查施工前、书面、拟施工内容和接收机关。 | `valid_notice_iff`、`valid_notice_excluded` |
| 第23条 | 直辖市或设区的市均有对应主管部门。口头告知、开工后补告不满足要求，职权不明保留待核。核对条号和版本。 | `notice_recipient_and_form`、`notice_source` |
| 第24条 | 从验收后计算，三十日的上界包含最后一日。计入日数未知时待核。 | `window_iff`、`window_excluded` |
| 第24条 | 竣工后的施工单位在验收后按期将相关技术资料和文件交给使用单位，逐项核验同一次移交。 | `proper_transfer_iff`、`proper_transfer_excluded` |
| 第24条 | 使用单位已接收后，分别核查资料和文件有无存入该设备的安全技术档案。 | `filing_gap_iff`、`filing_gap_excluded` |
| 第24条 | 检验期限两侧、移交先后、缺少文件与接收后归档缺项，核对两句各自的出处。 | `transfer_dates_and_filing`、`handover_sources` |
| 第25条 | 生产单位制造适用范围内的设备或对所列设备安装、改造、重大修理，分别核查监督检验范围。 | `needs_inspection_iff`、`needs_inspection_excluded`、`repair_and_manufacture` |
| 第25条 | 对属于应检范围的过程，核查是否监督检验、是否由特种设备检验机构实施和是否符合安全技术规范。 | `inspection_gap_iff`、`inspection_gap_excluded` |
| 第25条 | 未经监督检验或监督检验不合格，各自足以使所查出厂或交付使用行为落入禁令。 | `prohibited_step_iff`、`prohibited_step_excluded` |
| 第25条 | 程序缺口不直接证明检验不合格。另测未检出厂、结果未知和交付使用，核两处定位。 | `procedure_and_result`、`inspection_sources` |
