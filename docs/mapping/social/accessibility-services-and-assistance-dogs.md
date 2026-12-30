## 就医便利、无障碍服务与携带服务犬

[无障碍环境建设法](https://gxca.miit.gov.cn/zwgk/zcwj/flfg/art/2024/art_340a68cb6a8e45ae81c121630dd37346.html)第44至46条，依[主席令第六号](https://legalinfo.moj.gov.cn/pub/sfbzhfx/ttzdxw/202306/t20230629_481641.html)自2023年9月1日起施行。第45条只判断是否符合鼓励方向，其他两条判断具体义务有无缺口。

模块和定理前缀为 `CnLaw.Semantics.Social.AccessibleServices.ServicesAndAssistanceDogs`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第44条第1款 | 医疗卫生机构未为残疾人或老年人就医提供便利，或者便利与服务内容不相符。 | `visit_gap_iff`、`visit_gap_excluded` |
| 第44条第2款 | 相关机构的无障碍设备与具体服务各自核查。某项服务不适用时，仍查设备配备。 | `care_gap_iff`、`care_gap_excluded` |
| 第44条 | 设备齐全而服务缺失、便利是否合适待核等反例，并核对两款出处。 | `equipment_and_service`、`health_sources` |
| 第45条第1款 | 按场所的服务内容核对辅助器具、咨询引导等受鼓励的服务方式，保留其他方式。 | `support_iff`、`support_excluded` |
| 第45条第2款 | 邮政或快递企业为行动不便的残疾人或老年人上门收寄，符合鼓励方向。 | `pickup_iff`、`pickup_excluded` |
| 第45条 | 区分送件到家与上门收寄，行动不便不明时保留待核。另核两款出处。 | `delivery_is_not_pickup`、`support_sources` |
| 第46条第1款 | 残疾人携带服务犬时，按所查公共场所、交通运输设施或公共交通运输工具与单位的对应关系核对提供便利的缺口。 | `operator_gap_iff`、`operator_gap_excluded` |
| 第46条第2款 | 在列明场合携带服务犬，查国家有关规定、明显识别装备与必要防护措施，三项均须核实。 | `handler_gap_iff`、`handler_gap_excluded` |
| 第46条 | 单位的缺口成立可推出本次属于法定场合。携带者有无缺口仍取决于三项措施。用导听犬检验双方缺项、主体错配和犬的资格待核，分款定位。 | `operator_gap_implies_setting`、`hearing_dog_two_duties`、`dog_sources` |
