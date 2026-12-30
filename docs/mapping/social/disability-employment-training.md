## 残疾人就业服务与所在单位的岗位技术培训

依[残疾人保障法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_e9c44b3164b84489b5c315e27753dc24.html)和[主席令第十六号](https://www.12371.cn/2018/10/26/ARTI1540564763120540.shtml)核对第37、39条。第37条第2款的机构简称残联就业服务机构。另参[残疾人就业条例](https://mzj.gz.gov.cn/gk/mzXingZhengFaGuiKu/content/post_10818850.html)第14、22条。

模块和定理前缀为 `CnLaw.Semantics.Social.DisabilityRehabSecurity.ServicesAndTraining`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第37条第1款 | 政府有关部门设立的公共就业服务机构未为残疾人提供应提供的就业服务，或提供时收费，均有缺口。 | `public_gap_iff`、`public_gap_excluded` |
| 第37条第1款 | 是否收费待核和已经收费分开。只承诺免费、没有提供服务，仍有缺口。 | `public_fee_and_missing_service` |
| 第37条第2款 | 残联就业服务机构应组织开展免费的职业指导、职业介绍和职业培训，逐项核查。 | `program_gap_iff`、`program_gap_excluded` |
| 第37条第2款 | 对残疾人就业和用人单位招用残疾人两方面都要提供服务和帮助。 | `support_gap_iff`、`support_gap_excluded` |
| 第37条第2款 | 三项都免费仍须核实招用方面的帮助，职业介绍是否免费待核也不能推定收费。 | `recruitment_support_checked_separately` |
| 第39条 | 残疾职工所在单位应对该职工进行岗位技术培训，单独核实有无培训。 | `workplace_gap_iff`、`workplace_gap_excluded` |
| 第39条 | 培训应指向提高劳动技能和技术水平，分别核对这两项目标。 | `training_aims_iff`、`training_aims_excluded` |
| 第39条 | 先核实是否本单位残疾职工。有岗位培训记录，仍须核实两项目标。 | `training_scope_and_aims` |
| 第39条 | 即使第37条第2款三项免费工作均已落实，第39条的岗位培训仍可能缺失、待核或已提供。 | `free_training_does_not_settle_workplace_duty` |
| 第37条第1款 | 核对第37条两款和第39条的法律、版别、条号与款次。 | `training_sources` |
