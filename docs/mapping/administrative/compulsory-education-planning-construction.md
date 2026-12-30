---

## 学校设置规划、建设与寄宿入学保障

[义务教育法](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202110/t20211029_575949.html)第 15 至 17 条，按 2018 年 12 月 29 日第二次修正、[同日施行](https://www.12371.cn/2018/12/30/ARTI1546152150414330.shtml)的文本核对。见[新建居民区案例](../../topics/administrative/compulsory-education-planning-construction.md)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.CompulsoryEducation.PlanningAndConstruction`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第15条 | 县级以上地方政府制定、调整学校设置规划，应考虑本区域居住的适龄儿童、少年的数量、分布等因素，遵守国家有关规定。 | `planning_gap_iff`、`planning_gap_excluded` |
| 第15条 | 只有人数资料时，分布因素仍待核。旧规划不能证明本次应作的调整已经完成。 | `plan_file_boundaries` |
| 第15条 | 新建居民区需要设校时，核实具体责任主体是否与居民区建设同步设校。规划合规仍可能漏掉同步建设。 | `concurrent_gap_iff`、`plan_does_not_prove_concurrency` |
| 第16条 | 学校建设须符合国家规定的办学标准、选址要求及建设标准，适应教育教学需要，确保学生和教职工安全。 | `construction_gap_iff`、`construction_gap_excluded` |
| 第16条 | 学生安全有保障时仍要核查教职工安全与选址。同步建设不能弥补项目不适应教育教学需要的缺口。 | `safety_and_location`、`in_step_but_unsuitable` |
| 第17条 | 县级政府按需要设置寄宿制学校。居民区需要设校，不能单独证明县域需要设置寄宿制学校。 | `boarding_gap_iff`、`distinct_needs` |
| 第17条 | 另核实居住分散的适龄儿童、少年入学接受义务教育是否有保障。寄宿学校已设置仍可能存在保障缺口。 | `access_gap_iff`、`boarding_not_access` |
| 第15条 | 核准设置规划、同步建设、学校建设和寄宿保障的条款及版本。 | `school_works_sources` |
