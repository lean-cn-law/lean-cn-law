---

## 幼儿园任教与园长任职

依据[学前教育法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html)第 37、38 条，2024 年 11 月 8 日通过，[2025 年 6 月 1 日施行](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html)。

模块和定理前缀为 `CnLaw.Semantics.Administrative.Preschool.TeachingAndPrincipalQualifications`。

| 条文 | 法律判断 | 定理 |
| --- | --- | --- |
| 第37条 | 核对同一次学前教育专业培训的组织机关、级别、专业性质和合格结论。 | `course_requirements` |
| 第37条 | 持其他教师资格，还须至少一次培训符合全部条件。不同培训的证据不能拼接。 | `training_tests`、`no_splicing` |
| 第37条 | 幼儿园教师资格与其他教师资格加规定培训合格构成两条任教路径。 | `teaching_alternatives` |
| 第37条关联第38条 | 具备第三十八条第二款所列园长条件，可推出有本条任教依据。 | `principal_implies_teaching` |
| 第38条第1款 | 举办者或决策机构依法任命或聘任。报县级人民政府教育行政部门备案另查。 | `appointment_test`、`filing_separate` |
| 第38条第2款 | 幼儿园教师或幼儿园管理工作经历满五年即可达到年限，未满五年不达标，年数缺失须保留待核。 | `five_years`、`service_boundaries` |
| 第38条第2款 | 一份符合条件的经历即可确认，排除须调查完备且逐份排除。 | `experience_witness`、`experience_excluded` |
| 第38条第2款 | 同时核对第三十七条转引的教师资格、大学专科以上学历和工作经历。 | `principal_test` |
| 第38条第2款 | 其他教师资格加培训合格能否满足转引另核。任教有依据不能直接推出满足园长条件。 | `reference_boundary` |
| 第38条第3款 | 国家推行园长职级制。个人义务另查是否参加规定机关组织的园长岗位培训。 | `post_course`、`post_training` |
| 第38条关联第37条 | 核对版本、款次和园长资格所关联的两处任教依据。 | `staff_sources` |
