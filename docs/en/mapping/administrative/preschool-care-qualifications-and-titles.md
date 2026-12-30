---

## Kindergarten staff qualifications and professional title assessment

Articles 39 and 40 of the [Preschool Education Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2025/art_f87d2d6e02044a51a8298ef377cbe81b.html) were adopted on 8 November 2024. [Article 85](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202411/t20241108_1161363.html) provides for entry into force on 1 June 2025. See the [training records](../../topics/administrative/preschool-care-qualifications-and-titles.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.Preschool.CareQualificationsAndTitles`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 39(1) | A childcare worker needs the state-prescribed education and vocational training in childcare. A confirmed omission of either is a gap for this post. | `childcare_gap_iff` |
| Art. 39(2) | Physicians, nurses and health aides are named healthcare staff. The physicians and nurses in the title provision are within this list. The list does not set staffing numbers. | `listed_post_iff`, `clinical_subset` |
| Art. 39(2) | Physicians and nurses must hold the credential to practise in their respective roles. A nursing credential cannot replace a physician’s credential or vice versa. | `license_gap_iff`, `license_gap_excluded`, `cannot_swap_licenses` |
| Art. 39(2) | A health aide needs the prescribed education and training in professional healthcare knowledge. Vocational training in childcare alone does not establish that training. | `aide_gap_iff`, `different_training` |
| Art. 39(3) | Check other staff against the applicable rules. If those rules or compliance are unresolved, preserve the uncertainty. | `referral_gap_iff` |
| Art. 40(1) | Kindergarten teaching posts or professional titles are classified as junior, intermediate or senior. This classification does not decide promotion. | `teacher_grade_iff` |
| Art. 40(2) | Standards for assessing kindergarten teachers’ professional titles must reflect the professional characteristics and requirements of preschool education. | `standard_gap_iff` |
| Art. 40(3) | Kindergarten physicians and nurses enter the health professional title series. Health aide status alone does not bring a person within this paragraph. | `clinical_scope_iff`, `aide_outside_clinical` |
| Art. 40(3) | For a title assessment, check the health professional series and the respective duties of the human resources and social security authorities and the health authorities in organizing the assessment. A practice credential cannot replace assessment. | `review_gap_iff`, `review_not_licensure` |
| Art. 39(1) | Pin the edition, paragraphs on qualifications and titles, and the cross-reference to the healthcare staff provision. | `care_sources` |
