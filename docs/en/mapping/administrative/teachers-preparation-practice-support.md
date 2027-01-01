---

## Teacher preparation, training, scholarships and fieldwork support

Articles 18 and 20 of the [Teachers Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/tnull_1314.html) follow the [amendment effective on 27 August 2009](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/200908/t20090801_444401.html). See the [enterprise survey case](../../topics/administrative/teachers-preparation-practice-support.md).

Module and theorem prefix `CnLaw.Semantics.Administrative.Teachers.TeacherPreparationAndPractice`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 18(1) | Governments at all levels and the relevant departments must provide sound teacher education and take measures to encourage outstanding young people to attend teacher training schools at all levels. Check the purpose of the measures. | `public_gap_iff`, `encouragement_target` |
| Art. 18(1) | Schools for the continuing education of teachers at all levels must undertake the training of primary and secondary school teachers. | `further_gap_iff` |
| Art. 18(2) | Schools other than teacher training schools must undertake both initial preparation and training of primary and secondary school teachers. Training alone leaves a gap if preparation was omitted. Unverified preparation remains unresolved. | `general_gap_iff`, `training_without_preparation` |
| Art. 18(3) | Students at teacher training schools at all levels are entitled to a scholarship for their field of study. Verify enrollment at that school. | `scholarship_right_iff`, `same_school` |
| Art. 20 | State organs, enterprises, public institutions and other social organizations are each covered by this duty. | `host_scope_iff` |
| Art. 20 | For a teacher’s social survey or practical activity in the community, the entity must both facilitate the activity and provide assistance. | `practice_gap_iff`, `practice_gap_excluded` |
| Art. 20 | An enterprise may facilitate a survey while assistance remains unresolved. Social organizations must also facilitate teachers’ practical activities in the community. | `survey_at_enterprise`, `social_practice_boundaries` |
| Arts. 18(1)–(3) and 20(1) | Pin the provisions and edition on teacher preparation, training, scholarships and assistance with practical activities. | `preparation_practice_sources` |
