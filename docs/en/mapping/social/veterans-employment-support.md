## Employment and business support for veterans

Under the [Veterans Protection Law](https://dva.hlj.gov.cn/dva/c111632/202412/c00_31794448.shtml), Articles 38 to 41 address policy, public duties and individual conditions. See Article 85 of the [regulations on veteran resettlement](https://www.mee.gov.cn/zcwj/gwywj/202408/t20240802_1083259.shtml) for the limits of the benefits inquiry.

Module and theorem prefix `CnLaw.Semantics.Social.VeteransProtection.EmploymentSupport`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 38 | Check government promotion, market guidance and social support, together with encouragement and assistance, across the policy for veterans’ employment and entrepreneurship. | `policy_mix_iff`, `policy_mix_excluded` |
| Art. 39(1) | A people’s government at any level falls short if it fails to strengthen either guidance or services for veterans’ employment and entrepreneurship. | `government_gap_iff`, `government_gap_excluded` |
| Art. 39(2) | Local veterans affairs departments at or above county level must strengthen outreach, organization and coordination, and work with relevant departments on job referrals and career guidance through dedicated job fairs or other suitable means. | `department_gap_iff`, `department_gap_excluded` |
| Art. 39(2) | Another suitable format can replace a dedicated fair. Cooperation with relevant departments and career guidance still matter. | `other_form_without_fair` |
| Art. 39(2) | The county threshold in paragraph 2 does not limit the government duty in paragraph 1. | `levels_not_interchangeable` |
| Art. 40 | Disabled veterans with a qualifying rating history, ability to work and willingness to seek employment have priority under state employment preferences for persons with disabilities. | `policy_priority_iff`, `policy_priority_excluded` |
| Art. 40 | A supplementary rating after discharge leaves ability and willingness to work to be checked separately. | `supplemental_rating_still_needs_intent` |
| Art. 41(1) | A public human resources service agency falls short if it omits a covered service such as job placement or start-up guidance for veterans, or charges for it. | `free_gap_iff`, `free_gap_excluded` |
| Art. 41(2) | The state encourages commercial human resources service agencies and social organizations to provide free or discounted services to veterans seeking jobs or starting businesses. | `encouraged_offer_iff`, `encouraged_offer_excluded` |
| Art. 41(2) | A discounted fee can fall within the encouragement in paragraph 2 but fails the free-service test in paragraph 1. | `discount_is_not_free` |
| Art. 41(3) | Veterans unable to find work promptly must first register as job seekers with the human resources and social security department and meet the applicable requirements for unemployment insurance benefits under this paragraph. | `insurance_route_iff`, `insurance_route_excluded` |
| Art. 41(3) | Job-seeker registration alone cannot establish eligibility. Unknown and unmet requirements have different effects. | `registration_alone_insufficient` |
| Art. 38 | Check the statute, edition, article and paragraph of all seven passages from Articles 38 to 41. | `employment_measure_sources` |
