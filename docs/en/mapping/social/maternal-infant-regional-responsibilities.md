---

## Local administration and maternal and infant health services

Under the [Maternal and Infant Health Care Law](https://wsjk.ln.gov.cn/wsjk/zfxxgk/fdzdgknr/lzyj/fl/2025102214523931942/index.shtml) and its [amendment](https://kjs.mof.gov.cn/gongzuodongtai/201711/t20171106_2744313.htm), distinguish government measures, administration, special assignments and service gaps. See Articles 34 and 44 of the [implementing measures](https://www.jiangyin.gov.cn/doc/2025/06/25/1369741.shtml) for context.

Module and theorem prefix `CnLaw.Semantics.Social.MaternalInfantHealth.RegionalResponsibilities`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 28 | Governments at all levels must take measures to strengthen maternal and infant health care, improve services and promote development. | `general_gap_iff`, `general_gap_excluded` |
| Art. 28 | For locally prevalent diseases caused by environmental factors that seriously endanger mothers and infants, assess active prevention and control separately. | `prevention_gap_iff`, `prevention_gap_excluded`, `measures_and_prevention_differ` |
| Art. 29 | Local health authorities at or above county level administer maternal and infant health work within their jurisdictions. | `administration_iff`, `administration_excluded` |
| Art. 29 | The level restriction on local health authorities differs from the duty of governments at all levels to take measures. Check the territorial boundary too. | `levels_and_borders` |
| Art. 30 | A health care institution designated by the provincial health authority has specific duties within that region. | `special_duty_iff`, `special_duty_excluded` |
| Art. 30 | Both monitoring and technical guidance are required. Monitoring alone can leave a gap. | `technical_gap_iff`, `technical_gap_excluded`, `monitoring_alone_insufficient` |
| Art. 31 | Under rules of the State Council’s health department, institutions must undertake care within their remit, set standards, improve medical skills, facilitate access and provide proper services. | `service_gap_iff`, `service_gap_excluded` |
| Art. 31 | An institution without provincial designation may still fail to facilitate access within its remit. | `service_without_designation` |
| Art. 28 | Check the statute, edition, article and paragraph for all four excerpts from Articles 28 to 31. | `responsibility_sources` |
