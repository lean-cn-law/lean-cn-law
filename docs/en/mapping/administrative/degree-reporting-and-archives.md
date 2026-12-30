---

## Award records and archives under Articles 29 and 30 of the Academic Degrees Law

The [Academic Degrees Law](https://hudong.moe.gov.cn/jyb_sjzl/sjzl_zcfg/zcfg_jyfl/202404/t20240426_1127804.html) was adopted on 26 April 2024 and [took effect on 1 January 2025](https://www.moe.gov.cn/jyb_xwfb/s6052/moe_838/202404/t20240426_1127760.html). A gap concerns the duty under review and does not determine the validity of the degree.

Module and theorem prefix `CnLaw.Semantics.Administrative.Degree.ReportingAndArchives`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 29 | On the degree evaluation committee’s award resolution, the granting unit must publish the list of recipients, issue certificates and report the awards to the provincial degree committee. Any missing step leaves a gap. | `award_gap_iff`, `award_gap_excluded` |
| Art. 29 | A certificate cannot remedy a failure to report. Uncertain evidence of the resolution or report can leave the gap unresolved. | `award_evidence` |
| Art. 29 | The provincial committee submits award information from its jurisdiction to the Academic Degrees Committee of the State Council for the record. Submission to the province leaves this second step to be checked. | `filing_gap_iff`, `two_reporting_steps` |
| Art. 30(1) | The granting unit must retain application materials and applicable theses, practical outputs and other records. Check both scope and actual retention for each item. | `archive_gap_iff`, `archive_gap_excluded` |
| Art. 30(1) | For an application based on practical work alone, a thesis outside the retention requirement differs from one whose status is unknown. | `practice_record_only` |
| Art. 30(1) | When deposit is due, a doctoral thesis must go to both the National Library of China and the relevant specialist libraries. Either missing destination establishes a gap. | `deposit_gap_iff`, `deposit_gap_excluded` |
| Art. 30(1) | Retention cannot replace deposit. Distinguish delivery to just one destination, a work other than a doctoral thesis and uncertainty over whether deposit is currently due. | `custody_and_deposit` |
| Art. 30(2) | A classified thesis, practical output or award process requires enhanced safeguards under secrecy laws, administrative regulations and applicable state rules. | `secrecy_gap_iff`, `secrecy_gap_excluded` |
| Art. 30(2) | A classified award process alone calls for checks on both safeguards and conformity. Uncertain classification can leave the issue open. | `process_alone_classified` |
| Arts. 29 and 30 | Check the edition and provision references for all five passages. | `degree_record_sources` |
