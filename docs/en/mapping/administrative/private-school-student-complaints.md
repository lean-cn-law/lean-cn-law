---

## Learners’ rights and complaints in private schools

The [Private Education Promotion Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_7d481035209f42e39f2b0c0557f8b9b5.html), Articles 33 and 43, is read with the [commencement of its third amendment](https://www.12371.cn/2018/12/30/ARTI1546152267123348.shtml). A gap records a failure of duty. The right to complain concerns the chosen person and recipient.

Module and theorem prefix `CnLaw.Semantics.Administrative.PrivateEducation.StudentRightsAndComplaints`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 33(1) | Test the failure to protect rights where a private school infringes the rights of its own learner. | `rights_gap_iff`, `rights_gap_excluded` |
| Art. 33(2) | Check whether the school has established a student status management system and whether it meets national requirements. | `register_gap_iff`, `register_gap_excluded` |
| Art. 33(2) | Check a particular reward or sanction against national requirements. The system and the individual measure may yield different findings. | `measure_gap_iff`, `measure_gap_excluded`, `management_paths_diverge` |
| Art. 43 | Where a private school infringes a learner’s lawful rights and interests, the learner or a relative may complain to the education authority or another relevant department. | `complaint_right_iff`, `complaint_right_excluded`, `petition_condition_is_infringement` |
| Art. 43 | The relevant department must handle a complaint of this kind promptly upon receipt. Testing for delay does not require a prior finding on the merits. | `handling_gap_iff`, `handling_gap_excluded`, `handling_independent_of_merits` |
| Art. 33(2) and Art. 43 | A noncompliant sanction, unresolved merits and receipt of a complaint can coexist. | `sanction_and_pending_merits` |
| Art. 43 | A relative may have the right to complain before any complaint reaches the department. | `relative_can_complain_before_filing` |
| Arts. 33 and 43 | Pin all five excerpts to the provisions and edition of the Act. | `complaint_sources` |
