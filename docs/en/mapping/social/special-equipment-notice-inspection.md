## Notice, handover after acceptance and supervisory inspection of special equipment

See Articles 23–25 of the [Special Equipment Safety Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_ad5e293574484b48b45047ee0ede6099.html) and [Presidential Order No. 4](https://zjw.sh.gov.cn/cmsres/35/3522cd08e108431780041a9543d90a13/66f2f11fae651fe8d433494e6d5f2413.pdf). Check one item and process at a time. Distinguish proper notice and handover, filing and inspection gaps, and the bar on dispatch or delivery for use.

Module and theorem prefix `CnLaw.Semantics.Social.SpecialEquipment.ConstructionAndHandover`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 23 | For one contractor’s notice of installation, alteration or repair, check written form, timing before work starts, planned work and recipient. | `valid_notice_iff`, `valid_notice_excluded` |
| Art. 23 | Either a municipality directly under the central government or a city with districts can have the competent department. Oral or late notice fails. Uncertain competence stays open. Check the provision and edition. | `notice_recipient_and_form`, `notice_source` |
| Art. 24 | The limit of thirty days after acceptance includes the last day. An unknown count remains open. | `window_iff`, `window_excluded` |
| Art. 24 | For one handover by the contractor after completion and acceptance, check timely transfer of technical materials and documents to the user. | `proper_transfer_iff`, `proper_transfer_excluded` |
| Art. 24 | After receipt, check whether the user has put both materials and documents in the safety technical file for that equipment. | `filing_gap_iff`, `filing_gap_excluded` |
| Art. 24 | Test both sides of the deadline, sequence, missing documents and gaps in filing after receipt. Check both references. | `transfer_dates_and_filing`, `handover_sources` |
| Art. 25 | Check the two routes to mandatory supervisory inspection for a production unit. They cover specified manufacturing and the installation, alteration or major repair of listed equipment. | `needs_inspection_iff`, `needs_inspection_excluded`, `repair_and_manufacture` |
| Art. 25 | For a covered process, check supervisory inspection, the special equipment inspection body and compliance with safety technical specifications. | `inspection_gap_iff`, `inspection_gap_excluded` |
| Art. 25 | For a covered process, either missing or failed supervisory inspection bars factory dispatch or delivery for use. | `prohibited_step_iff`, `prohibited_step_excluded` |
| Art. 25 | A procedural gap alone does not prove a failed inspection. Test dispatch without inspection, unknown results and delivery for use. Check both references. | `procedure_and_result`, `inspection_sources` |
