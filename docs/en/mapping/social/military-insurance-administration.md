## Military insurance administration and individual entitlement records

Read [the Military Insurance Law](https://www.nhsa.gov.cn/art/2012/4/27/art_104_6421.html) alongside the [promulgated text](https://jjjcz.mee.gov.cn/djfg/gjflfg/fl/201204/t20120401_444444.html). In Articles 38 and 39, military finance departments are those of military logistics or joint logistics authorities. Local agencies administer social insurance. Each gap concerns only the stated duty.

Module and theorem prefix `CnLaw.Semantics.Social.MilitaryInsurance.Administration`.

| Provision | Legal test | Theorems |
| --- | --- | --- |
| Art. 38(1) | Both military finance departments and local agencies must establish and maintain sound procedures for administering military insurance. | `system_gap_iff`, `system_gap_excluded` |
| Art. 38(2) | Military finance departments must pay military insurance benefits on time and in full when due. | `payment_gap_iff`, `payment_gap_excluded` |
| Art. 38(2) | Late payment and underpayment each show a gap. Distinguish a payment that is not yet due from one whose amount is uncertain. | `late_or_short` |
| Art. 38(3) | Military finance departments and local agencies must promptly complete their respective steps to transfer and continue military and social insurance coverage. | `transfer_gap_iff`, `transfer_gap_excluded` |
| Art. 38(3) | A local agency may lack sound procedures or delay its transfer step. Paragraph 2 assigns payment to a different actor. | `local_agency_can_miss_transfer` |
| Art. 39(1) | Check service members and their accompanying spouses without employment as two routes. Paragraph 2 covers the same groups. | `covered_person_iff`, `covered_person_excluded` |
| Art. 39(1) | The spouse route requires both accompanying the service member and being without employment. Neither condition limits the service member route. | `spouse_needs_both_conditions` |
| Art. 39(1) | Military finance departments must keep files and timely, complete and accurate records of personal contributions, state subsidies, benefits received and other entitlements. | `entry_gap_iff`, `entry_gap_excluded` |
| Art. 39(1) | Military finance departments must also deliver individual entitlement statements to the persons concerned at regular intervals. | `delivery_gap_iff`, `delivery_gap_excluded` |
| Art. 39(1) | Even a sound file and accurate records can coexist with late or misdirected delivery. An omitted subsidy differs from uncertainty about accuracy. | `accurate_file_and_missing_statement` |
| Art. 39(2) | Military finance departments and local agencies both owe covered persons services such as advice on military and social insurance. | `advice_gap_iff`, `advice_gap_excluded` |
| Art. 39(2) | A local agency may fail to provide advice it owes. Paragraph 1 assigns delivery of statements to military finance departments. | `local_advice_without_delivery_duty` |
| Art. 38(1) | Verify the law, edition, article and paragraph for the five passages in Articles 38 and 39. | `administration_sources` |
