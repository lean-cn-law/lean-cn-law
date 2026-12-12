# Judicial references for 24 priority candidates

[中文](../judicial-triage.md) · [Scan report](../../reports/judicial_links.md) · [Candidate records](../../reports/national_300_semantic_audit/survived_candidates.jsonl)

AI first reading for triage. Each row selects article-level matches from `direct` in mirror `8cfb75cfc5f3`. The numbers after the ID are zero-based offsets in [citations.jsonl](../../results/judicial_links/citations.jsonl). Check the edition, scope and full text before deciding whether the issue remains. Replace the ID below to retrieve the source links.

```sh
python scripts/judicial_links.py --candidate c0892530751c
```

| Candidate / offsets | Interpretation and focus | Question for review |
|---|---|---|
| `255d19a53712` <br> 477 | Criminal compensation Art. 7 cites criminal procedure Arts. 15 and 173(2) and distinguishes imprisonment after wrongful conviction. | Which edition identifies the grounds in State Compensation Art. 19(3)? Which days fall within the exception? |
| `b6eddccdca4c` <br> 5206 | Company transition Art. 5(4) cites related parties in Art. 265(4). | Under item 2, does exactly 50% ownership with substantial voting influence qualify as control? |
| `6fc6e93306fe` <br> 2085, 2608 | Trade unions Art. 6 and Labor disputes I Art. 41 address dismissal for union activity and invalid contracts. | For Art. 47 severance alone, what happens to service beyond 12 years one yuan above the triple-wage threshold? |
| `42227cad1e53` <br> 41, 5373 | Prosecution rules Art. 311 covers extensions. Criminal procedure interpretation Art. 219(7) covers acceptance despite unknown identity. | How is detention counted before identification, and when must continued detention be reviewed? |
| `65103d053b8a` <br> 42, 47 | Prosecution rules Arts. 350 and 391 address jurisdiction changes and renewed review. Nearby [Arts. 346 and 348](https://www.spp.gov.cn/spp/xwfbh/wsfbh/201912/t20191230_451490.shtml) distinguish a restart upon resubmission after a return for further investigation from the procuratorate’s own investigation within the review period. | With unchanged jurisdiction, does Art. 348 preclude restarting the clock solely for the procuratorate’s own investigation? How does a return for further investigation differ? |
| `9d9183316d87` <br> 6707 | Maritime procedure Art. 60 extends Art. 86 to ship surveys and valuations outside collisions. | Can either class of case rely on a qualified but unauthorized surveyor? |
| `91e1c5028ad1` <br> 669, 670, 674 | Tax crimes Arts. 14 and 16 set thresholds for forging or selling forged VAT invoices and purchasing them. | For identical counts, tax amounts and penalty histories, do both offenses qualify in the sentencing bands compared? |
| `4269737f1665` <br> 2028 | State compensation supervision Art. 1 addresses review of effective decisions. | What procedure can compel a decision when the committee is overdue and has issued none? |
| `0e2d72cafb75` <br> 1581, 1582 | Pending bankruptcy cases Art. 13 distinguishes existing complaints from reconsideration. | For an absent creditor, do the 15 days run from announcement or notice? Does the transition matter? |
| `5c3c72a129e1` <br> 1568 | Pending bankruptcy cases Art. 1(4) covers debtor applications for composition under Art. 95. | Can composition proceed during reorganization? Which order would lift the stay on enforcement of security? |
| `7530a1da3564` <br> 6637 | Property I Art. 3 addresses title litigation after an objection registration lapses. A separate departmental rule, [Real Estate Registration Implementing Rules, 2024 revision, Art. 83(2)](https://www.jiangmen.gov.cn/jmzrj/gkmlpt/content/3/3170/post_3170135.html), lists an arbitration commission’s acceptance notice among documents to submit within 15 days. | Distinguish filing for arbitration, acceptance and submitting evidence. How does this registration rule interact with the litigation requirement in Civil Code Art. 220? |
| `8aec866968cd` <br> 6634 | Security Art. 66 applies Art. 768 by analogy to competing factoring, pledge and assignment claims. | For proportional allocation, do both financing and service fees count for the same factor? |
| `b250192e1269` <br> 6509, 6510 | Marriage and family I Art. 64 looks to Art. 1079(3), items 1–3, among other grounds for serious fault. | How do Arts. 1079(4) and 1081 interact for a service member declared missing with no other evidence of fault? |
| `c0892530751c` <br> 3904, 3885, 3886 | Bills disputes Art. 18 excludes recourse against the drawer from forfeiture under Arts. 40(2) and 65. Arts. 4–5 address sequence. | For other prior parties, does Art. 61 allow recourse after late presentment for acceptance if the drawee absconds? Does timing matter? |
| `0699c3364e88` <br> 6719 | Maritime procedure Art. 85 identifies eligible guarantee issuers under Art. 108. | Which dates bound interest on the limitation fund guarantee? Does it overlap interest already in the fund? |
| `d859e68d4739` <br> 5195 | Company transition Art. 4(3) concerns buyback claims after a dissenting vote in a joint-stock company. | Without dividends or a resolution, how do Art. 161’s dissent and deadline requirements operate? |
| `317e381f59d2` <br> 5285, 5287 | Company IV Arts. 2 and 4 address shareholder standing and minor procedural defects. | Which special rules give members or interested parties standing to challenge resolutions of associations or public institutions? |
| `1300da42a1e1` <br> 6466 | General contract provisions Art. 56 borrows Art. 560 for set-off priority. | For performance distinct from set-off, how is an undesignated partial payment allocated if no debt is due? |
| `55a1044253f2` <br> 6634 | Security Art. 66 extends Art. 768 priority to competing rights of different types. | Can sequence numbers break simultaneous registration or notification ties? How are unresolved ties allocated? |
| `6ea6be239030` <br> 6731 | Maritime transition Art. 7 covers pre-commencement breaches with rights exercised after commencement. | If the insurer only raises the premium, does the Art. 261 exclusion period apply, and when does it end? |
| `876bdf352b7c` <br> 1413, 1414 | Unlawful occupation of cultivated land Art. 5 distinguishes plan-compliant uses and remediable violations. | Which rule governs noncompliant construction on already nonagricultural land? Can it be rectified first? |
| `7441d5620d67` <br> 721, 722 | Drug safety crimes Art. 19 distinguishes findings based on packaging and other evidence from testing. | For a labeling case, can that finding meet Art. 121’s test-result requirement in an administrative penalty decision? |
| `5630da78d752` <br> 66, 69 | Prosecution rules Arts. 555–556 cover same-level receipt and review deadlines. | For cases originating outside the procuratorate, can a higher procuratorate independently review the same-level response? |
| `bfccd5746243` <br> 5385 | Criminal procedure interpretation Art. 377 prescribes ordinary retrial procedure after remand from expedited proceedings. | Separately, does Art. 236 bar a second remand when the private prosecutor alone appeals again after retrial? |

For the drawer exception, see the [court text](https://cicc.court.gov.cn/html/1/218/62/84/12842.html) and the [bill settlement mapping](mapping/civil-commercial/bill-settlement.md).
