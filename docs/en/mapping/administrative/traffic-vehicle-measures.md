## When must a vehicle be detained, returned or scrapped?

Module `CnLaw.Semantics.Administrative.RoadTraffic.VehicleMeasures`, namespace `CnLaw.Semantics.RoadTraffic.VehicleMeasures`.

The third amendment to the [Road Traffic Safety Law of the People’s Republic of China](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_79dc72ea621f4a9b8adec327abf5d0e1.html) (`cn_04_044`) was [promulgated and took effect](https://www.mod.gov.cn/gfbw/qwfb/yw_214049/4884331_5.html) on 2021-04-29. The cited passages match the pinned mirror `lexifina/china-law@8cfb75cf/法律/道路交通安全法`. A search on 2026-12-19 found no new version adopted after 2026-08-28.

| Provision | Measures by public security traffic authorities and their limits | Proofs |
| --- | --- | --- |
| 92(3) | Either passenger or freight violation under the preceding paragraphs requires detention until the violation ends. If the violation is established but clearance is unknown, continued detention remains unresolved. | `load_hold_until_clearance` |
| 95(1) | On-road use with any required plate not displayed, inspection or insurance mark missing, or vehicle or driving licence not carried triggers detention and notice. After actual detention under this paragraph, supplying the corresponding documents or marks or completing replacement formalities requires prompt return. | `papers_hold_and_notice`, `traffic_papers_return` |
| 96(4) | After detention under this article, corresponding lawful proof or completion of replacement formalities suffices for prompt return. Where both articles apply, supplying Article 95 materials leaves Article 96 unresolved if lawful proof is uncertain and formalities have not been completed. | `traffic_lawful_proof_return`, `traffic_return_distinct_evidence` |
| 97 | Check installation and its legality separately for sirens and signal lamps. If only the siren is illegally installed, compulsory removal and confiscation cover only the siren. | `traffic_device_independence` |
| 98(1) | Failure by an owner or manager to obtain compulsory third-party liability insurance requires detention until compliant coverage is obtained. The model withholds judgment unless at least one capacity is established. | `traffic_insurance_role_pending`, `traffic_insurance_hold_ends` |
| 100(1), 100(3) | Driving an assembled vehicle or one meeting scrapping criteria on the road requires confiscation and compulsory scrapping. Selling a vehicle meeting those criteria independently triggers that disposition even without road use. Assembly alone does not satisfy the sale branch. | `traffic_road_scrap_grounds`, `traffic_sale_scrap_grounds`, `traffic_sale_without_road_use` |

Assess one vehicle and one ground at a time. Article 92 takes the violations under its first two paragraphs as externally assessed facts, without calculating fine bands. Article 95 checks display and carriage at discovery. Articles 95 and 96 take actual detention and subsequent compliance as separate facts. Only return is assessed under Article 96. Article 98 distinguishes initial noncoverage from later insurance.

The caller records contradictory evidence as unresolved. A proven alternative suffices, while a disproved necessary condition defeats that ground. Article 98 has a separate capacity check. Failure of one ground establishes neither immunity nor clearance for release. The model does not decide priority among measures, actual performance, a specific deadline for prompt return or fines. It makes no finding of a statutory defect or competing interpretations.
