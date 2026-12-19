## Trading venues and duties in centralized securities trading

The [Securities Law of the People’s Republic of China](https://www.csrc.gov.cn/jilin/c105398/c1268060/1268060/files/%E4%B8%AD%E5%8D%8E%E4%BA%BA%E6%B0%91%E5%85%B1%E5%92%8C%E5%9B%BD%E8%AF%81%E5%88%B8%E6%B3%95%282019%E4%BF%AE%E8%AE%A2%29.pdf#page=21) (`cn_03_013`) was revised and promulgated on 2019-12-28 and took effect on 2020-03-01. The [CSRC database](https://neris.csrc.gov.cn/falvfagui/rdqsHeader/mainbody?navbarId=1&secFutrsLawId=0fc431a2a10b47909beef058f6ac3335) lists it as effective. The passages checked against the CSRC text match the pinned mirror `lexifina/china-law@8cfb75cf/法律/证券法`.

Module `CnLaw.Semantics.CivilCommercial.TradingVenues.ExchangeTrading`, namespace `CnLaw.Semantics.TradingVenues.ExchangeTrading`.

Check the venue’s function first, then each participant’s conduct. Each row concerns one matter and assumes the indicated actor. Supply unknowns for the entire row if the actor is outside scope or the records conflict or cannot be attributed. Otherwise assess each fact as established, negated or unknown. A known failure of a necessary condition settles the combined test even if another fact remains unknown.

| Article | Scope and boundary | Proof |
| --- | --- | --- |
| 97 | An exchange qualifies to create market tiers. Another national venue needs State Council approval. Unknown approval for that venue or an unclassified or unmatched venue leaves the answer open. | `exchange_tier_approval` |
| 98 | A regional equity market must be established under State Council rules. Either issuance or transfer of privately offered securities falls within the stated service scope. | `exchange_regionalScope_criteria` |
| 106 | The investor needs an agreement, a real-name account and an instruction to trade with the same broker. A missing element defeats the combined test. | `exchange_mandate_criteria` |
| 107 §1 | An omission requires account opening by the broker without the prescribed identity check. Accurate information alone cannot establish verification. | `exchange_identityOmission_criteria` |
| 107 §2 | The bar applies when the broker provides the investor’s account for another’s use. No completed trade is required. | `exchange_accountDiversion_criteria` |
| 107 §3 | This breach requires a trade by the investor using an account that was not opened in a real name. | `exchange_tradingAccountBreach_criteria` |
| 106, 107 | Even with all mandate conditions met, verification at opening and actual use of a real-name account independently determine the two breaches. | `exchange_mandate_independence` |
| 108 | An on-exchange order requires an investor instruction and a filing under trading rules. An instruction alone cannot establish compliance. | `exchange_orderSubmission_criteria` |
| 108 | Given an execution, the clearing and registration institution must clear and settle both securities and funds with the broker under the rules and register transfers for its customers. Missing cash settlement alone defeats the test. | `exchange_settlementPerformance_criteria` |
| 106, 108 | With a real-name account and an instruction, the agreement and compliant filing independently determine the two stages. | `exchange_instruction_stages` |
| 109 §1 | The exchange must publish live quotes in real time, prepare a sheet by trading day and publish that sheet. All three are necessary. | `exchange_marketDisclosure_criteria` |
| 109 §2 | Planned publication of real-time quotes without exchange permission triggers the bar. Unknown permission leaves the bar unresolved for a planned release. | `exchange_quoteBar_criteria` |
| 109 §1–2 | Even after full exchange disclosure, a third party planning to publish live quotes still needs a separate permission check. | `exchange_redistribution_permission` |

Article 97 covers only eligible venues and Article 98 only the service scope. Tiering factors and instruction channels are open lists. Article 108 leaves the broker’s specific settlement responsibilities outside this test. Article 109 omits safeguards for fair trading and rights in quote data. Failure to trigger a bar gives no general permission. The models decide neither sanctions nor transaction validity.
