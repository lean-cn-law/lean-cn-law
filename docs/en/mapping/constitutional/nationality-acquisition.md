---

## Nationality Law · Birth acquisition, naturalization and restoration

The [PRC Nationality Law](https://xzfy.moj.gov.cn/c/2021-01-06/487584.shtml)
(`cn_02_005`, adopted and promulgated on 1980-09-10; effective on promulgation under Article 18).
The new module [Acquisition.lean](../../../../CnLaw/Semantics/Constitutional/Nationality/Acquisition.lean)
uses `CnLaw.Semantics.Nationality.Acquisition`.
Each query concerns one person at one time. Facts may be established, negated or undetermined; undetermined is not treated as negation.
Articles 9–12 and 14 on renunciation and bars remain in the existing `Nationality` namespace under `PublicOffice.Eligibility` and are not remodelled here.

| Provision | Test and limits | Theorems |
|---|---|---|
| Art. 4 | A person born in China with at least one Chinese-citizen parent has Chinese nationality under this article. | `art4_iff` |
| Art. 5 | Born abroad with at least one Chinese-citizen parent yields Chinese nationality, unless both “settled abroad” and “foreign nationality at birth” hold. Either conjunct alone does not exclude. Birth in China blocks this route while Art. 4 may still apply. | `art5_exclusion_iff`, `art5_iff`, `art5_settled_alone_not_exclusion`, `art5_foreign_alone_not_exclusion`, `place_of_birth_separates`, `art5_exclusion_blocks_abroad` |
| Art. 6 | Stateless or unknown-nationality parents settled in China, and birth in China, yield Chinese nationality under this article. | `art6_iff` |
| Art. 7 | A foreigner or stateless person willing to abide by the Constitution and laws, with any one of near-relative, settlement in China, or other good reason, may apply for naturalization. The three grounds are alternatives. | `naturalization_eligible_iff`, `naturalization_relative_route` |
| Art. 8 | Approval confers Chinese nationality and the duty not to retain foreign nationality. Without approval neither effect arises under this article. Article 3 (no dual nationality) supports the retention ban. | `art8_effects`, `art8_approval_boundary` |
| Art. 13 | A former Chinese national who is a foreigner and has a good reason may apply for restoration; approval restores nationality and bars retaining foreign nationality. Eligibility and approval are separate. | `restoration_eligible_iff`, `art13_effects` |

Synthesis: when both exclusion conjuncts hold, birth abroad with a Chinese parent still does not yield nationality under Art. 5 (`art5_exclusion_blocks_abroad`). A near-relative ground alone with willingness and foreign/stateless status satisfies Art. 7; unresolved approval leaves Art. 8 effects open (`naturalization_relative_route`).

**Review limits** “Settled abroad”, “foreign nationality at birth”, “near relative”, “other good reason”, “formerly Chinese” and Ministry of Public Security approval are external facts or decisions. The model does not decide how foreign law confers nationality, nor whether failing to surrender foreign documents constitutes retention. Article 3 is used only as systematic support for Arts. 8 and 13, not as a standalone enforcement procedure. Articles 3–8 and 13 were checked character-by-character against the [Ministry of Justice text](https://xzfy.moj.gov.cn/c/2021-01-06/487584.shtml). Article 7 item 3 reads “其他正当理由” there; the mirror `lexifina/china-law@8cfb75cf` and this repository’s `CnLawNational` corpus use “其它”. The quotation follows the official text and does not edit the generated corpus. Independent legal review remains pending.
