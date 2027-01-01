# Methods of serving process on a foreign state: Foreign State Immunity Law Art. 17

[中文](../../../topics/constitutional/foreign-state-immunity-service-methods.md) · [Lean model](../../../../CnLaw/Semantics/Constitutional/Immunity/ServiceOfProcessMethods.lean) · [Mapping](../../mapping/constitutional/foreign-state-immunity-service-methods.md)

[Law of the PRC on Foreign State Immunity, Article 17(1)–(3)](https://www.fmprc.gov.cn/web./wjb_673085/zfxxgk_674865/zcfg/fl/202309/t20230901_11137076.shtml) (`cn_02_052`, adopted 2023-09-01, effective 2024-01-01). See also [Supreme People’s Court notice No. 39 of 2025, items 3–4](https://www.court.gov.cn/zixun/xiangqing/460071.html).

## Rule and limits

The model covers paragraphs 1–3 when a Chinese court serves a summons or another litigation document on a foreign state. The two ordinary methods have no order of priority. The method may be prescribed by a treaty between the two states or one to which both are parties. Another method must be accepted by the foreign state and not prohibited by Chinese law. Item 3 of the court notice excludes service by public announcement.

A rejected method or a single unsuccessful attempt does not establish that neither method can complete service. Only when both are unavailable may the court use a diplomatic note. The procedure check looks for submission up the judicial hierarchy to the Supreme People’s Court and dispatch by that court through the Ministry of Foreign Affairs to the foreign state’s foreign ministry.

For a verified diplomatic route the dispatch day is the deemed completion day. Supply an established day number. The function returns no date if the route is unavailable or unresolved, or the day is unknown. Consult the route status to distinguish these cases. Article 18 time limits and the treatment of certificates under Article 19 are separate questions.

Check translations on both routes. A relevant treaty controls the required language. Only in its absence does the foreign state’s official language govern. Uncertainty about the treaty cannot trigger that default. The checks do not decide all consequences of procedural defects. The notice to defend in paragraph 4 and the objection rule in paragraph 5 are outside this coverage.

## Examples and boundaries

- Neither ordinary route can complete service. The documents go up the judicial hierarchy and the Supreme People’s Court dispatches a note through the ministry to the designated recipient on day 32. The deemed completion day is 32.
- If the treaty route remains available, dispatch alone cannot establish the diplomatic route. No date is returned. If availability is unresolved, permission remains open.
- Both ordinary methods are unavailable but no note has been sent. Permission holds and there is no completion date yet.
- Without a relevant treaty an attached official-language translation suffices. A different translation alone cannot satisfy an applicable treaty requirement.

## Verification

`lake build CnLaw.Semantics.Constitutional.Immunity.ServiceOfProcessMethods`
