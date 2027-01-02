## Does a backup route establish zero loss when a network denies access?

A backup route may entail switching costs. Check the contracts, substitute transport invoices, original costs and causation. **Verified zero, an unknown amount and an evidenced range** can give different answers for the same proposed fine.

[Community item 6](https://github.com/lean-cn-law/lean-cn-law/issues/447#issuecomment-7831674844) proposes a minimum value of RMB 500,000 for the ceiling. The [earlier case search](https://github.com/lean-cn-law/lean-cn-law/pull/2304) already found the oil and gas rule and a notice covering seven grid violations. [Practice record 393](https://github.com/lean-cn-law/lean-cn-law/blob/f6f488f1d3e5323e8b32ae7dc947ad24d0f7c513/reports/practice-review/verdicts-726/verdicts.jsonl?plain=1#L393) distinguishes unquantified loss from zero. This note checks the new grid rules, two types of pipeline duties, three regulatory reports and the effect of the proposal on positive losses.

### How much loss would support a fine of RMB 100,000?

The [Energy Law](https://www.nea.gov.cn/2024-11/09/c_1310787187.htm) took effect on 1 January 2025. Article 43(2) covers fair access, transmission services and disclosure. Article 71 concerns a network operator's failure to provide fair and non-discriminatory access and transmission services to eligible businesses. Check the parties, eligibility, breach, the competent authority's correction order and warning or public criticism. Establish refusal to correct that specific breach separately. Serious cases also involve discipline for responsible personnel.

Assume the grounds for a fine under article 71 are established and set mitigation and exemptions aside. Let `L` be the relevant business's economic loss and `F` a single positive fine. In integer fen, `F ≤ 2L` is equivalent to `L ≥ ⌈F/2⌉`. A fine of RMB 100,000.01 requires loss of at least RMB 50,000.01. For RMB 100,000 the following distinctions matter.

| Evidence of loss (RMB) | Twice the loss (RMB) | Does 100,000 fit? |
| --- | --- | --- |
| Verified zero | 0 | No |
| Unquantified | Unknown | Open |
| 0 to 49,999.99 | At most 99,999.98 | No at every value |
| 49,999.99 to 50,000 | 99,999.98 to 100,000 | The endpoints disagree |
| 50,000 to 50,000.01 | At least 100,000 | Yes at every value |

The bounds must have evidentiary support. Even a sufficient lower bound answers only a numerical question. Article 40 of the [Administrative Penalty Law](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/tzsbs/art/2023/art_3712fbfaaed942b3b6b66f14d5288723.html) requires the facts to be established and precludes punishment on unclear facts or insufficient evidence. Articles 32–34 address mitigation, exemption and discretion. An unknown amount cannot be resolved by entering zero in the natural-number field of the [original calculation](../../../../CnLaw/Findings/NationalAudit/Ecological.lean#L134-L143).

### Which oil or gas network duty is involved?

[NDRC Order 33](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202510/t20251015_1400985.html) took effect on 1 November 2025. Read [article 30](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202510/P020251015322131024643.pdf#page=7) and [articles 31 and 32](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202510/P020251015322131024643.pdf#page=8) separately. The table assumes the relevant violation, an order to correct and refusal to comply.

| Party and duty | Fine on refusal | First checks |
| --- | --- | --- |
| Operator, fair access under article 30 | Up to twice the economic loss of the relevant business | Energy authority at provincial level or above. Item 1 concerns registration by eligible users and item 2 concerns applications by registered users. Item 6 also requires loss to a user from unjustified delay, interruption or cancellation of contract performance. |
| Operator, disclosure and reporting under article 31 | RMB 100,000–200,000 | Energy authority at county level or above. Check capacity, operations and regulatory filings. The amount does not depend on another party's loss. |
| User conduct under article 32 | Up to RMB 100,000 | Energy authority at provincial level or above. Check the listed acts such as supplying false documents or breaching confidentiality. |

For item 6 check loss to the user when establishing the conduct itself. Then check the economic loss amount used for the fine. An interruption alone cannot establish that item. Items 1 and 2 do not contain the same wording.

[Chongqing implementing rules, articles 33–35](https://fzggw.cq.gov.cn/zwgk/zfxxgkml/zcwj/xzgfxwj/snyjxzgfxwj/202604/t20260428_15641361.html), took effect on issuance on 27 April 2026. The municipal energy bureau handles rows one and three. Row two also lists district and county energy authorities. Check the issuer and scope of the order. The repository's [information duties](../../../../CnLaw/Semantics/Ecology/Energy/Disclosure.lean#L62-L74) and [fine on refusal](../../../../CnLaw/Semantics/Ecology/Energy/Disclosure.lean#L183-L203) concern Energy Law article 72. A refusal to remedy non-disclosure cannot by itself establish refusal to remedy a denial of access by the same operator.

### Why do two ranges appear in grid cases?

[Order 52](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202612/t20261204_1409265.html) took effect on 1 January 2027. [Article 2](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202612/P020261204560997436157.pdf#page=1) and [article 32](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202612/P020261204560997436157.pdf#page=10) distinguish generation connections, grid interconnection and matters governed by other national rules. [Articles 29 and 30](https://www.ndrc.gov.cn/xxgk/zcfb/fzggwl/202612/P020261204560997436157.pdf#page=9) separate access issues such as unjustified delay or extra conditions from failure to disclose or report information. Both refer to responsibilities under the Energy Law, the Electricity Regulation Ordinance and other provisions for penalties on refusal. See also the [National Energy Administration's explanation](https://www.ndrc.gov.cn/xxgk/jd/jd/202612/t20261204_1410407.html).

Under the [Electricity Regulation Ordinance](https://www.nea.gov.cn/2017-11/02/c_136723017.htm), article 31 item 3 covers failure to open a grid fairly as required, with RMB 100,000–1,000,000 on refusal to correct. Article 34 item 3 separately concerns failure to disclose as required, with RMB 50,000–500,000 on refusal. Check reporting and disclosure separately. The following comparison concerns **access** alone and assumes the predicates of each provision separately.

| Economic loss `L` (RMB) | Positive amounts common to Energy Law article 71 and ordinance article 31 (RMB) |
| --- | --- |
| Below 50,000 | None |
| Exactly 50,000 | 100,000 only |
| Above 50,000 and below 500,000 | 100,000 to `2L` |
| At least 500,000 | 100,000 to 1,000,000 |

At RMB 500,000 in loss the ceilings coincide but the lower ends differ. Overlap identifies files where the choice of authority for a fine may affect the result. Check the conduct, parties, competence and the limits on subordinate rules under [Legislation Law article 99](https://www.stats.gov.cn/gk/tjfg/xgfxfg/202503/t20250312_1958940.html) and Administrative Penalty Law articles 11 and 13. For a single unlawful act avoid duplicate fines. Where multiple applicable provisions require a fine, article 29 directs use of the provision prescribing the higher fine. The intersection, the sum or the highest ceiling alone cannot select the governing provision. Check the applicable edition under article 37.

### Three regulatory records

- An [August 2025 Northeast regulator report](https://dbj.nea.gov.cn/dtyw/jgdt/202508/t20250827_286334.html) records an order to correct disclosure and reporting issues involving a Liaoning grid company and a regulatory meeting with another company. Verify compliance for each separately.
- A [November 2025 Shandong report](https://sdb.nea.gov.cn/dtyw/jgdt/202511/t20251127_291237.html) describes incomplete remedial action on earlier pipeline findings, disclosure issues and contract terms. The regulator issued notices and held meetings. Match each company's obligations, deadlines and subsequent acts.
- [Item 4 on Ya'an in the January 2026 national hotline report](https://www.nea.gov.cn/20260226/8b90be81d3fc49e4ba7bb6a560b9516a/c.html) records extra conditions, offline processing and delays for distributed solar connections in Sichuan. The regulator sent a correction notice. The administrative penalty in item 5 concerns a licence held by a different firm in a different region.

All three predate Order 52. None documents refusal, quantified loss and the calculation of an article 71 fine for the same event. They cannot establish a fine at zero loss.

### How much would the RMB 500,000 proposal change?

The [existing theorem](https://github.com/lean-cn-law/lean-cn-law/pull/1718) establishes that every positive fine exceeds a zero-loss ceiling and that a positive minimum ceiling admits some positive amount. Write the [proposal referred for review](https://github.com/lean-cn-law/lean-cn-law/issues/447#issuecomment-7862328553) as `H(L) = max(500,000, 2L)` in yuan. The RMB 500,000 figure constrains the ceiling. It leaves smaller positive fines available.

- The ceiling rises exactly when `0 ≤ L < 250,000`. Testing every whole yuan from 0 through 600,000 gives 600,001 values. The ceiling rises at 250,000 of them, including 249,999 positive losses.
- At RMB 249,999.99 the old ceiling is RMB 499,999.98. The rise is two fen. At RMB 250,000 both ceilings agree. Changing only the zero case to RMB 500,000 would make the ceiling fall to two fen as loss increases from zero to one fen.
- Assume a ceiling of RMB 500,000 at zero, no decrease as loss rises and preservation of every previously available amount. The first two conditions require a ceiling of at least RMB 500,000 everywhere. The third requires at least `2L`. Taking the larger value meets all three and thus gives the smallest possible ceiling at each loss under those conditions. The choice of RMB 500,000 itself still needs justification.

AI-assisted review of `6294ddaf5ac8` on 2 January 2027. Searches of public government and regulatory materials since the Energy Law took effect covered access, grid connection, registration, disclosure, refusal, economic loss and the names of both measures. The search found no decision computing a positive fine directly under article 71 on a verified loss of zero. Application of competing rules and the case for amendment await independent review.
