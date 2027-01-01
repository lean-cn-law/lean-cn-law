## Maritime Traffic Safety Law Art. 74: distress response and ship abandonment duties

[Maritime Traffic Safety Law of the PRC, Article 74](https://yjgl.sz.gov.cn/zwgk/xxgkml/qt/ztzl/yjzt/csaqfxzhjcyjtxjs/fgzcwj/content/post_10205196.html) (`cn_04_005`, revised 2021-04-29, effective 2021-09-01).

Module `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties` · namespace `CnLaw.Semantics.Administrative.MaritimeTraffic.DistressResponseDuties`

| Provision | Rule and limits | Proofs |
| --- | --- | --- |
| Paragraph 1 | Effective measures by the owner, operator or manager. | `art74_owner_prevent_loss_iff`, `art74_owner_prevent_loss_negated_iff`, `art74_owner_prevent_loss_edges` |
| Duty | Ship in distress and passenger status. | `art74_passenger_duty_iff`, `art74_passenger_duty_negated_iff`, `art74_passenger_duty_edges` |
| Performance | Duty applies, obeys and cooperates. | `art74_passenger_cooperation_iff`, `art74_passenger_cooperation_negated_iff`, `art74_passenger_cooperation_edges` |
| Right | Distress, passenger and necessity. Independent of conduct and receipt. | `art74_passenger_right_iff`, `art74_passenger_right_negated_iff`, `art74_passenger_right_edges`, `art74_right_independent` |
| Missing information | Entitled and has yet to receive the item. | `art74_necessary_information_missing_iff`, `art74_necessary_information_missing_negated_iff`, `art74_necessary_information_missing_edges` |
| Paragraph 3 | Decision to abandon ship and all three acts. | `art74_captain_abandon_ship_iff`, `art74_captain_abandon_ship_negated_iff`, `art74_captain_abandon_ship_edges` |

When a ship is in distress, its passengers must obey the captain and cooperate with relevant emergency measures. The duty and performance of both acts are checked separately.

For a particular item of distress information the right depends on distress, passenger status and necessity. Obedience, cooperation and prior receipt do not change the right. A separate result flags a passenger entitled to information who has yet to receive it. It makes no finding on fault, liability or damages.

Paragraph 1 checks whether an owner, operator or manager of a ship or offshore facility in distress took effective measures to prevent and reduce loss of life and property and marine pollution. It does not separately assess the ship or facility itself. After a decision to abandon ship, paragraph 3 checks whether the captain organized the departure of passengers and crew in order, tried to save statutory navigation records and left last.

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_04_005/articles/第074条.md`; national coverage entries are in [`data/semantic_coverage/maritime-distress-response.json`](../../../../data/semantic_coverage/maritime-distress-response.json).
