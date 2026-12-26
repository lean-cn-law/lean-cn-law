## What equipment checks apply when an embassy sends a coded message to a sending-state consulate?

Module `CnLaw.Semantics.Constitutional.DiplomaticPrivileges.Communications` in namespace `CnLaw.Semantics.DiplomaticPrivileges.Communications`.

The [Regulations of the People’s Republic of China Concerning Diplomatic Privileges and Immunities](https://www.mfa.gov.cn/wjb_673085/zfxxgk_674865/zcfg/fl/200403/t20040304_9276664.shtml) (`cn_02_011`) were adopted and promulgated on 1986-09-05 and took effect that day under Article 29. The [NPC catalogue, entry 11](https://www.npc.gov.cn/c2/c30834/202603/P020260316580245162685.pdf) lists adoption in 1986. On 2026-12-26 the Chinese text of Articles 8 and 9 matched the 1986-09-05 edition in `corpus/national/cn_02_011`. No later amendment to these provisions was identified.

An embassy sending an official coded message to a sending-state consulate meets Article 8. If the only equipment step is using an existing radio transceiver for communications, the combined result follows Chinese government consent to that use. Proper import does not cure missing consent. Unclear consent leaves the result open. A coded message alone gives no evidence of transceiver use.

| Provision and projection | Test | Theorems |
| --- | --- | --- |
| 8.1 sentence 1 `partnersProjection` | Check official purpose and one recipient at a time. The sending state's government, other embassies and consulates qualify. | `communication_iff`, `partner_pending` |
| 8.1 sentence 2 `mediaProjection` | Diplomatic couriers, diplomatic bags, plain and coded telecommunications are included. Other appropriate means also qualify. An unidentified method might still be listed even without an independent finding of suitability. | `communication_failure_iff`, `communication_pending_iff` |
| 9.1 sentence 1 `consentsProjection` | Check whether consent covers installation and use separately. Verify the scope of any single grant without assuming a document count. | `radio_iff`, `existing_radio_use` |
| 9.1 sentence 2 `importsProjection` | Check import under the relevant Chinese government rules. Each check passes when inapplicable or satisfied. Failure requires confirmed applicability and a confirmed omission. | `radio_failure_iff`, `radio_pending_iff` |
| 8 and 9 | `plan.expected` binds `planBasis` and requires both communication grounds and equipment compliance. A known failure controls. Otherwise an unresolved component leaves the result open. Joint theorems are registered only under Article 9. | `plan_iff`, `plan_failure_iff`, `plan_pending_iff` |

A confirmed outsider fails the recipient test. A confirmed unlisted method still qualifies if appropriate. Unresolved classification leaves the corresponding test open unless independent suitability establishes the method. These four input categories add no statutory recipients or methods.

Each sentence has a separate paragraph 1 quotation. All records use the embassy as actor, with two permissions and two procedures respectively. Article 8 sentence 2 inherits the actor and has no separate recorded condition. Article 9 sentence 2 retains the reference to the equipment while the extracted condition names the transceiver. Other conditions follow the extraction. Exceptions, timing, quantity and territory are empty. A substituted actor fails comparison. Unknown wording remains unresolved.

The actor is a confirmed embassy. Suitability, equipment purpose, consent coverage and import compliance require external findings. Failure under these provisions alone establishes no general prohibition. Bag protection belongs to the existing Article 10 model. Reciprocity, treaties and agreements under Articles 26 and 27 require separate review.

Inspect the four records with `python3 -B scripts/normverify_scaffold.py inspect --law-id cn_02_011 --articles 8,9`. After building dependencies, run `lake env lean CnLaw/Semantics/Constitutional/DiplomaticPrivileges/Communications.lean` to check the proofs and examples.
