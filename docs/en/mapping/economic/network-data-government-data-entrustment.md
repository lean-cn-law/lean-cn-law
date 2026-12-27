# Network Data Security Regulation Article 15: Entrusted Construction and Operation of E-Government Systems and Government Data Processing

Module `CnLaw.Semantics.Economic.NetworkData.GovernmentDataEntrustment`; namespace `CnLaw.Semantics.NetworkData.GovernmentDataEntrustment`.

This topic verifies Article 15 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): a state organ that entrusts others with building, operating or maintaining e-government systems, or storing or processing government data, must go through a strict approval procedure under relevant state provisions, specify, among other matters, the trustee's authority to process network data and its protection responsibilities, and supervise the trustee's performance of network data security protection obligations.

| Check | Compliance rule | Main theorems |
| --- | --- | --- |
| Strict approval procedure, specification of the trustee’s processing authority and protection responsibilities among other matters, and supervision of the trustee’s security obligations | Article 15 applies when the principal is a state organ and at least one type of entrustment is established. The result is established if the article clearly does not apply (the principal is not a state organ or both types of entrustment are ruled out) or all three requirements are met. The result is non-compliant if and only if Article 15 applies and at least one requirement is confirmed unmet. All other cases remain undetermined. | `art15_exact`, `art15_established_iff`, `art15_negated_iff`, `art15_edges` |

The actor, entrustment trigger and three requirements are tracked with `FactStatus`; the specific approval procedures and protection responsibilities under relevant state provisions are external.
