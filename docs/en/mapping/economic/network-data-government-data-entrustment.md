# Network Data Security Regulation Article 15: Entrusted Construction and Operation of E-Government Systems and Government Data Processing

Module `CnLaw.Semantics.Economic.NetworkData.GovernmentDataEntrustment`; namespace `CnLaw.Semantics.NetworkData.GovernmentDataEntrustment`.

This topic verifies Article 15 of the Network Data Security Regulation (State Council Order No. 790, promulgated 24 September 2024, effective 1 January 2025, corpus `network_data_security_regulation`): a state organ that entrusts others with building, operating or maintaining e-government systems, or storing or processing government data, must go through a strict approval procedure under relevant state provisions, specify the trustee's network data processing authority and protection responsibilities, and supervise the trustee's performance of network data security protection obligations.

| Check | Compliance rule | Main theorems |
| --- | --- | --- |
| State organ entrusts others to build/operate/maintain e-government systems or store/process government data: strict approval procedure, specified trustee authority and responsibilities, supervision of trustee duties | Not triggered for non-state organs or absent entrustment; when triggered, all three requirements must be established; any explicit negation is non-compliance; undetermined facts remain undetermined | `art15_exact`, `art15_established_iff`, `art15_negated_iff`, `art15_edges` |

The actor, entrustment trigger and three requirements are tracked with `FactStatus`; the specific approval procedures and protection responsibilities under relevant state provisions are external.
