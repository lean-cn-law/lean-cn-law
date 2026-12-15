---

## Quarantine Law of Entering and Exiting Animals and Plants · Article 46 definitions and cross-law scope

[PRC Law on Quarantine of Animals and Plants Entering and Exiting the Country](https://flk.npc.gov.cn/) (effective 2009-08-27, current text `cn_05_011`, checked 2026-12-15).
Module `CnLaw.Semantics.Economic.Quarantine.AnimalDefinitions`, namespace `CnLaw.Semantics.Quarantine`. Tracks [legal review claim #445](https://github.com/lean-cn-law/lean-cn-law/issues/445).

| Provision | Rule and scope of proof | Public theorems |
|---|---|---|
| Art. 46 | “Animal” requires a live farmed or wild animal. An animal product must derive from animals and be unprocessed, or processed yet still capable of transmitting disease. | `article46_animal_iff`, `article46_animalProduct_iff` |
| Art. 46 | “Plant” covers cultivated and wild plants together with their seeds, seedlings and other propagation material. A plant product must derive from plants and be unprocessed, or processed yet still capable of transmitting pests or diseases. | `article46_plant_iff`, `article46_plantProduct_iff` |
| Art. 46 | “Other quarantine objects” are the disjunction of animal vaccines, serum, diagnostic fluids and animal or plant waste. “等” remains open; the model neither closes nor expands the list by itself. | `article46_other_iff`, `article46_boundaries` |
| Art. 2 | Quarantine objects cover entering/exiting animals, plants, animal and plant products and other quarantine objects, their containers and packaging, and means of transport from animal or plant epidemic areas. | `entryScope_iff` |
| Art. 46 (cross-law scope) | Compares two candidate readings: “this Law's definition only” and “directly importing the identically named definition in another law”. Both are `unverified` and outside the current rule set; they diverge when an object satisfies the other law's definition but not this Law's. | `scope_candidates_unverified_and_disagree` |

**Synthetic comparison** A farmed animal that is no longer live is not an “animal”. When disease transmission of a processed animal product is unknown, the result is undetermined. An unlisted example alone cannot establish that something is not an “other quarantine object”. The cross-law divergence witness is a case meeting the other law's definition but not this Law's definition.

**Pending review** The trailing “等” in Article 46 is open-ended; professional assessment and competent authorities determine particular objects. For the cross-law clues on “animal” and “animal product” in the Quarantine Law versus the Animal Epidemic Prevention Law (`f9d7b5df18ac`, `0a0c5db6e2ac`), this module confines itself to Article 46 of this Law and does not import the other statute's definition. The other text and any referral relationship still require legal review. Defect-prevention only; not entered as a defect; pending legal review.
