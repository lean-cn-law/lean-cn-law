# Understanding, verification, cooperation and privacy protection: Community Corrections Law Art. 26

[中文](../../../topics/procedural/community-corrections-information-and-privacy.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/InformationAndPrivacy.lean) · [Mapping](../../mapping/procedural/community-corrections-information-and-privacy.md)

Article 26 of the Community Corrections Law provides: 社区矫正机构应当了解掌握社区矫正对象的活动情况和行为表现。社区矫正机构可以通过通信联络、信息化核查、实地查访等方式核实有关情况，有关单位和个人应当予以配合。社区矫正机构开展实地查访等工作时，应当保护社区矫正对象的身份信息和个人隐私。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “activities and behavior”, “communication, informatization checks, field visits, etc.”, “relevant situations”, “relevant units and individuals”, “identity information and personal privacy”.

## Boundaries proved by the model

- **Article 26 para. 1 sentence 1**: understands activities ∧ masters behavior.
- **Article 26 para. 1 sentence 2**: verifies by specified means ∧ relevant units/individuals cooperate.
- **Article 26 para. 2**: conducts field visits etc. ∧ protects identity info and privacy.

## Examples and boundaries

- Each group is a conjunction: any element negated → negated; with no element negated, an undetermined element → undetermined; all established → established.

## Questions for legal review

1. **“Communication, informatization checks, field visits, etc.”**: scope.
2. **“Relevant units and individuals”**: scope and limits of cooperation.
3. **“Identity information and personal privacy”**: protection standards.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 26 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.InformationAndPrivacy.lean --check-downstream` generated 18 candidates (18 valid, 0 invalid), killed 18/18 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
