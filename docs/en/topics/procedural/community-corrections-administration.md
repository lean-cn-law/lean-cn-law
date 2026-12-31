# Competent departments, related organs and the community correction committee: Community Corrections Law Art. 8

[中文](../../../topics/procedural/community-corrections-administration.md) · [Lean model](../../../../CnLaw/Semantics/Procedural/CommunityCorrections/Administration.lean) · [Mapping](../../mapping/procedural/community-corrections-administration.md)

Article 8 of the Community Corrections Law provides: 国务院司法行政部门主管全国的社区矫正工作。县级以上地方人民政府司法行政部门主管本行政区域内的社区矫正工作。人民法院、人民检察院、公安机关和其他有关部门依照各自职责，依法做好社区矫正工作。人民检察院依法对社区矫正工作实行法律监督。地方人民政府根据需要设立社区矫正委员会，负责统筹协调和指导本行政区域内的社区矫正工作。

## Sources and scope

- [《中华人民共和国社区矫正法》](https://www.szns.gov.cn/nsqsfj/gkmlpt/content/7/7126/post_7126759.html)（cn_04_072，2019-12-28 通过，2020-07-01 施行）.
- Distinct from the existing `CommunityCorrections` modules; no duplication.
- Not covered: the assessment of “State Council justice administration department”, “local justice administration departments at or above county level”, “respective functions”, “legal supervision”, “as needed” and “coordinating and guiding”.

## Boundaries proved by the model

- **Article 8 para. 1**: State Council ∨ local justice administration departments at or above county level → scope of supervision.
- **Article 8 para. 2 sentence 1**: court, procuratorate, public security and other departments ∧ perform duties according to law.
- **Article 8 para. 2 sentence 2**: procuratorate ∧ exercises legal supervision over community correction.
- **Article 8 para. 3**: local government as needed ∧ establishes committee ∧ coordinates and guides work in its jurisdiction.

## Examples and boundaries

- Para. 1 disjunction; para. 2 sentence 1, sentence 2 and para. 3 conjunctions; see theorems and edges.

## Questions for legal review

1. **“State Council justice administration department” and “local departments at or above county level”**: levels and regions.
2. **“Respective functions”**: division among departments.
3. **“Legal supervision”**: content and methods.
4. **“As needed”**: discretion to establish a committee.

## Scope and verification

- Proofs establish logical consequences of the conditions in Article 8 on given facts; element and fact determination are external, and the model does not replace individual adjudication.
- `lake build CnLaw.Semantics.Procedural.CommunityCorrections.Administration` passes.
- `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module.
- Every model has both `.established` and `.negated` characterizations (`*_negated_iff`); together they exhaust the three values.
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Procedural.CommunityCorrections.Administration.lean --check-downstream` generated 24 candidates (24 valid, 0 invalid), killed 24/24 and left 0 survivors.
- `#print axioms` on its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.
