## Criminal Law Art. 21: necessity, excessive necessity and the special-duty exclusion

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (amended 2023-12-29, effective 2024-03-01, `cn_08_001`), Article 21: an act of necessity taken to avoid an ongoing danger when unavoidable, causing damage, bears no criminal liability; exceeding the necessary limit and causing undue damage bears criminal liability with mandatory mitigated punishment or exemption; persons with specific duties in office or business may not rely on the first paragraph to avoid danger to themselves.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.Necessity` · namespace `CnLaw.Semantics.CriminalNecessity`. Complements the Article 20 self-defence topic without duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 21(1)–(3) (justified necessity) | Protecting state, public, own or another's personal, property or other rights; ongoing danger; unavoidable; causing damage; not simultaneously exceeding the necessary limit and causing undue damage; and not a special-duty person avoiding danger to themselves. All satisfied → no criminal liability. | `art21_justification_iff`, `art21_justification_edges`, `art21_beyond_without_undue_remains_justified` |
| Article 21(2) (excessive necessity) | With the basic necessity elements, exceeding the necessary limit and causing undue damage, and not a special-duty person avoiding danger to themselves → criminal liability is required. | `art21_excessive_liability_iff`, `art21_excessive_edges` |
| Article 21(2) (sentencing range) | Excessive necessity requires criminal liability and a choice between mitigated punishment and exemption; paragraph 2 does not list lighter punishment. | `art21_excessive_disposition_iff` |
| Mutual exclusion | On the same facts, justified necessity (no liability) and excessive necessity (liability) cannot both be established. | `art21_justification_not_excessive` |
| Article 21(3) | A person with specific duties in office or business may not rely on paragraph 1's rule on avoiding danger to themselves; both elements must hold. | `art21_special_duty_iff`, `art21_special_duty_edges` |

**Outside this module.** The source of danger and whether it is ongoing, proportionality of interests, the concrete standards of “unavoidable” and “necessary limit”, the occupational scope of “specific duties in office or business”, whether the damaged interest must belong to a third party, overlap with self-defence, and individual sentencing are external norms or facts.

**Scope note.** The model treats “exceeding the necessary limit” and “causing undue damage” under paragraph 2 as two independent elements; only both together trigger excessive necessity. Exceeding the limit without undue damage remains outside paragraph 2 (see `art21_beyond_without_undue_remains_justified`). The disposition range lists only mitigated punishment and exemption, not lighter punishment; the special-duty exclusion applies only to avoiding danger to oneself, not to protecting others; applying paragraph 3 to paragraph 2 is a systematic interpretation of this model, and mixed purposes remain for external determination. None of these are stated as legislative defects.

**Verification.** `lake build CnLaw.Semantics.Criminal.GeneralProvisions.Necessity`; `python scripts/check_semantics_conformance.py --base origin/main` reports 0 structural issues for this module; `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Criminal/GeneralProvisions/Necessity.lean --check-downstream` kills 14/14 exhaustive mutants (0 survived); `#print axioms` for its public theorems uses only `propext`, `Classical.choice` and `Quot.sound`.

**Citation check.** All quotations were checked verbatim against `corpus/criminal_law_general.md`; national coverage entries are in [`data/semantic_coverage/criminal-necessity.json`](../../../../data/semantic_coverage/criminal-necessity.json).
