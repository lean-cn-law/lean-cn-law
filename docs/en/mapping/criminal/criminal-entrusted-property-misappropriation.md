## Criminal Law Art. 185-1: misappropriating entrusted property in breach of trust; illegally using funds

The [Criminal Law of the PRC](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html), amended on 2023-12-29 and effective from 2024-03-01 (`cn_08_001`), Article 185-1.

Article 185-1, paragraph 1 applies to commercial banks, stock and futures exchanges, securities firms, futures brokerage firms, insurers and other financial institutions. Where such an institution breaches its fiduciary duties and makes unauthorized use of client funds or other entrusted or trust property in serious circumstances, the entity is fined. The persons directly in charge and other directly responsible persons face up to three years of fixed-term imprisonment or criminal detention, plus a fine of 30,000–300,000 yuan. Especially serious circumstances carry three to ten years of fixed-term imprisonment and a fine of 50,000–500,000 yuan.

Paragraph 2 covers institutions managing public funds, including social security and housing provident funds, as well as insurers, insurance asset managers and securities investment fund managers. If they use funds in violation of state regulations, paragraph 2 refers only the persons directly in charge and other directly responsible persons to the penalties in paragraph 1.

Module `CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime` · namespace `CnLaw.Semantics.CriminalEntrustedPropertyMisappropriation`. Distinct from the existing modules; no duplication.

| Provision | Conditions, consequences and limits | Proofs |
| --- | --- | --- |
| Article 185-1 para. 1 (elements) | The listed financial institution breaches its fiduciary duties, uses client funds or other entrusted or trust property without authorization, and the circumstances are at least serious. | `art185_1_paragraph_one_elements_iff`, `art185_1_paragraph_one_elements_negated_iff`, `art185_1_paragraph_one_elements_edges` |
| Article 185-1 para. 1 (two penalty tiers) | Once the relevant elements hold, the basic tier applies if especially serious circumstances are ruled out. The aggravated tier requires especially serious circumstances. Both tiers include a personal fine. | `art185_1_paragraph_one_penalty_tiers_iff`, `art185_1_paragraph_one_penalty_tiers_negated_iff`, `art185_1_paragraph_one_penalty_tiers_exclusive`, `art185_1_paragraph_one_penalty_tiers_edges` |
| Article 185-1 para. 1 fixed-term bounds | Ordinary fixed-term imprisonment runs from 6 to 36 or 36 to 120 months. Criminal detention is also available in the basic tier. | `art185_1_basic_fixed_term_bounds_iff`, `art185_1_basic_fixed_term_bounds_negated_iff`, `art185_1_basic_fixed_term_bounds_edges`, `art185_1_aggravated_fixed_term_bounds_iff`, `art185_1_aggravated_fixed_term_bounds_negated_iff`, `art185_1_aggravated_fixed_term_bounds_edges` |
| Article 185-1 para. 1 fine bounds | Personal fines are entered in fen. Inclusive bounds are 3,000,000–30,000,000 and 5,000,000–50,000,000 fen (100 fen per yuan). | `art185_1_basic_fine_bounds_iff`, `art185_1_basic_fine_bounds_negated_iff`, `art185_1_basic_fine_bounds_edges`, `art185_1_aggravated_fine_bounds_iff`, `art185_1_aggravated_fine_bounds_negated_iff`, `art185_1_aggravated_fine_bounds_edges` |
| Article 185-1 para. 2 (elements) | A listed institution uses funds in breach of state regulations. The model also requires at least serious circumstances under the cross-reference. Only the responsible individuals face the two tiers. | `art185_1_paragraph_two_elements_iff`, `art185_1_paragraph_two_elements_negated_iff`, `art185_1_paragraph_two_elements_edges` |

The first paragraph imposes liability on both the entity and responsible individuals. The second addresses the responsible individuals alone and prescribes no entity fine. All numerical fine ranges here apply to individuals.

Only paragraph 1 expressly states a seriousness threshold. The model reads the reference in paragraph 2 as carrying over that threshold. This interpretation remains open to legal review. Seriousness is supplied externally and includes especially serious cases.

A negated prerequisite rules out the corresponding set of elements. With no negated prerequisite, an unresolved one leaves the result undetermined. Feed the result for the relevant paragraph and the assessment of especially serious circumstances to `art185_1ParagraphOnePenaltyTiers`. If the elements fail, both tiers fail. If the elements hold and exceptional seriousness remains unresolved, both tiers remain open.

The prison terms concern an ordinary single offence outside the exceptions in Article 45. Both ranges include 36 months, so the term alone cannot select a tier. Criminal detention length, individual sentencing and the amount of the entity fine remain outside the calculation.

Each model has a necessary and sufficient condition both for a positive and for a negative result. The remaining cases are undetermined.

`lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime`

**Citation check.** All quotations were checked verbatim against `corpus/national/cn_08_001/articles/第185条之一.md`, `第045条.md` and `第099条.md`; national coverage entries are in [`data/semantic_coverage/criminal-entrusted-property-misappropriation.json`](../../../../data/semantic_coverage/criminal-entrusted-property-misappropriation.json).
