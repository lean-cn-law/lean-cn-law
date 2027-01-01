# Misappropriating entrusted property in breach of trust; illegally using funds: Criminal Law Art. 185-1

[中文](../../../topics/criminal/criminal-entrusted-property-misappropriation.md) · [Lean model](../../../../CnLaw/Semantics/Criminal/GeneralProvisions/EntrustedPropertyMisappropriationCrime.lean) · [Mapping](../../mapping/criminal/criminal-entrusted-property-misappropriation.md)

[Article 185-1 of the Criminal Law](https://fgk.chinatax.gov.cn/zcfgk/c100009/c5212248/content.html) (`cn_08_001`, effective 2024-03-01). Articles 45 and 99 govern ordinary fixed-term imprisonment and inclusive limits.

Article 185-1, paragraph 1 applies to commercial banks, stock and futures exchanges, securities firms, futures brokerage firms, insurers and other financial institutions. Where such an institution breaches its fiduciary duties and makes unauthorized use of client funds or other entrusted or trust property in serious circumstances, the entity is fined. The persons directly in charge and other directly responsible persons face up to three years of fixed-term imprisonment or criminal detention, plus a fine of 30,000–300,000 yuan. Especially serious circumstances carry three to ten years of fixed-term imprisonment and a fine of 50,000–500,000 yuan.

Paragraph 2 covers institutions managing public funds, including social security and housing provident funds, as well as insurers, insurance asset managers and securities investment fund managers. If they use funds in violation of state regulations, paragraph 2 refers only the persons directly in charge and other directly responsible persons to the penalties in paragraph 1.

## How the two paragraphs interact

The first paragraph imposes liability on both the entity and responsible individuals. The second addresses the responsible individuals alone and prescribes no entity fine. All numerical fine ranges here apply to individuals.

Only paragraph 1 expressly states a seriousness threshold. The model reads the reference in paragraph 2 as carrying over that threshold. This interpretation remains open to legal review. Seriousness is supplied externally and includes especially serious cases.

A negated prerequisite rules out the corresponding set of elements. With no negated prerequisite, an unresolved one leaves the result undetermined. Feed the result for the relevant paragraph and the assessment of especially serious circumstances to `art185_1ParagraphOnePenaltyTiers`. If the elements fail, both tiers fail. If the elements hold and exceptional seriousness remains unresolved, both tiers remain open.

The prison terms concern an ordinary single offence outside the exceptions in Article 45. Both ranges include 36 months, so the term alone cannot select a tier. Criminal detention length, individual sentencing and the amount of the entity fine remain outside the calculation.

## Worked examples

- Assume the institution and conduct requirements hold. Where seriousness is ruled out, neither paragraph reaches a penalty tier. If seriousness is still unknown, no tier is established.
- A personal fine of 29,999.99 yuan falls one fen below the basic minimum. Exactly 30,000 yuan is within the range. A fine of 300,000.01 yuan exceeds the basic maximum by one fen. For the aggravated tier the corresponding limits are 50,000 and 500,000 yuan, both included.

## Questions for legal review

1. What proves a breach of fiduciary duty and unauthorized use?
2. How should seriousness and exceptional seriousness be assessed? The [2022 filing and prosecution standards, Arts. 35–36](https://www.spp.gov.cn/xwfbh/wsfbt/202204/t20220429_555906.shtml) concern initiation of prosecution. The model does not infer guilt from the amount.
3. Which state regulations govern the use of the funds in question?
4. Paragraph 1 covers both the entity and individuals. Paragraph 2 names only individuals. How far does its reference extend to the threshold for punishment?

## Verification

Each model has a necessary and sufficient condition both for a positive and for a negative result. The remaining cases are undetermined.

`lake build CnLaw.Semantics.Criminal.GeneralProvisions.EntrustedPropertyMisappropriationCrime`
