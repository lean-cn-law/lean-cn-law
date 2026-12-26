## Which fine tier covers a 500,000-yuan penalty?

[Data Security Law of the PRC](https://www.gov.cn/xinwen/2021-06/11/content_5616919.htm) (adopted 2021-06-10, effective 2021-09-01, `cn_05_061`), Articles 45, 46 and 48.

Module and namespace: `CnLaw.Semantics.Economic.DataSecurity.AdministrativeFineTiers`.

Article 45(1) sets the ordinary organizational band at "not less than 50,000 yuan and not more than 500,000 yuan", and the aggravated band for refusal to rectify or other serious consequences such as large-scale data leakage at "not less than 500,000 yuan and not more than 2,000,000 yuan". If both endpoints are inclusive, 500,000 yuan belongs to both bands. If the ordinary upper endpoint is exclusive, 500,000 yuan belongs only to the aggravated band. The statute does not spell out endpoint inclusion, so the model keeps both readings side by side and never presumes unconfirmed aggravating facts.

### Bands and dual penalties

Amounts are in yuan. Each band records the statutory lower and upper bounds; the actual amount remains an agency decision. Individual fines accompany organizational fines except under Article 45(2), which lists no separate individual fine. Article 48(1) uses "shall impose" (并处) rather than the discretionary "may also impose" (可以并处) used in Articles 45 and 46.

| Provision and circumstance | Organization (yuan) | Responsible individuals (yuan) | Nature |
|---|---|---|---|
| Art. 45(1) first half: failure to perform Arts. 27, 29, 30 duties | 50,000–500,000 | 10,000–100,000 | discretionary / discretionary |
| Art. 45(1) second half: refusal to rectify or serious consequences | 500,000–2,000,000 | 50,000–200,000 | mandatory / mandatory |
| Art. 45(2): violating core data management rules and harming national sovereignty, security or development interests | 2,000,000–10,000,000 | not separately listed | mandatory |
| Art. 46 first half: exporting important data in breach of Art. 31 | 100,000–1,000,000 | 10,000–100,000 | discretionary / discretionary |
| Art. 46 second half: serious circumstances | 1,000,000–10,000,000 | 100,000–1,000,000 | mandatory / mandatory |
| Art. 48(1): refusing a data request under Art. 35 | 50,000–500,000 | 10,000–100,000 | mandatory / mandatory |
| Art. 48(2) first half: providing data to a foreign judicial or law-enforcement body without approval under Art. 36 | 100,000–1,000,000 | 10,000–100,000 | discretionary / discretionary |
| Art. 48(2) second half: serious consequences | 1,000,000–5,000,000 | 50,000–500,000 | mandatory / mandatory |

| Provision and question | Model judgment | Theorems |
|---|---|---|
| Art. 45 tier boundary | 500,000 falls in both bands under inclusive reading, and only in the aggravated band under exclusive upper bound. | `art45_fifty_wan_boundary`, `boundary_examples` |
| Art. 45(1) and 45(2) boundary | 2,000,000 is the upper bound of Art. 45(1) aggravated and the lower bound of Art. 45(2), but the two provisions target different conduct and must not be chained as one escalating band. | `art45_two_million_boundary` |
| Art. 46 tier boundary | 1,000,000 overlaps under inclusive reading and belongs only to the aggravated band under exclusive upper bound. | `art46_one_million_boundary` |
| Art. 48(2) tier boundary | 1,000,000 overlaps under inclusive reading and belongs only to the aggravated band under exclusive upper bound. | `art48_one_million_boundary` |
| Band predicate and numeric bounds | Both endpoint readings are kept side by side; every band is nonempty with an upper bound of at most 10,000,000. | `withinBand_iff`, `bands_nonempty_and_capped` |

### External facts and open questions

Whether rectification was ordered and refused, whether serious consequences occurred, whether data is important or core data, whether national interests were harmed, and whether approval was obtained are all external facts to be established by the competent authority. Criminal liability is a separate cross-statute route and is outside these administrative fine bands. Endpoint inclusion awaits authoritative confirmation; until then, a boundary amount cannot be assigned to a single tier as a final conclusion.
