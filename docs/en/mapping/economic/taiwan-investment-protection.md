## Scope of Taiwan Investment and the Expropriation Exception

This topic verifies Articles 2(2) and 4 of the [Taiwan Compatriots Investment Protection Law](http://www.npc.gov.cn/npc/c2/c30834/201912/t20191231_304364.html). The text was adopted on 5 March 1994, amended on 3 September 2016 and again on 28 December 2019, and has been in force since 1 January 2020. The Lean module is `CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation`; registration is in `data/semantic_coverage/taiwan-investment-protection.json` (`cn_05_018`).

The law had no registered semantic evidence; this topic follows the roadmap's Layer-3 focused-verification track to add one economic-law statute without classifying a defect.

### Sources and duplicate check

- Article 2(2): “本法所称台湾同胞投资是指台湾地区的公司、企业、其他经济组织或者个人作为投资者在其他省、自治区和直辖市投资。”
- Article 4: “国家对台湾同胞投资者的投资不实行国有化和征收；在特殊情况下，根据社会公共利益的需要，对台湾同胞投资者的投资可以依照法律程序实行征收，并给予相应的补偿。”
- Both quotations were checked word-for-word against the official page above on 14 December 2026.
- `python scripts/semantic_coverage.py --uncovered` listed `cn_05_018` as unregistered, and no open PR had this law in its title. The existing `results/admin_regs/faults.jsonl` candidate `7eb4e97fb47d` only records a cross-level definition difference between Article 2(2) and Article 2(1) of the implementing regulation. This topic does not repeat that definition comparison; it verifies investment scope and the Article 4 structure.
- The module does not directly apply Article 20 of the Foreign Investment Law. The two laws have different addressees and referral relationships; the foreign-investor compensation standard cannot simply be transplanted to Taiwan compatriot investors. That comparison remains background for legal review, not a Lean theorem.

### Investment scope

| Theorem | What is checked |
| --- | --- |
| `inScope_established_iff` | Only a Taiwan-region investor investing in another province, autonomous region or municipality falls within Article 2(2). |
| `inScope_negated_iff` | A clearly different investor origin, or a destination in the Taiwan region, Hong Kong, Macao or abroad, is outside the statutory definition. |
| `foreign_investor_out`, `hong_kong_macao_out` | The two express exclusion routes. |
| `unresolved_origin_pending` | An unresolved origin remains undetermined; a mainland destination alone does not establish scope. |

The model treats “other provinces, autonomous regions and municipalities” as one verified mainland provincial destination category. It does not enumerate all administrative divisions. A destination in the Taiwan region, Hong Kong, Macao or abroad is not an “other province, autonomous region or municipality”. Investor eligibility, investment form, market access and actual control remain external facts.

### Article 4: nationalization and expropriation

The first clause prohibits “nationalization” and “expropriation” together. The exception after the semicolon mentions only “expropriation”. The module keeps two readings side by side:

- **Literal reading**: nationalization is always prohibited; the exception opens only expropriation.
- **Functional reading**: nationalization may be treated as a form of expropriation and enter the same four-condition exception.

The four conditions are special circumstances, public interest, legal procedure and corresponding compensation. All four must hold. A definite denial blocks the measure; an unresolved condition leaves it undetermined. “Corresponding compensation” is an external legal judgment; no uniform amount is assumed.

| Theorem | What is checked |
| --- | --- |
| `expropriation_iff` | Expropriation is permitted iff all four conditions hold. |
| `all_conditions_necessary`, `compensation_required`, `procedure_required` | Reverse inference of the necessary conditions. |
| `missing_compensation_blocks`, `missing_procedure_blocks` | A definite denial of compensation or legal procedure blocks expropriation. |
| `pending_compensation` | With the other three conditions established and compensation unresolved, expropriation remains undetermined. |
| `nationalization_forbidden_literal` | Under the literal reading, nationalization is prohibited in every fact pattern. |
| `nationalization_functional_iff` | Under the functional reading, nationalization shares the same four conditions. |
| `readings_diverge_on_nationalization` | When all four conditions hold, the literal reading still prohibits nationalization while the functional reading permits it. |
| `requisition_unresolved` | Article 4 does not mention “requisition”; that branch remains undetermined and is not automatically opened by the four conditions. |
| `literal_gate_ignores_timeliness_and_fairness` | The literal model is insensitive to “timely” and “fair and reasonable”; even if both are negated, the four express conditions still permit expropriation in this model. |

The last result is an **interpretive-gap candidate**, not a proven legislative defect. Whether “corresponding compensation” absorbs timeliness and fairness, or whether nationalization is a species of expropriation, remains for legal review.

### Worked cases

Assume all four conditions hold:

- Expropriation: permitted under the literal reading.
- Nationalization: still prohibited under the literal reading; permitted under the functional reading.
- Requisition: undetermined.

If the first three conditions hold and corresponding compensation is definitely denied, expropriation is blocked. If compensation is unresolved, expropriation remains undetermined. If all four conditions hold but timely and fair-reasonable compensation are both denied, the literal model still permits expropriation, showing that the model does not cover those two dimensions.

### Verification

```text
lake build CnLaw.Semantics.Economic.CrossStraitInvestment.Expropriation
# 18 public theorems checked with #print axioms: only propext (or fewer)
python scripts/semantic_coverage.py
```

This topic does not classify any provision as a `legislativeDefect`. The functional reading of nationalization, whether corresponding compensation absorbs timeliness and fairness, and whether requisition is governed by other laws remain open for legal review.
