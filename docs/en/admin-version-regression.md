# Comparing adjacent editions of State Council regulations

[Results](../../reports/admin_version_regression.md) · [Data](../../results/admin_regs/version_regression.json) · [中文](../admin-version-regression.md)

## Merger notification

Article 3(1) of the State Council Provisions on Notification Thresholds for Concentrations of Undertakings has two routes. In either case at least two participants must each exceed the domestic threshold. Either aggregate threshold must also be exceeded. The table uses the preceding accounting year's verified turnover in RMB 100 million.

|Edition|Worldwide total|Domestic total|Domestic turnover of each of at least two participants|
|---|---:|---:|---:|
|[18 September 2018](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=282)|100|20|4|
|[22 January 2024](https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html)|120|40|8|

Suppose two participants each have RMB 6 billion worldwide and RMB 2 billion domestic turnover. They meet the old thresholds. Both new totals are exactly at the boundary. One extra fen abroad satisfies the worldwide route. One extra domestic fen satisfies both routes.

The [Lean model](../../CnLaw/Semantics/Economic/MarketRegulation/MergerNotification.lean) proves that every list meeting the new thresholds also meets the old ones and characterizes all exits. Participant identity, deduplication, accounting periods and sector rules require external verification. Unverified data, fewer than two participants or domestic turnover above worldwide turnover yield `none`. Article 4 of the 2024 edition separately permits the authority to require notification in certain cases below the thresholds.

## Historical texts requiring review

|Provision|Ministry of Justice historical page|Other government publication|
|---|---|---|
|Tobacco Monopoly Law Implementation Regulations, Article 60 as issued on 3 July 1997, before the 2013 revision|[50% minimum and 10% maximum](https://xzfg.moj.gov.cn/front/law/detail?LawID=1185&Query=)|[Beijing, 5% minimum and 10% maximum](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/199707/t19970703_780539.html)|
|Ship Registration Regulations, Article 50(3) as issued on 2 June 1994, effective 1 January 1995, before the 2014 revision|[RMB 2 billion maximum](https://xzfg.moj.gov.cn/front/law/detail?LawID=1329)|[Ministry of Commerce, RMB 200,000 maximum](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=38517)|

The first pair of bounds admits no fine on a positive base. The second discrepancy is a factor of 10,000. Both require comparison with the signed orders, contemporaneous State Council Gazettes and corrections before any claim about legislative defects or repairs.

## Reproduction

The [lock](../../corpus/catalog/admin_regulations_lock.json) supplies text commits and date labels. The scan excludes terminal repeal events, tables of contents, prefaces and attachments. It splits on Chinese full stops, semicolons and line breaks. After removing just the numerals in recognized comparisons, each matching fragment must occur exactly once per side within the same instrument. Renumbering is allowed. Rewritten conditions, splits, mergers and unsupported syntax may escape detection.

Z3 minimizes the nonnegative integer input on which each comparison differs. Money uses fen, time uses whole stated units and percentages use whole percentage points. Reversed adjacent inclusive bounds are separately checked over the reals. The [general proof](../../CnLaw/Kernel/ThresholdChange.lean) and [certificate](../../CnLaw/Generated/AdminVersionRegression.lean) verify the retained rows, their first differing inputs and their entire difference intervals. The certificate also checks the four merger comparisons against the independent combined model. An individual endpoint does not determine the outcome of an entire provision.

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/admin_version_regression.py --check
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/admin_version_regression.py --mirror /path/to/china-law --check
lake build CnLaw.Generated.AdminVersionRegression
```

Offline checking replays retained fragments and checks the version pairs and generated files. A full mirror check reconstructs all three outputs and compares bytes. Use `--mirror /path/to/china-law --write` to regenerate. JSON indices `pair`, `atom` and `offset` count pairs, comparisons within the fragment and decoded Unicode characters within the file respectively, starting at zero.
