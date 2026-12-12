# 司法解释中的历史条号

[English](en/edition-links.md) · [定位变化表](../reports/edition_links.md) · [历史条文索引](../results/edition_links/alignments.jsonl) · [条号初筛](judicial-links.md)

## 为什么要找旧版正文

[2022 年修正的民诉法解释第 351 条](https://ipc.court.gov.cn/zh-cn/news/view-6228.html)涉及申请司法确认调解协议，引用民事诉讼法第 201 条。对照[2021 年修改决定第十五项](https://nx.jcy.gov.cn/hyxy/ajjj/202112/t20211227_606906.html)和[2023 年修正本](https://ipc.court.gov.cn/zh-cn/news/view-6231.html)，旧第 201 条的正文可定位到新第 205 条。新第 201 条涉及民事行为能力。只看条号会把这条解释列在不同的问题旁边。

报告按引文位置计数。新旧条号都在同一候选内记为保留，只有旧号在内记为移出，只有新号在内记为移入。候选与原引文始终保留。草案工具分别显示印刷条号和同文位置，便于回查。

## 比对规则

1. 从固定树中取镜像标为有效、事件日期早于主法版本标签的明引。法名、表格、区间中间条号和其他历史树另在原始索引中保存。解释的版本日期用于检索，某一句的实际写入日期可能更早。
2. 读取固定镜像中有明确起止日期的全文补录记录。对[目录迁移](https://github.com/lexifina/china-law/commit/2b03041460d20bbafdfcc1c49c8e31916047fcc1)前的拼音目录，按路径表及相邻两次普通立法事件的 `In-force` 建立区间，从生效日到下次生效前一日。只取可唯一确定的最窄区间。未从 Git 提交时间推定效力。历史条文以索引所列提交的实际文件为准，后续逐文件勘误、过渡规则、局部失效和不同解释版本的适用仍须复核。
3. 保留增设条号。移除条号标题和正文空白，保留标点。删去标记或不足八个字符的正文不匹配。按 SHA-256 在同法固定版查找唯一相同的正文。多处相同、无法同文定位和无版本窗口分别列出。匹配相同文字只产生复核位置。
4. 机器索引按法律、版本窗口和旧条号分组。`citations` 为[司法引文文件](../results/judicial_links/citations.jsonl)中从零起算的记录下标。有版本的行可按 `commit:old_path/old_file` 查旧文，按固定提交与全国骨架目录中的 `new_file` 查同文目标。

## 复现

在仓库根目录执行。需要[完整历史镜像](judicial-links.md)。更改引文解析后先重建原始引用，再重建版本和草案结果。

```sh
python scripts/judicial_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --mirror /path/to/china-law --check
python scripts/edition_links.py --check
```

最后一条仅核对已存记录与报告的内部一致性。将前两条的 `--check` 换为 `--write` 可重建。
