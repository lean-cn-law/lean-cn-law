# 两高司法解释与主法的条号对照

[结果和复核入口](../reports/judicial_links.md) · [机器索引](../results/judicial_links/) · [English](en/judicial-links.md) · [24 项逐项初读](judicial-triage.md) · [历史条号](edition-links.md)

## 查一条候选或一部法律

在仓库根目录运行。候选查询会同时返回主法版本标签、两组关联及镜像定位链接。主法查询接受全名、简称或全国库编号，仅返回固定树中的条号关联，保留已废止等状态。

```sh
python scripts/judicial_links.py --candidate 18e8d539d02d
python scripts/judicial_links.py --law 民事诉讼法
python scripts/judicial_links.py --check
```

候选 `18e8d539d02d` 关联民事诉讼法第 201 条。[对照两版正文](edition-links.md)可见，解释第 351 条所引旧第 201 条对应新第 205 条。仅匹配编号不能确认解释已经处理了候选所述问题。

## 复核顺序

候选的 `article_keys` 按基本条号和插入后缀成对给出。候选 `7787f7ed5987` 的数字数组只保留 37，经标题及引文核对，定位到刑法第三十七条之一，用 `[37, 1]` 区分第三十七条。法条并列和“或”“或者”均逐项检索。候选与骨架的版本日期不一致时，`edition_mismatch` 单列待核，暂停进入优先组。

1. `direct` 只取镜像标有效且日期不早于对应主法版本标签的显式同条引用。条号取[全国法律骨架](../CnLawNational/S/)的实际编号，增设条号与本条分别匹配。只有条号相同的候选才进入此组。人工继续核对款项、主体、条件、例外、效力及司法解释权限。
2. `other` 保留同号但日期较早、效力待核、历史版本、旧版提示或范围展开的记录。一个候选可以同时有两组记录，统计时优先计入第一组。
3. `no_article_link` 表示未找到可定位的同条引用。未明引、跨句转引、法名缩略、条文拆并和历史改号均可能漏检。没有证据支持自动排除此组或确认缺陷。

## 如何复现

两个劳动争议解释的序言列有劳动争议调解仲裁法全名，正文共 14 处在条号前使用“调解仲裁法”。文内未见明确的简称声明，这些位置留待人工核查，既不自动挂接到劳动争议调解仲裁法，也不按词尾归入仲裁法。

《确定罪名的补充规定》首件至第七件的序言中有“刑法条文”和“罪名”表头。仅在目录名和这两个列名同时匹配时，另读表内行首及 Markdown 标题里的刑法条号，保留插入后缀，跳过括号中的修正案条号。恢复的 127 处位置标记为 `offence_table`，仅作为其他证据。第八件采用正文直接明引，沿用普通引文处理。

完整镜像检查直接读固定 Git 对象，支持无工作树检出。先下载历史，再运行下列命令。更新生成器后以 `--write` 替代 `--check` 重建。

```sh
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/judicial_links.py --mirror /path/to/china-law --check
python -m unittest discover -s scripts/tests -p test_judicial_links.py
```

- `sources.jsonl` 以仓库内路径和 Git 目录树对象去重。逐提交读取司法解释目录的变更后版本，保留固定树和额外历史树。删除目录的事件不产生正文。仅废止公告单列。镜像的 `In-force` 字段记为事件日期，更正提交沿用最近非更正提交的状态标签，日期不一致时归入待核。统计截止标签为 2026-12-12。效力仅据镜像元数据初筛，须回查有权机关发布的版本和局部废止情况。
- `citations.jsonl` 扫描逐条文件、全文、序言和附件，常规扫描排除目录、README 和 Markdown 标题，罪名表格按上文另读。识别书名号内法名及部分有明确前文的裸法名，要求条号在同一行。并列条号逐个记录，可靠区间按骨架展开，款项只留在原引文中。按来源、文件、行号、引文及目标去重。`target_exists` 仅表明编号存在。`retired_title` 以仓内废止登记为准，提到旧法也可能用于过渡、回溯或废止说明。
- `candidates.jsonl` 对[393 项留存候选](../reports/national_300_semantic_audit/survived_candidates.jsonl)逐项保留结果。`direct` 和 `other` 对应引文文件从零起的记录下标，引用的 `source` 对应来源文件从零起的记录下标。原文行号从 1 起。
- 无镜像的 `--check` 复算条号、保留引文、候选分组、摘要和报告。重检来源完整性及原文位置须使用 `--mirror`。索引服务于候选复核和草案下游影响检索，正式授权、上位法登记及司法解释的实体判断需要单独核验。
