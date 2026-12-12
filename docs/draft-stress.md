# 立法草案压力测试

[English](en/draft-stress.md) · [命令行程序](../scripts/draft_stress.py) · [劳动合同法结果](../results/draft_labor/report.md) · [合成分段表示例](../results/draft_schedule/report.md)

## 运行

在仓库根目录安装锁定的 Z3 依赖。用 `--before` 和 `--after` 指定两份完整的 UTF-8 法律正文。用 `--title` 指定要回查的全国性法律。用 `--schedule` 指定一组新旧分段函数，既可单独使用，也可与正文同时输入。

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/draft_stress.py --title 中华人民共和国劳动合同法 --before corpus/labor_contract_law_2007.md --after corpus/labor_contract_law.md --out results/draft_labor --check --verify-lean
python scripts/draft_stress.py --schedule scripts/tests/fixtures/draft_schedule.json --out results/draft_schedule --check --verify-lean
```

分析自己的草案时，换成自己的文件并将 `--out` 指向新的独立目录，去掉 `--check`。程序写入 `report.md`、`result.json` 和 `Replay.lean`，覆盖目录中同名产物。`--check` 从输入重算并逐字节核对这三个文件。`--verify-lean` 通过项目指定的 Lean 版本重放全部命题，逐项核对公理白名单。运行成功表示完成计算和所选检查，报告中仍可能有冲突。零条命题表示本次没有可重放的算术判断。

## 引用范围和重编号

[反向索引摘要](../results/draft_references_summary.json)核对了固定镜像中 300 部全国性法律和 584 部行政法规的来源目录。按条号展开后，3,137 行中有 885 个显式条号、4 个区间中间条号和 2,248 个仅对到名称的提及。1,006 行的目标在这 884 份目录之外，含历史法规以及其他使用书名号的名称。请以 `target_in_catalog` 区分。镜像《海上交通安全法》第 113 条文件仅有标题，缺失正文未纳入引用提取。运行 `python scripts/draft_references.py --check` 可离线核对摘要、来源和分类。核对来源完整性需使用镜像。

司法解释的[历史条号对照](../scripts/edition_links.py)在同文异号时同时列出原引文条号和建议定位。JSON 中前者标为 `historical_number_only`，后者为 `historical_text_match`。两行代表同一个来源的两个核查位置，保留原始 `printed_article`、建议 `aligned_article` 和版本核查状态 `edition_status`。须回查引用当时的版本及上下文。其他法律和行政法规按固定镜像条号查找，历史错位仍可能漏检。

法律、行政法规和司法解释中只提到法名的记录也随改动列出。司法解释的 `named_only` 行在 JSON 中使用空条号，不能视为解释已经处理了某个具体条文。相邻的多单位时长或金额（如一年六个月、一元五角）跳过，避免把其中一段当作完整门槛。请单独核查复合量、届满时间和起算方法。

## 正文对照和影响范围

- 支持纯文本与 Markdown。每条以独占行的条号或“条号、空白、正文”起始，如 `第一条之一`。章节标题与条号须分行。新旧稿采用相同范围。标题、前言、附件和修改决定请与条文正文分开，按整合后的拟议文本输入。重复条号、空条文和含混条首会报错。
- 对新增、未见、文字变化及删除标记分类。比对去掉行首尾空白和空行后的正文，记录起始行号。如果旧文和新文各自唯一且完全相同，标注疑似移位。拆并条文、交叉重编号和遗漏仍需逐项检查。
- 使用[反向索引](../scripts/draft_references.py)和[司法解释条号证据](../scripts/judicial_links.py)定位法律、行政法规和司法解释的显式引用，另检查新稿中紧随“本法”“本条例”“本办法”“本规定”的单条自引。通过 `python scripts/draft_references.py --mirror /path/to/china-law --check` 重建核对法律和行政法规索引。固定快照只能提示哪些引用需要检查，无法恢复历史时点的完整适用网络。请分别确认原文、效力状态、条号变迁及引用目的。法名级引用单列，零命中不能推出没有下游影响。
- 数值核验按同条、同单位、局部文字唯一匹配。支持明确的金额、人数、年龄、整数期限、整数基点（1% 等于 100 基点）等比较。Z3 寻找最小非负整数差异输入，Lean 检验完整半开差异区间。显式相邻的上下限还会检查整数域是否为空。金额单位为分，期限不换算，百分比的整数格点检查不能排除小数可行解。
- 输入摘要和 Z3 版本随结果保存。JSON 中 `changes` 含正文和起始行，`comparisons` 内 `start` 和 `end` 为条内规范化文本从零开始的 Unicode 字符半开区间。未配对的已识别条件见 `unpaired`。复杂复式条件、例外、非标准数字和未识别句式需回读。证书覆盖提取出的算术判断。

**真实回放。** 对照[《劳动合同法》2007 年通过本](https://jlsi.jl.gov.cn/zcfgjjd/zhl/200805/t20080522_7155100.html)（2008 年 1 月 1 日施行）与[2012 年修正本](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/bgt/art/2023/art_0abfdd261c03417b949df19d869add8d.html)（[修改决定](https://www.sz.gov.cn/cn/xxgk/zfxxgj/zcfg/content/post_8965212.html)，2013 年 7 月 1 日起施行），定位第 57、63、66、92 条。第 57 条的注册资本下限由 50 万元提高至 200 万元。第 92 条每人罚款的两个端点各有变化，适用主体、处罚前提也有改写，须另核具体事实。

## 检查分段表

[示例 JSON](../scripts/tests/fixtures/draft_schedule.json) 含 `unit`、`before` 和 `after`。每张表是非空数组，每档给出整数起点 `first`（含）、整数终点 `stop`（不含，`null` 表示无上限）、整数 `slope`、整数 `offset` 和正整数 `divisor`。对非负整数输入 x，输出为

```text
floor((slope * x + offset) / divisor)
```

每档直接描述要检验单调性的量，例如税后收入。请独立核对公式和取整口径。程序先列出缺口与重叠，遇到无唯一输出的表会暂停该表求值。对有效表检查全部档间交界、每档内部下降的首处输入，以及同一输入下新旧输出第一次不同的位置。合成示例把档间补偿项移除，输入从 9,999 分增加至 10,000 分时，新表输出从 9,699 分降至 9,000 分。
