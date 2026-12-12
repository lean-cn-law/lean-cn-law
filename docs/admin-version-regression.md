# 行政法规相邻版本数值回归

[逐项结果](../reports/admin_version_regression.md) · [数据](../results/admin_regs/version_regression.json) · [English](en/admin-version-regression.md)

## 哪些事实会改变结果

《国务院关于经营者集中申报标准的规定》第三条第一款两项都要求至少两名参与者各自的境内营业额严格超过门槛。另须满足全球合计或境内合计任一门槛。按已核定的上一会计年度营业额比较，单位为亿元人民币。

|版本|全球合计超过|或境内合计超过|至少两名各自在境内超过|
|---|---:|---:|---:|
|[2018 年 9 月 18 日修订本](https://xzfg.moj.gov.cn/mobile/law/detail?LawID=282)|100|20|4|
|[2024 年 1 月 22 日修订本](https://www.samr.gov.cn/fldes/jyzjzsbxbz/art/2024/art_eb4235b9a196486c8df15c7a61d51744.html)|120|40|8|

两家经营者各有全球 60 亿元、境内 20 亿元营业额。旧版达标，新版两项合计都恰好等于门槛。任一家多一分钱境外营业额，全球合计越过门槛。多一分钱境内营业额，两项合计都越过门槛。

[经营者集中模型](../CnLaw/Semantics/Economic/MarketRegulation/MergerNotification.lean) 对任意长度的参与者名单证明，达到新版数值标准必然达到旧版标准，并完整刻画退出范围。参与者身份、去重、行业计算口径与期间由外部核定。未核定、少于两名或任一境内额高于全球额时返回 `none`。2024 年版第四条规定的另行要求申报情形不在第三条数值判断中。

## 两组历史异文待复核

|历史定位|国家行政法规库历史页|同一时期的另一政府来源|复核理由|
|---|---|---|---|
|《中华人民共和国烟草专卖法实施条例》1997 年 7 月 3 日发布本第六十条，2013 年首次修订前|[司法部页面](https://xzfg.moj.gov.cn/front/law/detail?LawID=1185&Query=)列下限 50%、上限 10%|[北京市政府转载](https://www.beijing.gov.cn/zhengce/zhengcefagui/qtwj/199707/t19970703_780539.html)列下限 5%、上限 10%|按前一组数字，任何正进货总额都没有同时满足两端的罚款额。|
|《中华人民共和国船舶登记条例》1994 年 6 月 2 日发布、1995 年 1 月 1 日施行本第五十条第三项，2014 年修订前|[司法部页面](https://xzfg.moj.gov.cn/front/law/detail?LawID=1329)列上限 200000 万元|[商务部转载](https://policy.mofcom.gov.cn/claw/clawContent.shtml?id=38517)列上限 200000 元|相差一万倍。|

两项都需回查国务院令原件、同期国务院公报和勘误。现有证据可以确认不同来源的数值差异。暂不据此认定历史立法瑕疵或修法纠错，也未计入深度精证发现表。

## 范围与复现

1. 读[版本锁](../corpus/catalog/admin_regulations_lock.json)中每个正文提交的条文和全文文件。按同目录中相邻版本比较，跳过末尾废止事件。目录、序言和附件不进入搜索。日期取锁内 `in_force`，仅作版本标签。
2. 按句号、分号和换行切分。去掉能识别的比较式中的数词后，其余字符必须完全相同，且在两版分别只出现一次。允许条号移动。单侧出现和多重匹配分别计数。条件改写、拆并、未识别表达式可能漏检。
3. Z3 在非负整数域最小化使两版原子比较结果相异的输入。货币精确到分，时间用原单位的整数个数，百分数仅用整数百分点。相邻闭区间上下限倒置另以实数求解。单端点变化不能单独证明整段罚则、时间计算或最终法律后果变化。
4. [通用证明](../CnLaw/Kernel/ThresholdChange.lean)与[生成证书](../CnLaw/Generated/AdminVersionRegression.lean)核验全部保留行的最小输入、真值及完整差异区间。证书还将经营者集中四处数字与独立模型核对。原文定位、切分和语义解释仍须核查。

在仓库根目录运行，镜像可用含完整历史的本地 Git 仓库。无需切换其工作树。

```sh
python -m pip install -r scripts/search-requirements.txt
python scripts/admin_version_regression.py --check
git clone --no-checkout https://github.com/lexifina/china-law.git /path/to/china-law
python scripts/admin_version_regression.py --mirror /path/to/china-law --check
lake build CnLaw.Generated.AdminVersionRegression
```

离线 `--check` 重放保留的文本片段、数值、版本对和证书，不能检测所有遗漏。带镜像检查从历史正文重建并逐字节比对三个产物。更新生成器后用 `--mirror /path/to/china-law --write` 重建。JSON 的 `pair`、`atom`、`offset` 从零开始，分别指版本对下标、片段中的比较条件下标、原始 UTF-8 文本解码后的字符位置。
