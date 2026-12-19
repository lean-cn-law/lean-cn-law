# Linglib 可选试点：宪法第一条

本工具不改变主仓库的 Lake 依赖，也不参与默认构建或 CI。讨论见 [#2188：Linglib 与规范系统分析如何衔接](https://github.com/lean-cn-law/lean-cn-law/discussions/2188#discussioncomment-20442188)。试点只执行本地 Lean 代码，不引入外部语料或模型权重，也不向外部服务发送条文。

- 第一款：用 Linglib 依存图检查给定的词与边能否组成与原文一致的有根树；用 Lean 的类型检查验证两种组合范畴语法推导，证实同一个词序可以对应不同的修饰归属。候选树是人工给定的，不是自动分词或自动法律解释。
- 第二款末句：用 Linglib 的全称量词和规范情态分开表达主体、制度对象、禁止关系；证明这些范围彼此独立，并区分实际发生与规范允许。这里的合规情形是调用方输入；不能用空集代表资料缺失，也不能据此认定具体案件。
- 脚本核验仓库中的 1982、2004、2018 三份固定文本中第一款的确切内容，只允许条号后使用原文件的半角或全角空格。这不是完整的宪法版本或条文生效时间核验；还未接入正式的解释登记、时点选择或复核界面。

## 运行

用单独目录取得 Linglib（Apache-2.0）。这里固定的是实际测试过的提交，工具链为 Lean 4.36.0；不用整库的默认构建目标：

```sh
git clone https://github.com/linglib-community/linglib.git /path/to/linglib
git -C /path/to/linglib checkout --detach 38d5d882a15ffb8c6158692683228daed20533ab
bash tools/linglib-pilot/run.sh /path/to/linglib
```

脚本只构建指定的四个 Linglib 模块与其编译依赖。测试使用已有 Mathlib 缓存，未测新环境首次下载安装耗时。源码中的词表是第一条试点输入，通用检查不按条号或词面作特殊判断，也不会写入正式法律模型。


## 检查正式声明，而不是重复录入试点词表

```sh
bash tools/linglib-pilot/run-compiled.sh /path/to/linglib
```

此入口从 `article1` 机器生成的 `reviewProjection` 读取实际句法；不维护另一份词表、结构边或版本名单。检查器验证法源标识不重复、图确实是一棵有根树、叶节点按顺序还原引文。发生差异时以法、版别、条款和句子键定位失败，不改选候选。树中的边仅表示短语包含关系，不假装是已经推导出的中心词依存边。它不会决定某个法律解释是否采用，也不会把旧的 CCG 试验候选发到前端。

To inspect the original text at every level without copying it into Lean, render
the compiled projection with:

```sh
python3 tools/linglib-pilot/show_source_tree.py compiled.json
```

This displays slices of the bound quotation in tree order. It rejects invalid
alignment rather than guessing a missing span; it is a reader view, not an
independent check of the corpus or a decision between alternative attachments.

To check the generated comments beside the sentence and phrase lines of every
`formalized_article` command in tracked Lean sources,
run `python3 tools/linglib-pilot/article_layer_advisory.py` after building
`CnLaw.Syntax.Article`. Use `--fix` to
refresh those comments, or pass source paths to check a subset. Missing or stale labels are advisory only and never
supply evidence for the independent corpus check.
