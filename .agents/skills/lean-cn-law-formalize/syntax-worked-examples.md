# 句法、拆词和复句：作者示例

## 先运行一个完整条文

[最小示例](../../../tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean)：首次构建会装载固定版 Linglib 及其传递依赖；需要联网或同提交、同工具链的可信缓存。冷工作区先运行 `lake build CnLaw.Kernel.Syntax.Article CnLaw.Kernel.Syntax.Source.EditionRegistry`，再运行 `lake env lean tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean`。先看版本登记、原文树、词节点的有类型值和同一条文生成的法源，再按需求阅读下面的结构。示例法源为人工夹具，实际条文复用已登记的版次，不另造版次。

## 定稿前交叉核对

- **对照法源核句界。** 逐句核对原文和版次。一个原句只登记一个 `| S … source …`；逗号、分号先在原句里分析，不为编译方便另登记为一句。
- **列候选并比较。** 用「原文片段｜挂接对象｜依据｜取舍」做短笔记。例：「依法办理登记、备案。」里，「依法」可能统摄两个事项，也可能只限定登记。这里两项共用「办理」，且「依法」在谓语前，更支持统摄两项；顿号分开事项，本身不决定「依法」的范围。
- **查术语和辨词法可与句法并行。** 先查当前完整词组：若查到适用的「工人阶级」，就在该短语层引用，不再拆「工／人／阶级」；仍检查整段修饰谁。只对不能复用的词组检查内部是否有独立作用，必要时拆分。例中「依法」内部有「依」和依据「法」，而「备案」不因是两个字就拆成两个动作。拆开后回到树上，确认整个「依法」仍挂在涵盖「登记、备案」的层级，不能只靠文字说明它统摄两项。若拆分产生新候选，重新用原文比较。
- **定稿前对照草图和正式树。** 有依据的结构分歧在最小受影响节点登记 `syntaxCandidates`，注明理由并复用原节点；分不出高下就记待核。法律解释另登记来源、范围和区分证据。重拼同版原文（含标点）并运行标注检查；标注通过不等于句法或法律解释正确。

## 词组何时拆，术语何时保留

在该术语的定义处，「工人阶级」的中心是「阶级」，「工人」限定是哪一类阶级；其中「工」提供身份限定，「人」提供对象类别条件。把作用画在树上，保留整段「工人阶级」的术语出口与成员解释，不为「工」和「人」各复制一套成员模型。反过来，如果按字拆开不能指出新的中心、修饰、量化、并列或解释分歧，就先保留术语整体，不拿拆得细当成分析得好。实际写法见[第一条的工人阶级节点](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean)。

以下是用于解释结构的片段，不是独立可编译入口；实际作者语法以当前完整夹具和正式条文为准：

```lean
(| NOUN
  | NOUN .adjunction
    | NOUN "工"
    | NOUN "人"
  | NOUN "阶级")
```

## 在一棵树里表达分句

人工例句「经批准，机关应当登记。」的条件是「经批准」，焦点是「机关应当登记」。逗号保留在同一棵树，条件和焦点是同一支配节点下的两个子树。正式条文在唯一的 `| S … source …` 内标注这个结构：

```lean
| VERB
  | S .conditional
    | ADP "经"
    | VERB "批准" =>
        model approval : ObjectId := ⟨"fixture.approval"⟩ =>
          { explanation := "批准是此处所需证据。" }
  | PUNCT "，"
  | VERB model registrationRule := NKind.duty
    | NOUN "机关"
    | AUX "应当"
    | VERB "登记" =>
        model registration : ObjectId := ⟨"fixture.registration"⟩ =>
          { explanation := "登记是义务的行为内容。" }
```

`.conditional` 明确条件关系，支配节点的实际直接子树给出支持与焦点端点；作者不需要再写 `withClauseLink` 的位置编号或重复 `condition`。只有唯一明确的有类型谓词才能自动成为条件；多个可能谓词要求明确组合或语义选择。焦点上的规范效果与实际行为绑定共同生成规则，查询按实际节点论元读取证据。普通定语、宾语、说明或目的从句不能因为句型而默认成为法律适用条件。

实际的第037条第二款采用同一机制，保留三条择一授权路径和独立执行条件。由 [通用作者夹具](../../../tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean) 与 [共用查询夹具](../../../tests/fixtures/authoring/syntax/SharedAdjunct.lean) 验证生成规则、实际查询、同一行为不同主体、错角色及反向挂接。低层 `withClauseLink` 只供构造和测试实际节点，不应要求正式条文重复手写位置。

## 具名从句的直接论元

对于有明确且唯一的主语、谓语、宾语的直接从句，`as` 可以直接命名这一框架，不再手写三元组：

```lean
| S as frame
  | NOUN "target" .obj =>
      model target : ObjectId := ⟨"fixture.target"⟩ => { explanation := "宾语。" }
  | NOUN "agent" .nsubj =>
      model agent : ObjectId := ⟨"fixture.agent"⟩ => { explanation := "主语。" }
  | VERB "act" =>
      model act : ObjectId := ⟨"fixture.act"⟩ => { explanation := "谓语。" }
```

由真实语法标记派生 `frame.subject`、`frame.predicate`、`frame.object`；即使改变词序也不会改变论元绑定。这只是直接句法框架，主语不总是法律行为人，不能自动解释为权利、义务或个案事实。嵌套、多个候选、缺失论元和不同版次变更仍须依实际结构解决，不能靠顺序猜测。通用夹具同时验证固定与保留版次的框架及错挂接。 对于系词句，在系词标 `.cop`、主语标 `.nsubj` 或 `.csubj`；同一角色定位器会把两个实际语义操作数交给明确的模型构造器（如 `PropertyAttribution.mk`），而不是把系词绑成一个拼接函数。 对直接名词修饰（如 `.amod`、`.nmod`、`.compound`），中心词和修饰项依角色供给属性模型；对于 `.xcomp` 或 `.ccomp`，区分内容与支配谓语，保留作者选择的解释构造器。共同角色定位器也用于版次已选定、内部构成稳定的短语；「等」「的」等纯结构词不再手写拼接函数，不因此把开放范围或内容从句机械转成条件。 词组在同一层可同时 `export_term` 与绑定类型化模型；术语出口不是额外的语义操作数。对嵌套的「的」字修饰，按实际语法层级逐层组成属性关系，不再给「的」绑定二元函数，也不在整句重新拼一次关系。 对同一生效窗口内的嵌套组合，父节点直接消费已按实际树验证的子节点模型；只在有该版原文时生成父模型，不再平铺或重复读取子节点的词锚。量词如「全体」以 `.det` 标注，其独立量化含义由有类型模型解释，不自动断定个案成员身份。 词节点也继承所属短语的生效窗口；跨版次读取其出现与缺席，不为得到一个可选值另造重复的短语模型。

## 让条件真正参与模型

人工例句「凭证齐备且在有效期内，机关受理申请。」里，分别声明两个东西：**条件判断**和**主体、行为、对象组成的关系**。只登记三个标识，还不能回答「哪一个机关、以什么关系、对应哪一类事项」。

正式树只写一次。把两个实际条件、主体、动作及对象分别绑定于所在节点；通用条件和关系读取根据实际角色、源及时间推导，不要求作者写 `FactStatus.and` 或手写含时效的关系组装函数。具体独立语义若仍需显式选择，说明证据并查当前通用接口。

[关系夹具](../../../tests/fixtures/authoring/relations/AuthorRelationExample.lean) 验实际普通枚举、关系与来源；夹具中的低层构造或历史兼容示例不应照搬为正式作者写法。用同一真实事实改变一个角色、来源或条件，确认最终实际查询响应；不得凭语法臆断已授权、已发生或已履行。

## 冷工作区先查术语

没有编译产物时，可以不启动 Lean，先定位可能已有的写法：

```sh
python scripts/query_terminology.py --source-search '民主集中制'
```

结果只是源码线索；未命中不代表没登记，尤其是拆段导出或不同写法。若已有可信来源（例如同一提交成功 CI 上传）的全量 `terminology-index` 产物，解压后可直接查：

```sh
python scripts/query_terminology.py --index /path/to/terminology.json \
  --require-full-at "$(git rev-parse HEAD)" '民主集中制'
```

此命令校验产物声明的提交、全量范围和清洁状态，不为来历不明的产物背书。新登记、改名和新增竞争解释仍按[术语准入](SKILL.md#术语先查再复用或导出)做全量对比；局部索引不能替代它。确实没有可复用的全量产物时再运行 `python scripts/query_terminology.py --refresh`。


## 从一个相同结构的实条开始

第三十六条适合对照多款、并列禁止与证据不足；[条文文件末尾的回归](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean)展示当前实际版次与结构验证。检查附着关系见[第三条文件末尾的嵌入回归](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/003-StateOrganization.lean)。
逐条测试沿用独立 Lean 文件的写法，先导入条文模块，再写断言。把测试放在条文文件末尾的 `/- CNLAW-EMBEDDED-TESTS` 和 `CNLAW-END-TESTS -/` 之间，两个标记各占一行。
验证器按实际 EOF 测试标记自动发现全部法律模块，无需登记条文或依赖清单。
可以单独运行这组测试；此入口先从实际测试导入解析并构建本仓库依赖。

```bash
python3 scripts/verification/embedded_article_tests.py --verify CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/036-ReligiousFreedom.lean
```

有现成的法源绑定机关类别可直接用；若无已导出术语，
不为了索引重建机关。复用身份不等于复用职权。词节点附加范围用 `scopeFacets`，短语用 `scope`。

## 隔离快照预检

没有远端基线时，在改动前保存快照提交 `BASE=$(git rev-parse HEAD)`。改完运行
`python scripts/author_preflight.py --base "$BASE" <修改的条文和测试路径>`。只核验局部改动；
不能替代有目标基线的 PR 检查，也不证明全仓术语没有重名。


## 检查条件有没有接进最终查询

选实际条件夹具或实条回归，固定主体、时点与其他事实，逐项改变原文限定：成立、明确否定、缺证。再换主体或来源验证不串证；预期从原文独立写。隔离副本中改动一个真实条件或挂接，使错误版本仍可编译但最终判断不正确，确保原回归拒绝。析取组逐项单独成立，其他明确不成立；独立析取组交叉覆盖有效组合。全成立的正例不能发现漏项。恢复后验证正确结果，不提交变异。已有任意事实定理覆盖的机械枚举不再重复。

## 非默认句法与可选推理

`syntaxCandidates` 在分歧节点登记。以当前挂接为 `fromTargets`，备选挂接为 `target`；一个修饰组对应一个当前目标。检查在树与版别选定后运行：定位到原树的词段，无需复制正文，不允许重复、重叠、跨版缺失或只换名不换挂接。候选保持非默认。

结构成立不等于已有法律模型。采用当前节点的候选与竞争解释接口，同行的实际作者例见宪法第一条以及 [新旧架构的 Case 入口](architecture-and-interop.md#应用衔接竞争解释和-case)。若不同挂接改变法律判定，必须给出同版同来源同事实的分歧证据；无法确定就标未核。不要依据历史 `ClauseTree.selectSyntaxModel` 接口实现新规则。
