# 按版次复核一条法律

顺序复核宪法第 1 至 48 条时，每条按下列步骤留证。记录到条、款、句和原文片段，注明哪些是人工判断、哪些有可运行的检查。下列清单不会由 CI 自动完成。

## 先核结构

1. 运行 `python3 corpus/constitution-history/reconstruct.py --article 1`，把各版的句界、顺序和标点与 `article1.reviewProjection.sentences` 逐一对齐。1982、1988、1993、1999、2004 年各三句，2018 年第二款在禁令前新增一句。不得将旧版末句按新版句序硬配。
2. 逐层画出中心与直接子项，标出连接词、标点、共享修饰语、条件、例外、否定、数量和指代的范围。第一款「工人阶级领导的、以工农联盟为基础的」在当前读法中共同限定「人民民主专政」。另有直接限定「国家」的候选，保留原节点的理由和适用边界。区分读法与法定结论。
3. 第二款末句「禁止」支配整个行为从句，「任何」覆盖「组织或者个人」两支，「社会主义制度」回指款首。2018 年「最」限定本质程度，不据此推定唯一。逐版查同词是否改义，尤其不要把新增的党的「领导」直接当成第一款的工人阶级领导。

## 复用与词义

先按[术语查询](SKILL.md#术语先查再复用或导出)查同版前文、定义和解释。用 `python3 scripts/query_terminology.py --law cn_01_001 --edition 2018-03-11 --before-article 1 工农联盟` 只能查更早条文。同句还要回查「工人阶级」的身份节点。逐版核对整词所指、成分关系与解释扩展。

[第一条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean)中，「以……为基础」的宾语是整个联盟。「工」「农」并列限定同一中心词，分别复用工人身份和农民身份。检查 `allianceComposition` 两个字段及其主体是否进入句模型和基础关系。不能从简称推出具体成员、全员参加或排斥其他参与者。仅在上下文、法源或判别用例支持时细分有实质作用的成分。

## 核对依赖和反例

- 分开记法源明示转引与代码引用。运行 `lake env lean --deps <文件>` 查直接导入，再查 Lean 环境的 `header.moduleNames`、`getModuleIdxFor?` 和相关声明值的 `getUsedConstants`。核对实际 `export_term` 与 `use_term`，用[作者预检](semantics-architecture-ref.md#作者预检参数)检查索引和导入环。第 11 条用的 `marketEconomyTerm` 在第 15 条导出，第 28 条用的 `nationalSecurityTerm` 在第 40 条导出。保留旧全名不会改变导出位置。不要据此补反向导入。遇到无法安全拆开的依赖，记录路径和理由，保留待核。
- 先构建生产模块，再提取并运行条末测试。在隔离副本中每次只改一处生产声明，保留原文和测试。第一条把 `foundationRef` 中的 `shape.regime.id` 换成 `shape.ideology`，或把 `allianceComposition` 第二个身份换成工人身份。两次生产模块均可编译，前者应在修饰对象断言失败，后者应在联盟成分断言失败。导入失败和语法错误均不算抓住变异。

```sh
lake build 'CnLaw.Semantics.Constitution.«1-GeneralPrinciples».«001-StateNature»'
python3 scripts/verification/embedded_article_tests.py CnLaw/Semantics/Constitution/1-GeneralPrinciples/001-StateNature.lean | lake env lean --stdin
```

最后逐条追踪主体、条件、证据和时点如何改变模型输出，分别检查成立、否定、缺证。列明每版尚无绑定或未经比较的关系。同版独立 Norm 对照分别记 `agrees`、`differs`、`unavailable`。缺比较器或缺记录时保留原句和原因，不能从句法一致、样例标志或局部测试推定全条通过。

## 条文沿革

`retained_from … through …` 选出登记版次，含首尾。条文上的范围是句子的默认值，句子另写范围时按句子的声明选版，词和标点的起止版紧跟节点。没有 `through` 时只沿有窗口证据的连续版次选择。范围本身不证明某个解释适用于全部版次。

句内新增只标在发生变化的节点。[第四条第一款第二句](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/004-EthnicRelations.lean) 的两个顿号各写 `| PUNCT "、" through .amended2004`，新增性质写 `| ADJ "和谐" .conj retained_from .amended2018 =>` 后接原有词模。未写的一端取句子的版次边界。范围颠倒、端点超出句子或窗口缺证均不能当作节点缺席。有完整逐版句子索引时，在对应的 S 节点用 `source ({ conclusion := …, scopeNote := …, value := … })` 写解释和组合。内核从同条其他句的法源锚点取唯一条号，按登记版次和当版节点查唯一原文。缺锚点或冲突先核原有地址。缺文、错版或重文检查档案，禁止手传索引、猜条号或按年份重写模型。把同类型并列词放在 `collect_selected qualities` 下，由内核依树序收集该版实际存在的词。用 `bind_selected` 组合本短语内的词、子短语结果及同节点先前的绑定。跨支组合放到共同父节点或句首。把 `groups` 从“各民族……关系”移到“合法的权利和利益”下，内核会拒绝读取另一支的 `community`。句首只组合语义结果，不手写查版、逐词读取、可选名单或年份判断。不能把缺少法源解释为词项缺席。

回归要检查早期三项、2018 年四项，互换两版的树必须失败。再把权利和利益的持有人从少数民族错接到各民族，字面不变也应被拒绝。只有固定原文的款位顺移时仍用 `locate_sources`。

[第七条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/007-StateOwnershipEconomy.lean)两句都改过，不能借用固定句锚点。先核对完整条文是否已由归档生成器纳入逐句索引。仍用 `source`，内核用当版句树的精确原文在登记档案中定位。各版各句必须唯一指向同一条；缺失、重号、同文多址或跨条改号时不能直接套用。改号须另核沿革和法源。

在分版短语根写 `through .amended1988 collect_selected operated` 或 `retained_from .amended1993 collect_selected owned`。整支不生效时集合为空；当版生效的集合不得为空。按语义核成员顺序、数量及配对，例如每版只能有一个经济主体和对应中心词。用重叠、漏版、错主体及颠倒“巩固和发展”的反例验证。

整支分版且各词类型不同，像[第八条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/008-CollectiveEconomy.lean)的「农村中的」，在短语根用 `retained_from .amended1993 bind_selected ruralRange := (qualifyRange (withinArea ruralContext))`。生效版须读全本短语内各词，结果为 `some`，旧版整支缺席才返回 `none`。这里仅支持直接绑定词，不嵌套另一组选择。独立检查 1993 年同时限定责任制和合作经济，1999 年起只限定后者。删掉或重复「中」「的」任一绑定，或把「其他」挂到前一组，均应使回归失败。

新增整句在句首写 `| S partyLeadership source 1 "2" inserted_from .amended2018`。它沿用 `retained_from` 的版次选择规则，但只在首版标记新增。仅从某版开始建模不表示该版新增。例中改回 `retained_from` 后原文仍可拼合，第一条的 `ClauseLineage.complete` 应拒绝漏标。作者不用在宏外再写句名或条号。

先独立核两版档案，再取两端的完整 `reviewProjection`。明确沿用同一条文时，条号变化不另造对象。原文未变时，`locate_sources` 可用 `RetainedArchive` 明写原条号、目标版键和目标条号，逐版查唯一原文。仅有同文、同号或同一法律的版次范围都不能证明延续。改义另附来源和适用范围，用相应版次的读法验证。合并、拆分本身不传递解释或证明。

跨条回归放在 [ConstitutionSourceRelocation.lean](../../../Tests/Constitution/ConstitutionSourceRelocation.lean) 这类已登记的测试中。两端各给 `LineageSide`，包括版次、独立核对的原文列表和投影。按投影顺序给原文，不能拿被测树填预期。仅当核实该版无此条时用 `some []`，缺档用 `none`，检查应失败。条号和句键由各自的树提供。在 `S` 的版次范围之后写 `lineage`。每项依次给本端版次、对端版次、本句的标记。同组各端使用同一事件名和同一关系，各写自己的路径。路径从零起算，空路径选整句。无需导入对端条文。

以下取自测试 `MixedInTree`。旧第七条的「甲」参与合并，「乙」拆到新两条，句号沿用。

```lean
  | S firstPart source 7 "1" lineage
      [(.amended1993, .amended1999, [⟨`combine, .merged, [0]⟩, ⟨`divide, .split, [1]⟩,
        ⟨`stopA, .retained, [2]⟩])]
```

- 改号且同文同树用 `.retained`，实质修改用 `.revised`，均为一对一。合并用 `.merged`，旧端至少两个，新端一个。拆分用 `.split`，旧端一个，新端至少两个。局部新增在新端用 `.inserted`，删除在旧端用 `.removed`。
- 用 `LineagePlan.fromTrees? beforeSide afterSide` 对照两版档案。每句都要覆盖，包括未改动的部分。不能同时标父子节点。整个句子新增时别再给 `inserted_from` 重复配一个事件。旧 `article_lineage` 只保留兼容测试，新条文不在宏外写关系表。
- 构建所导入模块后运行 `lake env lean Tests/Constitution/ConstitutionSourceRelocation.lean`。删掉新第十条的拆分端点后，应组不成一对多。另测对端版次错误、重复路径、类型冲突和缺档。仍需用独立清单核查是否漏交整组测试。门禁只检查已接入的回归，不判断法律解释。

## 查术语的各版出处

用 `python3 scripts/query_terminology.py --index .lake/terminology-catalogue.sqlite --require-full-at <索引提交> 法律` 查看每个声明的 `definitionHistory`。同名分列，引用另见 `occurrences`。需要指定底本时加 `--edition 2018-03-11`，按案件日期查则加 `--at 1999-03-15`，两者只选一个。日期只在生效窗口唯一且没有未知窗口时自动选版。例中 1999 年 3 月 14 日对应第五条第二款，次日对应第三款。

先核 `selectionStatus`，再读 `selectedDefinition`。版次唯一也可能只有沿用窗口，`locationStatus` 为 `unrecorded` 时回查该版档案，不把首版条号当作本版出处。声明沿用不证明解释当然适用。跨声明的拆分、合并须另查树上的沿革标记，不能按同名归并。
