# 按版次复核一条法律

顺序复核宪法第 1 至 48 条时，每条按下列步骤留证。记录到条、款、句和原文片段，注明哪些是人工判断、哪些有可运行的检查。下列清单不会由 CI 自动完成。

每个正式句在所属版次和法定款内都有一基句号。第一款第二句记作 `1[2]`，原有 `1` 仍指第一款。由正式树绑定的法源和该款的句节点顺序生成地址，再用独立档案校对全部地址及原文。构建条文后运行 `python scripts/verification/check_sentence_sources.py`。检查按版次拒绝重复、缺句、错位和额外款；同一句跨版换款或换序，分别核对各自的地址。

先查具名节点的直接调用，再查整句投影和按版返回值。例如第 095 条的 `ordinaryLocal.required` 已可供本句和测试直接调用。`ordinaryLocal.model.reading` 保存解释和法源，`ordinaryLocal.model.expected` 保存整句选出的值。移除 `required` 的 `root_field` 后，直接调用仍通过，但整句返回的结构会失去该字段。核对生成的 `model.Shape` 和按版使用者才能判断接口是否改变。术语登记不能替代这种检查。

核对引用时，先确定目标节点、版本和时点，再检查该处沿用或覆盖的解释。局部变量的字段不算句子引用。用 `shadowed` 和 `renamed` 保持记录的值相同、只改变局部名字，检查返回字段没有增加。`outerRead` 在非递归 `let` 的初始值中引用原节点，仍应识别。第 001 条中只把跨句的 `fundamentalSystem.model.expected.classification` 换成节点名会失去 `classificationRef`，迁移时须保留同文异位和错版检查。

检查中间短语时，把一端改为对另一端的重复引用，保留原文和两个输入。通用夹具 `routeParts` 经两条路径取得起点和终点，`wrongParts` 重复取起点，不能生成完整结果。第 106 条的 `comparison` 只给出比较对象，未读取“相同”的 `equalYears`，仍要显式选择整句字段。保留同一短语内的个案查询，并验证其不会被额外公开。第 097 条的 `route` 直接读取两组分层选举对象，`electionAt` 另做个案核验。第 094 条的 `duty` 与 `performanceAt` 各自读取机关、主席、负责行为和接收机关列表，必须明确选择前者。只编译条文可能仍然成功，另用 `example : accountability.model.expected.duty = accountability.duty := rfl` 检查原字段是否保留。

并列谓词的结果按分支核对。第 103 条组成和履职、第 107 条执行和管理、第 108 条领导和改变或撤销决定，各自的具名结果可从直接并列层取得。用 `paired` 和 `swapped` 验证交换两个动作后即使总体输入相同也不能自动导出。第 105 条第一处“是”的 `statusKind` 经第二分支的 `classification` 使用，第一分支的执行关系并不读取这个值。保留两个显式字段，不能只查整句的输入并集。第 014 条的 `sharedPurpose` 引用 `purposeAndMain` 表达竞争解释，不能据此合并这两项或替作者选择默认以外的解释。

只作计算输入的节点不必加 `root_field`。第 039 条的 `protection` 在保护规则中直接写 `.right`，无需为同一短语里只用一次的常量单独命名。住宅对象由 `dwellingInviolable.protectedAgainst.subject` 提供，后续个案查询也要复用它。第 066 条的 `continuesAt` 直接取两个机关的具名术语绑定，须验证互换机关会改变查询。不要仅搜 `.model.expected.字段名`，第 024 条先取整句的 `expected` 命名为 `civic`，随后才用 `civic.communityFor`。

引用已定型的节点时优先让 Lean 推断类型，例如 `model year := termLength.year`。对要跨版复用整个词组的情形，先验导出与复用两端。第 007、016 条的词组收集器在 Lean 推断前比较成员声明的类型，省掉中心词的类型会使后句找不到相应的集合。

在支配成员的短语根写 `collect 名称`。范围由树上的位置决定，成员顺序取当版原文。第三条第二款的 `collect representativeOrgans` 按直接并列成员取值。复用术语的短语若只向外提供一个 `root_field`，收集整个短语的值，保留其内部修饰层级。第三款的 `collect listedOrgans` 收集当版机关，第四十二条的 `collect measures` 只收集「通过各种途径」管辖的三项。短语需要局部判断时直接写 `model 名称 := 表达式`。例如第十条的 `model compensatedModes` 用「或者」节点组合征收、征用的证据，并保留「并」连接的给予补偿关系。两个行为编号不同只在回归中检查。表达式只能读取本短语的局部成员，不能借用邻支证据。普通 Lean 参数与全局常量仍可使用。

同一层只含固定、同词类、无其他依存角色的名词或动词成员，按分隔符列举、最后两项以一个连词相接时，`collect` 可补出后续成员的 `.conj`。第 076 条“宪法和法律”保留“和”的本地审阅字段，两端仍各自引用术语。不要删除实际宾语的 `.obj`，不要把词序当作合取或析取的依据。出现分版、嵌套、多个连接词或不同挂接时保留明确关系。

并列成员有不同数量的局部修饰时，保留每个成员的中心与修饰范围。第二十四条用 `collect programScope` 取得四组教育，末组「纪律和法制」共用一个「教育」，展开后才是五个主题。第十九条的 `collect educationScope` 同时保留动作、宾语中心和本项限定。第三十四条的「居住」修饰「期限」，只给「居住」不能替代完整因素。用同文交换「理想」「道德」绑定的反例检查组内归属。

同条前句的直接短语用 `export_term stateOwnedEconomyTerm` 导出时，后句可像[第七条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/007-StateOwnershipEconomy.lean)这样引用整个短语。

```lean
| NOUN "国有经济" retained_from .amended1993 use_term economicRole.stateOwnedEconomyTerm
```

引用处写本句原文。内核核对短语词性和完整拼写，从定义处恢复词序、依存、词模型与逐词说明。仅需补充本句审阅说明时，可在同一行末尾加 `, { description := "此处限定保障对象" }`，不能借此改变模型。两个句子的版次范围和两个短语的窗口须分别相同。简写仅支持前句顶层短语中直接声明、类型写法相同的单一词模型。子树再分版、竞争解释或不同挂接仍需明确其语义和依据。引用处自己的谓词和效力由当前句决定。

定义句和复用句可直接用导出的短名取值。没有依存标记时只取原序。明确标注一个 `ADJ .amod` 的双词短语按「中心词、修饰语」取值，分版时用 `Option` 表示整支缺席。第十六条用 `stateRunTerm`、`stateOwnedTerm` 区分哪一版适用，不另起集合名。跨条复用仍须核对本句挂接。

对于含编号项的条文，在实际统领各项的短语用 `collect` 读取分版后的子树，词值异构时在集合名后注明一次 Lean 类型。在各项节点用 `source` 声明完整层级地址。各版的印刷编号按原文保留。原文没有编号时直接写该项的语法节点。动作、职务、机关和条件仍写在各自的原文节点。以[第六十二条](../../../CnLaw/Semantics/Constitution/3-StateInstitutions/062-CongressPowers.lean)第（五）、（六）项为例，提名要跟随所支配的决定人选分句。同一项的军委主席选举沿用自己的作用域。保留原文，把两种提名人串错，或把后一分句条件挂到选举分句，覆盖证明应当失败。

## 先核结构

1. 运行 `python3 corpus/constitution-history/reconstruct.py --article 1`，把各版的句界、顺序和标点与 `article1.reviewProjection.sentences` 逐一对齐。1982、1988、1993、1999、2004 年各三句，2018 年第二款在禁令前新增一句。不得将旧版末句按新版句序硬配。
2. 逐层画出中心与直接子项，标出连接词、标点、共享修饰语、条件、例外、否定、数量和指代的范围。第一款「工人阶级领导的、以工农联盟为基础的」在当前读法中共同限定「人民民主专政」。另有直接限定「国家」的候选，保留原节点的理由和适用边界。区分读法与法定结论。
3. 第二款末句「禁止」支配整个行为从句，「任何」覆盖「组织或者个人」两支，「社会主义制度」回指款首。2018 年「最」限定本质程度，不据此推定唯一。逐版查同词是否改义，尤其不要把新增的党的「领导」直接当成第一款的工人阶级领导。

## 复用与词义

词形不同先说明为什么在此处可以扩读，再核对所指、关系角色、法域与版次。第七条「国有」可结合「即社会主义全民所有制经济」读作「国家所有」，旧版「国营」可读作「国家经营」。两者按[中文 UD 对区别词的处理](https://universaldependencies.org/zh/pos/ADJ.html)作定语。第一条 `stateTerm` 表示国家类别，不能直接拿它充当两种关系的具体主体。不得因字形相近自动绑定，也不得从扩读推出具体企业的权属或经营事实。若读法改变可查询结论，须给各读法的依据与可区分反例，仅写审阅说明不构成证明。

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

句内新增只标在发生变化的节点。[第四条第一款第二句](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/004-EthnicRelations.lean) 的两个顿号各写 `| PUNCT "、" through .amended2004`，新增性质写 `| ADJ "和谐" .conj retained_from .amended2018 =>` 后接原有词模。未写的一端取句子的版次边界。范围颠倒、端点超出句子或窗口缺证均不能当作节点缺席。在对应的 S 节点用 `source 4 "1"` 登记条款位置。需要句级解释或组合时，把解释写在地址之后。条级已有 `source` 时，句子可只写款位；内核按登记版次取所属条号和当版节点。缺锚点或冲突先核原有地址。缺文、错版或重文检查档案，禁止手传索引、猜条号或按年份重写模型。把同类型并列词放在 `collect qualities` 下，由内核依树序收集该版实际存在的词。用 `model` 组合本短语内的词、子短语结果及同节点先前的绑定。跨支组合放到共同父节点或句首。把 `groups` 从“各民族……关系”移到“合法的权利和利益”下，内核会拒绝读取另一支的 `community`。句首只组合语义结果，不手写查版、逐词读取、可选名单或年份判断。不能把缺少法源解释为词项缺席。

回归要检查早期三项、2018 年四项，互换两版的树必须失败。再把权利和利益的持有人从少数民族错接到各民族，字面不变也应被拒绝。正文未变而款位顺移时，在同一节点声明各版的 `source` 窗口。

[第七条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/007-StateOwnershipEconomy.lean)两句都改过，不能借用固定句锚点。先核对完整条文是否已由归档生成器纳入逐句索引。仍用 `source`，内核用当版句树的精确原文在登记档案中定位。各版各句必须唯一指向同一条；缺失、重号、同文多址或跨条改号时不能直接套用。改号须另核沿革和法源。

[第四十二条第二款](../../../CnLaw/Semantics/Constitution/2-FundamentalRightsAndDuties/042-LaborAndEmployment.lean) 把 `collect measures` 放在共同的动词短语上。当版 `S` 决定句界，末尾的直属标点可显示句末说明。固定句中，具名的 `.adjunction` 修饰语与动词并列组直接相邻。如果中间有标点且确属句内依附，用已有的 UD 关系标明，如 `| PUNCT "，" .punct`。不凭字形跨过未标明关系的标点。并列组内的成员由直属 `.conj` 确定。保留有依据的 `.distributive` 读法。仅凭共有父节点推不出逐项适用。不要把三项再列成取证名单。只把“通过各种途径”移进“创造”一支，保留原文和证据，原来的整组读取必须失败。核对审阅的三个目标、报酬福利不借用途径证据、缺途径证据时义务仍成立。

固定句的并列成员若已在直接子节点逐一绑定，用 `collect` 按树序读取，保留“和”“或者”各自的法律读法。第九条和第十二条中“用任何手段”与动词组及其宾语同层，只有“侵占”“破坏”进入动作列表。第九十条“国务院的行政法规、决定、命令”由同一入口取得文书列表与唯一修饰对象，前一支“法律”不在其中。第四十八条“政治的、经济的”等是并列的修饰语，越过标点看直属 `.conj`，不能把第一项当作全组的限定。多种读法、条件、时效和个案证据仍须分别给出依据。

裸名词与受限名词并列时，如第二十六条“污染和其他公害”、第三十条“直辖市和较大的市”，在并列组用同一个 `collect`。直属形容词或形容词修饰短语与唯一名词中心语组成一项，按项取得中心语和可选限定。查询按项取限定证据，缺证时验证未受限定项仍可独立成立。两个名词或多个可能的中心语不得靠词序猜测。

并列动词中只有部分带宾语时，如第六十九、九十二条“负责并报告工作”，在“负责”和“报告工作”的直属并列组用 `collect`，保留每个动词自己的可选宾语。核对两项的履行证据，不能把“工作”分给“负责”。共同的接收机关、闭会条件及其依据仍按各自外层作用域建模。

两个动词不能只凭词序确定支配。第四十一条“查清事实，负责处理”采用同一机关负责去处理的读法，在“处理”标 Linglib 已有的 `.xcomp`。并列组的 `collect` 保留“查清”的名词宾语和“负责”的受控补语，条文再决定核哪个行为的履行。换机关或事项、变更依存关系都须实测。不能将所有相邻动词一律作此解释。

在分版短语根写 `through .amended1988 collect operated` 或 `retained_from .amended1993 collect owned`。整支不生效时集合为空；当版生效的集合不得为空。按语义核成员顺序、数量及配对，例如每版只能有一个经济主体和对应中心词。用重叠、漏版、错主体及颠倒“巩固和发展”的反例验证。

整支分版且各词类型不同，像[第八条](../../../CnLaw/Semantics/Constitution/1-GeneralPrinciples/008-CollectiveEconomy.lean)的「农村中的」，在短语根用 `retained_from .amended1993 model ruralRange := (qualifyRange (withinArea ruralContext))`。生效版须读全本短语内各词，结果为 `some`，旧版整支缺席才返回 `none`。这里仅支持直接绑定词，不嵌套另一组选择。独立检查 1993 年同时限定责任制和合作经济，1999 年起只限定后者。删掉或重复「中」「的」任一绑定，或把「其他」挂到前一组，均应使回归失败。

新增整句在句首写 `| S partyLeadership source 1 "2" inserted_from .amended2018`。它沿用 `retained_from` 的版次选择规则，但只在首版标记新增。仅从某版开始建模不表示该版新增。例中改回 `retained_from` 后原文仍可拼合，第一条的 `ClauseLineage.complete` 应拒绝漏标。作者不用在宏外再写句名或条号。

先独立核两端档案，再取完整的 `reviewProjection`。明确沿用同一条文时，保留节点身份。原文不变、款位顺移时，在同一个句节点并排写 `source`，用 `retained_from` 与 `through` 写当版地址的窗口。第六条的公有制原则在 1982 至 1993 版属第 2 款，1999 版起属第 1 款。

```lean
  | S publicOwnershipPrinciples source 6 "2" retained_from .enacted1982 through .amended1993
      source 6 "1" retained_from .amended1999
```

句树与模型仍只写一次。窗口必须唯一覆盖句子生效的版次，外部原文核对逐版检查地址、句序及原文。若款位固定，直接写一个字面款号，如第三十三条的 `source 33 "3" retained_from .amended2004`。 条节点上的 `source 62` 让下层句子只声明相对款号 `source "1"`。跨版条号变化，在条节点并排声明两个 `source` 窗口，句树仍沿用同一身份，见条号与款位同时变化的回归。项节点写完整的句内坐标，如 `source 62 "1[1].5"`；项内分号继续留在该项。地址可继续向下，如 `1[1].5.2.3`；每个后缀都是直接父节点下的一级，不能跳过中间地址。外部核对同时检查项地址与该版的原文清单。仅有同文或同号不足以证明延续。改义另附来源与适用范围，拆分或合并也要分别核对两端的读法。

跨条回归放在 [ConstitutionSourceRelocation.lean](../../../CnLaw/Semantics/Constitution/Tests/Sources/ConstitutionSourceRelocation.lean) 这样的已登记测试中。测试用的 `LineageSide` 含版次、独立原文与实际树的投影。核实该版无此条才填 `some []`，缺档用 `none`，核验应失败。测试在投影上直接调用内部校验器。正式句树无需填事件名或路径表。

混合回归用旧第七条的「甲」参与合并、「乙」拆到两条、句号沿用。校验一对一沿用和修订、多对一合并、一对多拆分、新增及删除。漏掉拆分端点、重复路径、父子覆盖重叠、对端版次或类型错误、缺档都应失败。可用 `scripts/verification/run_registered_audits.py --tag source-lineage` 执行。是否漏交整组跨条回归仍需独立核查。

## 查术语的各版出处

用 `python3 scripts/query_terminology.py --index .lake/terminology-catalogue.sqlite --require-full-at <索引提交> 法律` 查看每个声明的 `definitionHistory`。同名分列，引用另见 `occurrences`。需要指定底本时加 `--edition 2018-03-11`，按案件日期查则加 `--at 1999-03-15`，两者只选一个。日期只在生效窗口唯一且没有未知窗口时自动选版。例中 1999 年 3 月 14 日对应第五条第二款，次日对应第三款。

复用短语时，按引用的术语声明全名和查询时点定位原文。用当版的词位与长度核对原树中的声明节点，分段术语按 `sourceSegments` 核对。只在审阅时沿原节点读取子项，不在引用处复制子树或另存一套成员。来源唯一也不能代替解释选择。对象生命周期、分类体系和关系证据仍须在个案时点分别核实。

先核 `selectionStatus`，再读 `selectedDefinition`。版次唯一也可能只有沿用窗口，`locationStatus` 为 `unrecorded` 时回查该版档案，不把首版条号当作本版出处。声明沿用不证明解释当然适用。跨声明的拆分、合并须另查两版正式树和独立回归，不能按同名归并。


## 本地提交检查

用 `git config --worktree core.hooksPath .githooks` 启用本工作树的提交检查。若仓库尚未启用工作树配置，先运行 `git config --local extensions.worktreeConfig true`。已有其他提交钩子时，把 `python scripts/verification/check_article_style.py` 接入现有钩子。

已被公开结果读取的具名词模型直接写 `model`。例如第 002 条的 `powerOrgans.exercise` 使用 `powerOrgans.action` 和 `powerOrgans.statePower`，二者都不需要重复列作句级字段。核验时应从句级行使关系读取动作和对象，再与独立预期、定义节点对照。第 037 条同时按六版核对人身自由的具体编号，避免把错误的节点同时当成结果和预期。

第 011 条「保护」短语负责按版选出权利主体与合法对象，句首用 `protectedInterests.map (fun evaluate => evaluate state)` 应用主语。不能为了通过检查把句首代码原封不动搬进无关节点。第 015 条直接匹配当版制度与依据的两种合法组合，缺项或跨版混用返回无匹配。代词也须绑定所指，第 062 条「其制度」的「其」指向同项特别行政区，按各版实际项位检查。对有别名的结果，同时检查测试与适配器中的间接读取。

本地检查用 HEAD 找出暂存区改动的正式条文，逐个用 Lean 解析候选文件。被修改的整个文件都要修正树外声明、句首 `value` 中手拼模型的 `let`（含 `do` 内解构、绑定及继承条号的句头）、无直接绑定或已核继承的词叶等问题。同一层的两个稳定成员之间，若后一项明确并列，`PUNCT` 即使带审阅说明也自动沿用直接父层的句法说明，无需再写 `[]`。若父层明确配对两项投影，只有紧邻这两个投影的分隔符可继承配对。显式审阅值仍按原值处理。标点字形不决定并列关系或法律上的合取、析取。若前后项随版次缺席，应核对各版实际挂接。有审阅说明的结构词仍可由直接修饰关系取得范围。末尾连接词要有明确的直属并列项，末项仅在某些版本出现时，连接词可随它使用同一版次窗口，如 `CCONJ "和" through .amended2004 => { explanation := "连接当版末项。" }`。不要据此推断合取或析取。具名修饰投影中，介词和明确引用投影的动词配对时，介词不必重复写空引用。无法由结构确定是否由父层承担语义的实词仍用 `[]` 读取直接父节点；`[-1]` 取祖父节点，`[-2]` 再往上一层，以此类推。指定祖先必须有已命名的类型化关系；超出树根、指定层无关系或实际挂接角色不符都会报错。CI 使用同一检查器，以合并目标确定改动文件。首次引入规则的 PR 用启用规则前的提交确定范围。未改动的文件不在此次检查范围内。查询是否实际使用绑定，仍由同文错挂和对应查询的独立回归验证。

## 作者入口盘点

按 [条文语法](../../../CnLaw/Syntax/Article.lean)、[版别登记](../../../CnLaw/Syntax/EditionRegistry.lean) 和[旧句入口](../../../CnLaw/Syntax/Sentence.lean) 核对。词和短语已经共用一个窗口语法及选版入口。两者都可以只写 `through`，省略的起点取所属句的首版。句级或条级的出现范围由其上层约束，法源地址由 `source` 独立登记。

先查锁定版 Linglib 的树、中心语与组合解释，再判断是否要手写。对照以下分工。

- `Syntax/Tree/Basic` 的有序子树提供父子和先后。保留原文切分、真正的挂接、`.conj` 和修饰范围。不能仅因词性相同就认定并列或共享限定。
- `Syntax/Projection/Tree.headIndex?` 只在恰有一个同类别子节点时返回位置。给它当前短语和直接子节点的语言类别，不混入法源、说明或模型。不据词序猜中心语。第七条把「国有」改挂为宾语，六版的真实查询均应拒绝。
- `Semantics/Composition/Interpret` 可以在给定词典和组合规则后枚举解释。它不提供本法的词义、时效、法源和法律证据。不要从语法推定默认法律解释，或为不同法律解释复制同一棵树。
- 同一词模型的普通审阅值由 Lean 自动补出，省掉 `value := .term 同名变量`。不同变量、时变取值和解释证据保留。不要为减少关键字删除仍有作用的读者。

### 自定义语法逐项核查

[通用最小例](../../../tests/fixtures/authoring/syntax/AuthorMinimalArticle.lean) 还用同一句的两个字段检查时间类型与普通函数的区别。普通 Lean 变量仍可命名为 `model`。同一棵树上 `[]` 取得直接父关系，`[-1]`、`[-2]`、`[-3]` 可在不同深度指向同一外层关系。值相同的两个词可以展示不同字段，`showFields` 中删掉第二个词的 `value := .term selected.2` 应使最后的等式失败。

本表在仓库 `264b6faa3` 的盘点基础上合并了时间字段入口，按锁定的 Linglib `38d5d882a15ffb8c6158692683228daed20533ab` 核对。检查 Git 跟踪的 Lean 源文件时忽略注释和字符串，区分定义与调用。九个文件中有 59 条 `syntax`、15 条 `elab`、3 条 `macro`、1 条局部作用域记法，另有 15 个解析类别。多种上下文可以共享一个关键字。解析类别、展开规则、Lean 原有的 `where`、`in`、`for` 等连接词与字段名都不单算作者关键字。

先看三个问题。删掉后能否由选中版的同一棵树唯一恢复？若不能，Lean 的类型或已有绑定能否唯一恢复？两者均不能时，保留最小的法律判断或接口选择。表中“候选”仍需正反对照，通过前沿用现行语法。

#### 正式条文

| 入口 | 处理 | 可以推导的部分与必须保留的内容 |
|---|---|---|
| `formalized_article` | 保留 | 声明边界、公开名与默认法源上下文，Linglib 不产生 Lean 声明。 |
| `S` | 保留 | 确定句根和稳定身份，句内编号项、分号不能另切句。 |
| 缩进竖线、词性、依存、短语标记 | 部分推导 | `Tree.terminals`、`yield`、`positionedTerminals` 给出顺序与位置。真实 `.conj`、`.obj`、`.amod` 和不同挂接由作者选择。不能按相同词性补并列。 |
| `source` | 共用 | 条、句和任意深度子节点共享地址选择。可继承唯一上层坐标。树路径不能给出改号后的法律地址。外部档案核对印本。 |
| `retained_from` | 共用 | 只在范围发生变化处声明。节点存在窗口与地址窗口各自选版，不能互推。 |
| `through` | 共用 | 终点包含当版。仅给终点时复用上层起点，不填假版次。 |
| `inserted_from` | 保留 | 第 001 条句级新增要输出首次新增事件。后起的地址也可能由迁入产生。 |
| `model` | 已合并 | 词、短语共用。Lean 可推导确定类型和自身审阅值。第 086 条的数量只显示 `viceSeat.2`，不可替换成整对。 |
| `root_field` | 已合并 | 已读取的词字段和唯一汇总全部输入的最终结果可省略标记。同句计算依赖只决定声明次序和术语解析，不增加句级返回字段。核对调用时还须追踪 `let`、`def` 别名及按版取值，见第 065 条两个席位和第 092 条两个责任分支。词的独立路径、同类型和显示文字均不能单独要求公开。第 060 条的 `duration` 引用本句全部五个输入。将 `termLength.years` 偷换成字面量 `5` 即使值相等也会失去依赖。第 070 条的两个机关同型，交换后仍有完整输入，须由闭会状态的独立查询拒绝。第 068 条的 `mandates` 汇总 `collect acts`、任职机关与职位，可同时保留集合和汇总结果的原有字段顺序。第 041 条的 `person` 只在后续查询使用，无法从 `retaliationRule` 推得，应显式保留。两个独立结果即使类型不同也不能单凭类型决定要提供哪些字段。词和短语投影同样从已有值取类型，如第四条的 `model root_field unityTarget := ethnicConductBans.unityHead`。同型的“分裂”不能替换“团结”，按行为和对象成对回归。未定类型的构造子仍要注明类型。时间字段显式写 `Type → …` 或 `(T : Type) → …`。宏识别第一层，Lean 检查实例化。第 001 条的 `workers` 和 `alliance` 取得时间类型，`feature` 仍需时钟。普通 `Nat → Nat` 保留参数。不要用类型别名隐藏时间参数，也不要从审阅值或词性猜时间。 |
| 跨句字段 | 已推导 | 第 001 条同句直接读 `fundamentalSystem.classification`。后句按法源引用 `fundamentalSystem.model.expected.classification`，由第一个“制度”生成字段和按版定位的 `classificationRef`。只导出 `socialistSystemTerm` 不能区分两个“制度”的落点。复用术语只提供已有定义，不再生成另一份定义。 |
| `collect` | 部分推导 | 由所在短语取当版直属成员。唯一同型时省集合类型。第 062、067、089 条的职权项含不同角色和对象，要给出统一的操作数类型。仅凭并列无法决定是给出整项权限、动宾配对还是单独的对象清单。第 004 条的 `collect conductObjects` 从每支的动词和宾语短语唯一的 `root_field` 取一对，不能把“民族”这一内部限定词也摊进来。第 068 条的 `collect acts` 按支保留动作、所属机关和对象，句中只补共用的职务主体。第 062 条异型分句须保留提名范围，第 063 条可直接读职位。第 041 条同层固定词组可由 collect 生成后续成员的 `.conj`。这仅给出成员，查处义务的触发条件由“或者”节点的 FactStatus.any 给出。仅换成 FactStatus.all 时，单项提交回归必须失败。单一中心语不是集合。 |
| `export_term` | 保留 | 定义词义与稳定术语身份。已有成员和唯一模型可以随术语导出。普通短语在稳定版次范围内只绑定一个直接模型时，即使整句已经先计算这个值，引用端仍写 `use_term powerOrgans.localCongressTerm as body`。不能从下层挑一个词充当整段，也不在多个直接模型中猜默认项。第 095、096 条中行政区划与地方人大分类各有自己的体系。第 096 条查具体机关还要核对该时点存续与分类证据，不能只凭层级或设立记录。 |
| 同字与同指 | 依原句确定角色 | 第 001 条的 `stateNature.prcTerm` 指国名，`stateNature.stateTerm` 是分类关系中的类别。第 004 条 `protectionAndRelations.stateActorTerm` 在“国家保障”处给出国家作为规范主体的默认解释。后者与国名默认指同一对象，引用位置、解释和依据仍各自可查。按本句分别核职责、权限、共同主体和履行证据。“国家机关”“国家所有”“国家安全”不因有相同两字就套用主体解释。 |
| 具名组织 | 在首次导出的词上声明 | 例如 `model npcInstitution : ObjectId := (CnLaw.Organization.named ⟨"cn-npc"⟩)`。词形和法源由所在的 `export_term` 节点提供。后文复用术语或直接引用已有值，省去 `.id`。原词与版本范围一致时，直接用 `use_term stateNature.prcTerm as state` 取得该编号，原有审阅说明可接在后面。若原文写“国家”，不能依靠同一编号把它当成“中华人民共和国”的逐字复用。先区分国家类别、职责承担者、权属主体和修饰范围。第 062 条“国家的预算”中审查和批准的主体为全国人大。第 004 条的帮助职责本身不能证明某机关已实施帮助。普通专名、同号常量、经计算得到的相等值均不能据此登记成同一组织。登记只给出指称，不证明组织在特定日期存在、隶属某机关或有权行事。 |
| 机关类别复用 | 随术语传递 | 第 061 条主席团导出完整 `ObjectRef.category`，第 074 条写 `use_term chairing.presidiumTerm as presidium`。类别标识与分类体系一同传递。具体对象的存在、当时的归类、该次选举和许可分别取证。用同一类别换体系或只使分类记录过期，查询必须能区分。不得把行政区划体系当作机关分类体系。第 003 条的机关类别直接复用整个指称。第 037 条查询当次行为的机关类别时同时匹配 `role.authoritySystem` 和 `role.authority`，只有旧编号的记录不足以证明该类别。具体对象用 `role.authorityObject`。第 103 条仅改变任职记录的体系时，组成人员身份证据仍有效，任职证据缺失。 |
| `export_term 名称[…]` | 部分推导 | 只有分段等于直属词节点且语义一致才可省。简称、异形和特殊组合须有依据。 |
| `models` | 保留 | 给出候选解释及其约束。第 001 条工农联盟不能由并列推出全员参加。 |
| `use_term` | 部分推导 | 第 003 条的主体和人民可在 `use_term` 后用 `as root_field` 保留字段名与范围说明，默认审阅值无需再写。全国人大和常委会的导出可复用各自的唯一具体对象引用，见第 071 条的 `use_term standing.npcscTerm as standingCommittee`。仅接受编号的事实接口仍取具体身份，不能把类别强转成编号。同句也沿依赖次序导出。第 049 条在“成年子女”中写 `use_term familyCare.childTerm as adultChild`，后面的“父母”取 `parentTerm`。两者同型，互换会错接亲属，须核查询。循环复用会报错。第五十九条“代表”所在路径没有版次限制，旁支“特别行政区”新增不妨碍在本句全部版次导出代表模型。后句写 `use_term composition.deputyTerm as deputy`。若词自身或任一祖先受版次限制，不得由此推得全期可用。复用同一术语，唯一模型直接绑定。第 002 条用 `use_term popularSovereignty.peopleTerm as root_field actor` 保留公开名，不重复写类型、原模型及相同审阅值。第 005 条用同法保留 constitution 公开字段。第 005 条用 `use_term stateNature.socialismTerm as socialist => { explanation := … }` 保留 legalUnity.socialist，直属收集也读该节点。只有原值和类型均相同且导出覆盖引用版次时才省去重复模型。取组织的 id、限定解释或仅覆盖早期版次时不能这样替换。例如第 013 条 `protectListedOwnership.citizenTerm` 的模型只覆盖 1982 至 1999 版，2004 年起即使同指“公民”，直接沿用该模型也过不了 `covers`。第 007、016 条复用完整定中短语时按本版核原词、依存和类型。 |
| `as` | 部分推导 | 无需局部别名时直接复用。确有新名字或公开角色时保留。 |
| 逐处选读 | 查询时选择 | 同一术语的同版引用默认继承来源模型。用 `exportedModel.queryUseAt` 传入本句的 `termEntries`、所查位置和时点。位置传 `none` 时，按术语、出处及当日有效版次过滤后，只有一处引用才自动取用。第 034 条的国名可以这样查。缺失、重复或同句多处时不猜位置，指定解释也不能代替定位。局部替代解释需用同一查询给出差异见证。第 033 条第一句两处国名不能同时被改写。对有权解释，先用确切引文、权限和个案范围确定适用文件，再用该文件的读法。指定读法须匹配解释文件原文，过期、未决、选读失败不能当作已确定结论。无独立跨法依据时不得用同日期替代同一法源。 |
| `only` | 保留 | 不写继承全部，写出表示缩小解释范围。句法相同也能有不同适用范围。 |
| `default` | 保留 | 沿用已有默认时省略。改变默认读法不能按出现顺序猜。 |
| 条件取证 | 已删除 `condition_input` | 条件组合直接标在支配它的树节点，名词组、动词组和分句均可。只给本层取证可写 `.all` 或 `.any`，查询也要引用组合时写一次 `model searchTest := ConditionGrouping.all`，用 `searchTest.combinePair` 取得同一运算。第 037 条“非法搜查”核非法性和搜查，公民身体是对象。第 004 条“歧视和压迫”任一成立即可，“任何民族”用已有术语及公开字段提供对象。不要对普通并列推定法律条件。检查同文错挂为宾语、缺证和多次声明组合。 |
| 条件的范围 | 由树限定 | 只沿选中组的中心及并列成员取唯一的 `ObjectId` 模型，直接的 `.advmod` 也可提供独立证据。不要把对象、未标组合的子树或审阅文字补成新条件。第 002 条两个共同修饰语用既有 `ConditionGrouping` 字段和各自唯一的公开证据键，改挂到首项必须能检出。第 037 条第二款的 `.conditional` 另指向被限制的分句，不能从 `.all` 推出。 |
| 禁令与权利或权力 | 按时点取证 | 第 037 条用 `RelationClaims.linkedProhibition` 连接权利与禁令。保障权利和限制权力分别取证，不从相邻条款推出。用同一 `EvidenceAt` 核两端的适用读法、关联、持有人存续及分类，再按同一人和事件核行为与程序。关联过期只影响关联查询，不否定原权利。禁令未触发不能产生授权。 |
| 条件组合 | 节点声明 | 第 037 条的两处 `CCONJ "或者" .any` 各管本层，`.all` 表示全需满足，`S .conditional .not .all` 对整个合取取反，缺证仍按三态求值。条件或目的分句用 `.conditional` 或 `.purpose` 标在从属节点，由同层唯一另一谓词或分句取得主句，不能手数位置。混合关系须分层，不在审阅记录重复填 `conditionGrouping`。普通并列不生成条件，两个机关的“决定”各自取证。不得从连接关系推出事实成立。 |
| `node_competition% … using …` | 部分推导 | 候选由节点发现，逐对区分证明仍需证据。Linglib 的 `derive`、`interpret` 在给定词典与组合规则下计算解释，不证明法律读法彼此不同。 |
| `[]` | 部分推导 | 直属 `PART`、`ADP`、`DET`、`AUX` 可沿用修饰层的 `.adjunction`，只继承语法归属，不给出法律模态。同层稳定成员以首项为中心，其余各项均有 `.conj`，中间由 `PUNCT` 分隔、最后一项前只有一个 `CCONJ` 时，连词可省父层标记。第 062 条“刑事、民事、国家机构的和其他的”先把“民事”标为同组成员，再省连词标记。第 067 条把“国民经济和社会发展”作为一个修饰短语，“计划”单列为中心词。第 089 条把“命令、指示和规章”作为同一对象组，与发布机关及“不适当”两个修饰语同属上一层。不得摊平后按词性扫描。第 041 条“申诉、控告或者检举”由三个成员的挂接确定同组，漏标中项或混用多个连词时不能推定。第 112 条带说明的连词保留父层句法关系，显式审阅值仍优先。第 002 条先把“经济和文化”组合成修饰“事业”的短语，`collect domains` 只收该层两个成员。不要从同层词序推断多项连词的范围、合取或析取。具名投影、成对锚点或分版出现的标记保留明确指向。 |
| `[-n]` | 保留 | 从直接父层额外上行 n 层，用 Gorn 地址定位，越界拒绝。祖先中的哪个关系适用未必唯一。 |
| `[名称]`、`[左, 右]` | 部分推导 | 直属唯一关系可复用。跨支、歧义及多义连接不能用最近词替代。 |
| `(名称 := 值)`、`(名称)`、`⟨表达式⟩` | 保留显式关系 | 第 009、012 条给出手段与两类行为的关系，第 042 条指明途径与措施的关系，词类不能决定关系两端或构造函数。第 001 条末句的 `ClauseTree.word` 保留独立的分类用途与 `.temporalConcept` 审阅投影，普通术语引用的 `.term` 不能替代。 |
| `=>`、逗号后的审阅记录、句头模型 | 部分推导 | 省同名词值、可从子节点取得的参数和重复接线。保留解释、字段选择、读法、范围和不能从树得到的法律结论。这些记录字段不是新的宏。 |
| `⊩[ ]` | 保留为可选记法 | [Projection](../../../CnLaw/Syntax/Projection.lean) 的肯定证据查询。否定与缺证仍用三态查询，不能从有语法节点推知事实成立。 |

第 004 条用“民族”取对象证据，用“歧视”“压迫”分别取行为证据，用“破坏”“制造”分别核对团结、分裂。第 037 条第三款只选“拘禁”“剥夺”“限制”“搜查”作为行为输入，同句的“禁止”是模态，“非法”需独立核定。不能把所有动词或所有对象编号当作证据键。

末项前唯一的连词可沿用所在层的语法关系。第 067 条“和”左邻的法院及右侧并列的检察院在各版稳定出现，前面监察委员会的插入不改变它们的层级。第 089 条“并且”右侧的谓词已标明并列，项末标点不改变该关系。同条“和”与“监察”仅至 2004 版，两者窗口须一致。只给连词取得直接父层不会把同层的其他词改成并列项。第 001 条“为”仍须写 `[]` 明确它承接上层投影，因为一个动词也可另有自己的行为模型。

Linglib 的 `Data/UD/DepRel.lean` 把后续并列项（`conj`）接到首项，把连词（`cc`）接到随后的并列项。词类 `CCONJ` 不决定合取或析取。按 `Syntax/Projection/Tree.lean`，`headIndex?` 仅在与父层同类的直接子节点唯一时给出位置。修饰组与中心词同为名词时先区分修饰关系，不按词序猜。第 041 条对提交事项取任一项，与后续查清、处理两项职责分别判断。保留缺证时不能直接套用要求完备布尔代数的 `Coordinator.denote`。

#### 版次、内部展开与兼容

| 入口 | 处理及理由 |
|---|---|
| `edition_family`、`for`、`titled` | 登记一次法源身份和标题。没有独立证据不能从句子自动创建身份。 |
| `registered`、`pending` | 法源状态选择，后者不能冒充已登记。两者是经过检查的标识符。 |
| `enacted`、`amended`、日期对与 `_` | 成文、修订、版别日及未知生效日分别保留，不能从词序推出。 |
| `edition_keys` | 版次目录生成键的下层入口，不让条文作者另列一份。 |
| `legacy_suffix` | 兼容旧名后缀。仅旧读者仍需要时保留。 |
| `deprecated_aliases` | 兼容别名弃用日期，不等于法条失效日。 |
| `in … with_windows …` | 显式窗口的底层接入。正式作者用登记默认值。 |
| `node_version`、`absent` | 旧测试验证分支存在和整支缺席。迁出夹具后再评估移除。 |
| 括号树、竖线后的任意项 | 技术夹具兼容，正式作者写缩进树。不能把不透明表达式当作可分析的子树。 |
| `at_slot` | 正式文件禁写。由节点和父路径产生内部锚点，保留独立错挂反例。 |
| `register_term_models` | 低层目录测试，作者通过术语定义提供候选，避免另建一表。 |
| `reviewed_clause … of … at .retained … aliases_by_edition …` | [旧句入口](../../../CnLaw/Syntax/Sentence.lean) 用于生成版次读者。正式条文不手写。 |
| `with_review_adapter` | 仅兼容特殊审阅类型。投影不同不能按词面合并。 |
| `clause_field` | [版次字段](../../../CnLaw/Kernel/LegalModel/EditionBindings.lean) 从 Lean 投影同时取声明名和取值函数。只供展开。 |
| `term_declaration_id%` | 取得术语声明身份，不能用词面代替。 |
| `formalized_node_id%` | 校验确实来自生成节点，不能接受任意同名定义。 |
| `owned_organization_word%` | 记录定义机关的词节点。作者不另填归属表。 |
| `selected_scope%` | 校验局部求值没有引用禁止的旁支。不能让全句同型值代替。 |
| `loweredArticleSentence` | 解析类别，承载展开后的法源表达式。条文作者只写 `source`。 |

#### 查询、审计和导出

| 入口 | 处理及理由 |
|---|---|
| `#lookup_terminology` | 交互查询，复用术语索引。词的定义不能从字面唯一识别。 |
| `terminology_authority_citations` | 单独导出依据，保留出处。 |
| `terminology_index` | 汇总定义与引用，和上项可共享遍历，不能丢失引用方向。 |
| `lexical_catalogue` | 汇总词典定义，包含尚未被其他条文引用的定义。 |
| `node_competition_reports` | 收集已提交的竞争解释证书。 |
| `node_competition_inventory` | 独立收集应有的候选，不能只从上项反推，否则漏交证书会消失。 |
| `article_review_projections` | 对外展示句子与字段，和查询共用同一棵树。 |
| `article_projected_model_checks` | 查各版实际模型绑定，展示完整不代表检查通过。 |
| `normverify_compiled_articles` | 从编译环境发现条文，不能用目录名猜法源。 |
| `normverify_modalities` | 读取模态。缺角色时不能据此宣称语义一致。 |
| `normverify_simple_effects` | 读简单规范效果。与模态共用 `discoverEffects`。 |
| `normverify_relational_effects` | 同一遍历函数读取关系及角色。不能将三个返回类型混成无类型结果。 |
| `#articleLayers` | 语法审查工具。须能发现尚未生成语义的节点，不依赖模型审阅结果倒推。 |

#### 属性的边界

下列属性不应变成第二套条文建模语言。带参数的五种属性有专用解析声明，其余使用 Lean 原生标签登记。

| 属性 | 处理及理由 |
|---|---|
| `indexed_organization_name` | 旧机关名索引。正式作者用定义和复用节点，名称相同不能推出身份相同。 |
| `norm_verify_defer` | 延后原因属审计输入，不从语法猜测，也不代表通过。 |
| `legal_auxiliary` | 生成及旧兼容使用，正式作者禁写。 |
| `legal_versioned_mapping` | 版本映射由条文展开，作用域取实际窗口。 |
| `legal_versioned_components` | 生成有序审阅分量，核对条文模型与词值。 |
| `legal_source` | 来源登记，继承已有地址。 |
| `legal_model` | 实质模型由树生成，正式作者禁写。 |
| `legal_organization` | 机关定义由拥有该词义的节点提供。 |
| `legal_organization_use` | 复用节点导出引用方向，不能再定义一次。 |
| `legal_organization_distinction` | 同名机关的区分须有独立依据。 |
| `legal_action`、`legal_non_action` | 旧类型的正反分类。词性不能判定是否构成法律动作。 |
| `legal_validity_event` | 效力事件来自法源，不能按文本变化猜。 |
| `legal_edition_family` | 从版次登记生成。 |
| `edition_selection` | 由登记集合导出有限选择，不再枚举。 |
| `legal_provision_change` | 变迁关系需要法源证据。 |
| `norm_projection` | 旧核验入口。新条文由类型化节点发现，不要求另写。 |
| `legal_versioned_model` | 版本模型从条文生成。 |
| `lexical_catalogue` | 标记词典定义。与同名读取命令共享登记，不是两份目录。 |
| `terminology_projection` | 生成术语定义与引用的索引来源。 |
| `article_projected_model_coverage` | 标记分版绑定检查。 |
| `article_review_projection` | 标记前端审阅投影，不代替覆盖检查。 |
| `formalized_node_payload` | 用于查验节点归属，避免接受同名的树外值。 |
| `node_competition_report` | 标记实际证书，须与应有候选独立对照。 |

实现入口见 [Article](../../../CnLaw/Syntax/Article.lean)、[EditionRegistry](../../../CnLaw/Syntax/EditionRegistry.lean)、[属性与机关索引](../../../CnLaw/Kernel/LegalModel/Attributes.lean)、[机关身份与分类证据](../../../CnLaw/Kernel/OrganizationIdentity.lean)、[Norm 发现](../../../CnLawNormVerify/ArticleAlignment.lean) 和[层级审查](../../../CnLawNormVerify/ArticleLayers.lean)。Linglib 的 `DependencyGraph.ofArcs` 接受给定依存边，不能决定某条法律的修饰边。先沿现有 `PhraseStructure.Tree` 和 Gorn 地址取值，不为这些入口另建依存树。

已退出作者入口的旧写法包括 `as_value`、`history_suffixes`、作者句级 `at .retained`、`reviewed_clause of_temporal`、`model_word`、`model_phrase`、`bind_selected`、`collect_selected` 和 `locate_sources`。不要另加同义入口。

每组迁移先写明作者少写了什么，再用同一输入比较各版原文、树、法源地址、术语、实际查询及导出。只合并解析或选版实现时，作者继续使用原有写法。
