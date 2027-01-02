# 术语索引与复用操作参考

## 术语查询与准入
1. **查询。** 先查同法前文，尚无编译产物或索引也能查原文。要核验模型和术语导出，再用同版编译产物和锁定索引。冷工作区还可用[源码检索](syntax-worked-examples.md#冷工作区先查术语)。查无结果不等于可新建。

   - **找同法前文、包括未导出的词：** `python3 scripts/query_terminology.py --law cn_01_001 --edition 2018-03-11 --before-article 3 地方各级`。按原文检索，不搜索目录或别的版次；没有完整登记原文就报错。建议同句的候选词一次查：加 `--before-paragraph 4` 显示当前第四款并纳入本条前三款；附加 `--also 地方 --also 统一领导`，结果按词分开。不自动切词。加 `--compiled-syntax` 及对应版次的句法导出文件可定位确切树节点；有完整锁定索引时，用 `--index` 和 `--require-full-at` 核对该处的直接术语导出。缺证时显示未核验，不当成未导出。最早同字不等于最早同义，确认范围后再回原节点导出，不自动重写前文。
   ```sh
   python scripts/query_terminology.py '工农联盟'
   python scripts/query_terminology.py '社会主义' --country CN --law cn_01_001 --article 1 --at 2018-03-11
   ```
   冷工作区先用[术语查找的快速入口](syntax-worked-examples.md#冷工作区先查术语)，有同提交的可信全量产物就复用。需要全量对比时，不能用源码命中或 `--module` 的局部索引代替；另有 `--department` 可按来源法律部门筛选。
2. **同一对象就引用。** 查看查询结果里的法源、候选和 `reuse`，导入实际定义模块。在消费节点用 `use_term` 引用。引用唯一词模型时，`use_term laborRights.laborTerm => { explanation := "复用本条劳动概念。" }` 自动绑定词节点。具名引用用 `as owner`，后续可通过 `句名.owner` 引用；审阅字段无须重写 `value`。具名机关词若在同句有唯一直接以本词身份构成的公开具体对象引用，`as` 复用该引用。类别、其他机关和计算结果不能替代它。事实接口只接受编号时，按接口取具体身份。对已导出的候选集，`use_term termId as reading => …` 继承原候选及默认行为，仅需限制时追加 `only [候选键,…]`，必要时追加 `default 候选键`。索引结果不证明解释适用于当前法条。另核对当前条文的法源、主体、事实时点与条件；`--at` 只报告登记出处的已知效力，同名不等于同义。
3. **只在归属节点导出。** 词节点写 `| PROPN "中华人民共和国" export_term prcTerm => …`，短语可写 `| NOUN export_term fundamentalSystemTerm`。索引词形和位置来自节点本身；导出父节点不会导出子节点。只有解释、没有独立术语时，解释留在原节点，不为进索引强设术语。
4. **共享中心语仍用 `export_term`。** 只在值得单独复用的概念上登记。并列成员共用原文中心词时，在共同短语的树线写 `export_term economyAffairs ["经济", "事业"]`；由直接子节点核对分段原文，不手填数字位置。两个出口可以共享同一词叶，既不新增原文、也不自动给法律解释；查到的 `use_term` 只复用术语标识。见[可编译示例](../../../tests/fixtures/authoring/terms/DerivedTerminology.lean)。
5. **检查新增与改名。** 新导出、改名或新增竞争解释都跑术语预检。已发布的同一术语确需移回最早同义出处时，可在新出处用 `export_term _root_.旧完整声明名` 保留标识，旧出处改 `use_term`；不要保留第二个定义。查实际导出、版次、Lean 导入闭包和声明引用，验环。法源转引与实现依赖分开记，不能按编号或旧命名空间猜方向。新术语仍用短名。索引可发现碰撞，不证明法律上的异同；确为不同对象，才在 `docs/review/terminology-name-distinctions.json` 对两个标识写实质区别。旧架构尚未迁移的竞争模型可在现有登记入口用 `Offer.withDifferences` 及 `QueryContext.distinguish`：以同一组已知事实、同一时点和语境，证明与每个适用旧模型的确定结果不同；同批新模型逐对比较一次。直接复用或首个模型无需另造反例。
   - 维护已有接口时，同节点的布尔反例可用 `NodeCompetition.Certificate.opposite`，两个模型必须对同一事实、同一时点都适用且判定相反。已选解释的归类用 `ObjectClassificationQuery.classifiesAt_of_selected`，缺少第二判据用 `refinement_unresolved_of_missing`；这些只复用推导，事实、法源和判断证据仍在节点。
