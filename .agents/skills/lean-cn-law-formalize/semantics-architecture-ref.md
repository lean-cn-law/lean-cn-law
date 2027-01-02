# 法源—解释—模型关联操作规范 / Source–Reading–Model Authoring Reference

> [`lean-cn-law-formalize/SKILL.md`](SKILL.md) 的按需细则，适用于新建或迁移 `CnLaw/Semantics/` 实质模型（法源—解释—模型绑定、版本效力、显式条号构造与 `NormVerify` 核验）。总体架构见[语料版本与内核架构参考](../../../docs/corpus-and-kernel-internals.md#法源解释与模型关联)。

## A. 先区分对象，再选择模型所在层

| 对象 | 作者操作 |
|---|---|
| 具体法条中的主体、权利义务、许可禁止、数额期限、权限、条件及例外 | 建所属法律专题模型，`@[legal_model]` 标记实质定义及直接 `LegalModel` 关联 |
| 法条列举的表示类型、分类与有实质法律含义的辅助函数 | 纳入解释关联，不得因函数名或返回类型逃避绑定 |
| 跨法可复用法律概念（数值比较、开放列举、期限计算） | 先查 Kernel/Shared 复用或证适配等价；采纳该概念的法条范围留在专题绑定 |
| 纯算术、通用数据结构、证明工具、仅存原文参考文件 | 不虚构法条或解释凑覆盖率 |
| 反事实、修法草案、合成事实、竞争性解释 | 显式标研究性质、适用域与依据；不冒充现行规则 |

普通 Semantics 不 import `CnLawNational.N`、`CnLawNormVerify`、生成核验入口或测试样本，不直接操作抽取字段；依赖仅在独立核验层汇合。Kernel 只收与具体法律、版本无关的可复用结构。

## B. 法源声明：身份、版本、条款、原文均须可核验

1. **身份与登记**：已登记用 `LawSource.LawIdentity.registered`；未登记用 `.pending customKey officialTitle`，保留法名、版本、位置与引句，不得凭唯一候选自动转为已确认。
2. **定位与显式条号**：`LawSource.SourceText` 含 `provision` 与 `quotation`，勿混用公布日、修正日与施行日。显式构造：`96` / `ArticleId.ordinary 96`、`(.inserted 17 1)`、`(.dotted 91 "03")`、`ArticleId.body`（保留点后字符）。新增或修改 Semantics 禁止旧 `⟨96, 0⟩`/`⟨17, 1⟩` 与弃用的 `ArticleKey`/`ArticleId.numbered`。
3. **就近内联与节录边界**：法源默认随解释/模型绑定就近内联（同文件复用取既有 `reading.source` 或辅助法源）；仅完整独立单元（未建模原文或沿革端点）用 `@[legal_source]`，节录不独立注册。跨文件直接引用外文件裸 `legal_source` 被增量门禁阻断。
4. **多版分离与待核状态**：各版分别保留原文、定位与修正案；无 Norm 或登记未完可先依法建模，禁编造编号/日期/引句/快照。带印刷项号须定位到核实过的款.项（如 `1.9`）；有独立固定全文与结构证据时，门禁拒绝独立法源的节录或错引文（缺证仅提示）。

### 版本建模与修正沿革（Edition）

- **统一版本设施**：复用 `CnLaw/Kernel/Edition.lean` 及该法 `Editions.lean`；版别构造子存在≠有完整正文/摘要/真实 Norm，缺证禁套用现行版或伪造摘要。
- **时间与文本身份**：`Edition.Version` 记录法律标识、`corpusId`、已核 `sha256`、`firstDay` 与可选 `ending`；区分通过/公布、施行、废止/替代日。`Edition.lookup` 仅 `.unique v` 确定生效文本（`.unknownInstrument`/`.outsideRecordedPeriods`/`.conflictingVersions` 保持未决）；溯及力与过渡条款另行绑定。
- **共享模型不复制类型**：用规则绑定派生的 `Edition.Selection` 限定输入，共用计算函数，变化部分按版别参数选取；各版 `SourceText`/Reading/`LegalModel` 仍绑实际条文。
- **沿革与跨法整合**：`Version.position` 构 `TextPosition`，`Edition.Event` 记录制定/修正/法典化/废止依据与日期，`Change.before/after` 记已证移位/合并/拆分/增删；`successors?`/`origins?` 区分未登记（`none`）与已证空（`some []`）。跨法整合中 `oldEditions` 只记终止版别，`sourceEditions` 记仍有效源法，`newEditions` 记新文本；援引/吸收/替代/废止须独立取证。
- **最小必要验证**：验证生效前日/当天、终止日、旧版同号错引、实际增删移位与缺证；历史正文对照与真实历史 Norm 对照分开记账。

## C. 每项法律模型要经解释层关联

使用 `CnLaw.Kernel.LegalModel.Attributes`，直接写 `@[legal_model] def … : LegalModel α` 绑定 `Interpretation.Reading LawSource.SourceText`（禁用已移除包装/旧属性；实质类型与辅助判断须被直接关联引用）：
- `source` 主法原文、`methods` 实际方法、`conclusion` 具体读法、`scopeNote` 适用域与排除；
- `supporting` 用 `.relatedProvision`/`.companionNorm`/`.authoritativeInterpretation`/`.historicalText` 标用途与范围；
- `assumptions` 明示建模约定，`externalFacts` 明示外部核定输入，勿写成法条明文；
- 竞争读法用 `Interpretation.Candidate` + `InterpretiveAuthority`，无真实证据不造争议；未知优先规则不自动择一；
- 机构用已绑 `OrgId`/`OrgType` 与 `@[legal_model, legal_organization]` 的 `Organization.IdentityNames`（引用既有类别用 `OrgRef` 或 `@[legal_model, legal_organization_use]` `OrganizationReferences`，同名不同机关用 `IdentityDistinction`，共用后缀填 `composedNames`，主体确为机关设 `sourceSubject := true`）；解释授权传 `CompetencePolicy`；
- 事实判断复用 `Organization.FactStatus`，无证据保持未定。

宪法第 96 条第 2 款绑定示例（使用既有 `constitutionFamily`、`Organ`、`Level`、`requiresStandingCommittee`）：
```lean
@[legal_model] def settingRequirement : LegalModel (Organ → Option Level → FactStatus) :=
  ⟨{ source := constitutionFamily.source .amended2018 96 "2"
                 "县级以上的地方各级人民代表大会设立常务委员会。"
     methods := [.literal]
     conclusion := "县级以上包含县级。"
     scopeNote := "仅地方人大；不判断现实机构是否已成立。"
     externalFacts := ["已核定主体及其实际层级。"] },
   requiresStandingCommittee⟩
```

- **明列范围、`EnumerationMapping` 与 `Builders.lean`**：直接 `LegalModel (List α)` 明列范围须同专题声明 `@[legal_model]` `LegalModel.EnumerationMapping <模型>`（非空、词组不重复、展开全集一致均由 Lean 证明，门禁核词组见于该版引句或已列子款依据）。
  - 优先复用 `CnLaw/Kernel/LegalModel/Builders.lean`：`Interpretation.Reading.literal`、`LegalModel.ofEntries`、`EnumerationMapping.single`（O(1) 防 `decide` 膨胀）、`EnumerationMapping.ofEntries`、fail-closed 解码器 `decodeWrapped`/`decodeStripped`/`decodeSplit`/`decodeExact`/`decodeParts` 及 `EnumerationProjection` 助手（`EnumerationRelation` 支持 `.penalty` 与 `.effect`）。
  - **禁宏/禁包装逃检**：严禁编宏生成 `@[legal_model]`/`@[norm_projection]`，严禁把裸 `lawId` 字符串包进辅助函数替代显式 `SourceText`/`Provision`/`Edition.Family`。
  - **自动覆盖检查**：检查直接 list 模型及非递归无参无索引 `@[legal_model] inductive`（含带载荷和类型，不含纯记录）：构造子须在明确版别映射中出现，带载荷须列实际参数值；组合明列映射完整值（不拆独立投影掩盖错配）；纯范围外/技术构造子标 `@[legal_auxiliary "理由"]`。投影可声明纯 `EnumerationProjection` 由生成核验装配。
- **有限法律枚举角色与共享动作词汇**：有限枚举与 `@[legal_model]` 配合显式标 `@[legal_action]` 或 `@[legal_non_action]`；动作复用 `CnLaw.Semantics.Shared.ActionVocabulary.Action` 或绑定唯一适配器 `LegalModel (本地动作 → List Shared.ActionVocabulary.Action)`（已映射值非空，精确法源须见于适配器主法源或支持依据）。新增/修改缺角色、缺适配器或空值均阻断。
- **回归与定理依赖**：反例/合成回归用匿名 `example`（样本用 `let`），不标 `@[legal_model]`；`@[legal_auxiliary "具体理由"]` 仅限确有复用意义的非法律判断；`@[norm_projection]` 须指向同专题确切完整模型。手写定理命题须直接依赖已关联的实质模型（禁只在证明内挂无关模型）；全量公理审计照常执行。

### C.1 版本、效力规范和条文变迁

- **法源引用**：已有版别家族用 `family.source .edition article paragraph quotation` 或 `Provision.fromFamily`（未登记家族才用 `SourceText.inEdition`）。
- **效力规范**：统一用 `Kernel.TemporalValidity`、`Edition`、`CorpusPosition.resolveAt`。明示施行/分批施行/废止/部分废止须用 `@[legal_model, legal_validity_event]` 与 `LegalModel.validity reading <登记对象> rfl`（绕过登记、错版、缺属性均阻断；门禁反向校验固定语料自指施行句，冲突/历史留存原日提示待核）。
- **单所有权家族**：每部规范只声明一次版别类型及 `@[legal_edition_family]` `Edition.Family`（多专题共享抽至 `Editions.lean`），由规则派生 `Edition.Selection`（`expectedAtEdition?` 外层 `none` 为无唯一绑定，窗口缺证返回 `incompleteEvidence`）；复用 `Family.pinnedText`/`textAt`/`identityAt` 与 `Edition.select`。
- **多版共用与沿革**：多版同计算用 `@[legal_versioned_model] def … := LegalModel.Versioned.fromEditions 家族 公共函数 [.at … | .retained [版别...] …]`（仍逐版核引；机关撤销/转移/承继须各自取证）；`(lineage := [ReviewedProvisionChange, ...])` 关联条文沿革（位置变更须有沿革链，缺失不等于无继承）。新增/修改实质模型以已登记版别类型或多版 `Edition.Selection` 为输入时，必须依赖同家族统一登记并调用统一规则选择接口。
- **变迁登记**：`EditionHistory` 提供 `reviewedChangesFrom`/`reviewedChangesTo`；单组变迁用 `@[legal_model, legal_provision_change]`、`LegalModel.provisionChange` 与 `edition_events.json` 生成对象（目前支持全文与款级绑定，较深路径待核）。
- **弃用与过渡状态**：新增/修改禁止导入 `DatedReference` 旧模块或弃用声明。早期语义架构过渡白名单已于 `2026-12-20` 清退，现增量 PR 全严格执行（全仓 `--inventory` 仍为建议性）。CI 不按函数名猜测；未登记效力锚与混合条文须人工审阅。

### C.2 公共主题、限定语与任职

复用 `Shared.PublicAffairs`、`Shared.QuantityCriteria`、`Shared.Relations`、`Shared.ActionManners` 及 `Kernel.OfficeHolding`。主题相同≠权限相同，开放数量禁自定阈值，记录限定对象与组合含义，具体职位/任职/日期/授权分别核定。

## D. 文件组织和中文注释

- 文件头写正式法名、版别、已建模条款、阅读导航、共用口径与边界（不集中登记法源）。按条款/问题组织类型、模型、绑定、定理与回归，共享定义近首次使用处。
- 注释写清法律含义、单位/分母/起算事件/未知状态与定理边界（不改引文、不凑行数，重要条件须实际参与判断）。
- 普通模型不 import `CnLawNormVerify`；工程驱动置于其显式工具模块；Python 按 `generation/`、`verification/`、`reporting/` 组织（[`scripts/README.md`](../../../scripts/README.md)），`scripts/**/*.lean` 仅允许删除式迁移。

## E. 独立 Norm–Semantics 对照验收

作者提供模型与解释，审核方在核验层把真实 Norm 投影为可比事实并独立推导期望。查找、字段覆盖、引句覆盖、语义结果与法学审查五态分离；两侧调用同一计算不算独立证据。

| 类别 | 必核方面及独立负例（适用时） |
|---|---|
| 法源、版本、引用与支持 | 存在、定位、引句、版本、支持依据分别核；错版同项/错引/缺支持不通过，无历史 Norm 记待核 |
| 条件、例外与逻辑 | 合取/析取变化、换序重组、漏/加条件、例外否定作用域；引句在但缺结构字段记部分 |
| 明列与开放列举 | 元素全集、换序/分段、漏/多/重；开放兜底须依据，禁因“等”自动认定或推权限 |
| 主体、职权与授权 | 提名/决定/撤销主体、作用域/时间/地域/授权/程序；同名≠授权 |
| 数量、单位与期间 | 开闭边界、单位/分母/基准、起算、自然月/工作日/顺延；同数异单位≠等价 |
| 法律效果与跨法术语 | 权利/义务/许可/禁止/豁免/效力分离（无义务≠禁止）；同名异义/配套定义版别取证 |
| 解释与未决事实 | 开放用语、支持不足、竞争候选与缺证；合成冲突不得冒充有权解释冲突 |

有实质歧义时复用 `Interpretation.Candidate`（不另设平行采纳状态，证据不足不默认择一）；审阅支持度用 `CnLaw.Interpretation.ReviewVote`（`CnLaw.Kernel.InterpretationReview`）配合 `VotingThreshold.Tally`（支持率不改法律效力）。每适用方面安排真实输入、等价表示、真实差异/合成反例与证据不足：`some true` 仅限此范围通过、`some false` 可比有差、`none` 不可比/缺证。

**分片生成与门禁**：
- 新法注册写 `scripts/norm_verify_registrations/<law_id>.json`；未入 `corpus/manifest.json` 的全国法运行 `python scripts/onboard_national_source.py --law <cn_XX_YYY> --fetch-pinned`（来源参数必传 `--fetch-pinned`/`--mirror-dir <dir>`/单法 `--input <path>` 之一），写 `corpus/national/<law_id>/articles/*.md`（无条号决定为 `<law_id>.md`）、`source.json` 与注册分片（基础表已有无 `complete_text` 历史登记则原地更新）。
- 默认生成叶模块 `CnLaw/Generated/<Dept>/<SXXX>/NormVerify.lean`，汇入顶层 `CnLaw/Generated/NormVerify.lean`（禁手改；专题 PR 无需改顶层，`--check --base` 已支持隔离）。历史 `scripts/norm_verify_witnesses.lean` 仅允许删除式迁出。
- `--required-base` 对已有精确版别、快照与显式投影的新改文件阻塞 CI；`build_norm_verify.py --report --coverage-base <base>` 逐条核枚举/仅主体/仅引文/无证据/空抽取（按精确法源与类型检查覆盖退化）。
- **样板减负写法**：版本化别名用 `namedProjections := [(.amended2018,"modelName")]`；同法同文同值映射用 `@[legal_versioned_mapping versionedModel]`（或加在 `OrganizationReferences`）；同文同参同解共用 `.retained [版别...]`；单一关系省 `paragraphRelations`（多记录仍须显式列全）；同版相关条用 `source.atPosition`；静态枚举映射写 `{ entries := [...] }` 由内核证非空/去重/全集。Norm 缺结构字段时不计完整覆盖并报抽取缺陷候选；缺证不新增阻塞。

### E.1 如何通过 NormVerify 的整条核验

0. **离线分流与亚秒级脚手架**：
   - `python scripts/normverify_triage.py`：筛已固定全文且抽取干净的高收益条文与待补投影模块；
   - `python scripts/normverify_scaffold.py inspect|scaffold|diagnose --law-id <cn_XX_YYY> --articles <n...>`（`scaffold` 加 `--namespace <Ns>`，`diagnose` 加 `--file <Module.lean>`）：无 Lean 核查 `complete_text`、`CnLawNational.{S,N}` 路径与未映射跨度并生成 `Builders.lean` 骨架；
   - `python scripts/normverify_fast.py --module <CnLaw.Semantics....>`：单次驱动完成架构门禁 + 定向发现 + 覆盖诊断（并发加 `--worker-overlay <tmp_dir>` 免 `.lake` 锁争用）。
1. **读全条与抽取**：逐款逐记录列主体、行为、对象、条件、例外、范围、数量与效果，禁从标题/旧定理推断完整。
2. **写可核验模型**：动作复用 `Shared.ActionVocabulary.Action` 或绑定适配器；机关复用登记类别（`@[legal_organization_use]` `OrganizationReferences`）；列举及组合绑定 `EnumerationMapping`，“等”保留开放范围。
3. **逐记录 `@[norm_projection]`**：同版同款唯一定位节录自动合入整款覆盖；统领句用 `introductionSuffix`（子项仍须单核）；已核分隔符遗漏用 `recordSeparators`；地域/时间/数额分别用 `territorialScope`、`proceduralTiming`、`quantityConstraint`（勿错将数量映射为时间）。
4. **读核验结果**：整条结论由固定全文、可读 Norm 与编译词义映射共同决定；长词优先、重复位置仍待核，“或/但/除外/等”逻辑须保留；勿扩引文/空映射/屏蔽记录凑覆盖。
5. **门禁与汇报**：类型化失配、覆盖退化及唯一定位实质文字遗漏均阻塞 CI；分别汇报条文模型、记录对照、整条结论与历史见证；全国快照由可信机器定期刷新。

## F. 存量迁移及提交验收

新增或修改的整个 Semantics 文件（含 Shared）须过架构门禁（未改旧文件逐步迁移）。迁移先盘点原定义/定理/法源/回归，不删测试、不改范围、不重复绑定凑数。`check_semantics_conformance.py --base <base-commit>` 仅查 `base..HEAD` **已提交改动**（未提交会静默跳过）。

```sh
# 0. 开发内循环（并行加 --worker-overlay /tmp/nv-worker-1 --no-build）
python scripts/normverify_scaffold.py diagnose --law-id <cn_XX_YYY> --articles <n...> --file <path/to/Module.lean>
python scripts/normverify_fast.py --module <CnLaw.Semantics.Dept.Topic.Module>

# 1. 必过架构门禁（先提交至 HEAD 再执行；verify_all.py 不会自动调用）
python scripts/check_semantics_conformance.py --base "<base-ref>"

# 2a. 重新生成（改 @[norm_projection]、注册分片、基线映射或 2b 报过期时）
python scripts/build_norm_verify.py
lake build CnLawNormVerify $(python scripts/build_norm_verify.py --print-affected-generated "<base-ref>")

# 2b. 只读校验（进入本地 HEAD 后必跑；--check --base 支持顶层专题隔离）
python scripts/build_norm_verify.py --check --base "<base-ref>"
python scripts/build_norm_verify.py --required-base "<base-ref>"
python scripts/build_norm_verify.py --require-complete-base "<base-ref>"
python scripts/norm_verify_advisory.py        # 全量加 --all，查列表加 --list

# 2c. 可选报告导出（增量缓存；强制冷算加 --no-cache）
python scripts/build_norm_verify.py --report --coverage-base "<base-ref>" --conclusions-output /tmp/normverify-article-conclusions.json

# 3. 自动化变异测试（零工作区污染，详见 docs/semantic-mutation-testing.md）
python scripts/semantic_mutation_check.py --file <path/to/Module.lean> --check-downstream
```

`--report` 仅作建议性诊断，不生成文件、不替代独立核验或语义覆盖统计。遇 `SURVIVED` 或缺前提/例外时补独立约束或隔离副本负控（严禁提交临时变异）。交付时区分结构关联、独立对照、历史见证、合成控制、缺证与待法学审核，列明已跑/未跑项，不用绿色普通 CI 替代目标证据。
