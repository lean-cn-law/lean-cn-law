# 法律形式化复核网页 / Reviewing formalizations

从仓库现有的复核页面进入「形式化复核」。原文标记来自编译后的 `EnumerationMapping.entries` 和 `Organization.IdentityNames`。点击可查实际模型声明、映射声明和 Lean 值。引文、版别或选区无法唯一确认时不标记。对于重复词项，只在已编译的主体投影成功解码到该模型的实际期望值、且固定原文中能唯一核对完整列表时定位。整句映射另列，不挡住各个词项。不写入现有题包、意见或统计。当前样本未载入 NormVerify，也未实现 Zhang 的 T02.2 正式导入。

Open **Review formalizations** from the existing review page. Highlighted terms come from compiled `EnumerationMapping.entries` and `Organization.IdentityNames`. Select a term to see its actual declaration and mapped Lean values. Repeated terms are located only if the compiled subject projection decodes to the model’s expected value and the complete list has a unique range in pinned text. Longer sentence mappings remain available separately from the inline terms. Ambiguous spans remain unmarked. The sample does not include NormVerify conclusions and does not write to the existing review queue or voting records.

## Zhang 工作台 / Zhang workspace

`formalization-workbench.html` 保留 Zhang #1853 在 `db6c81725ce8aac7bc4b98248e04a279a890db74` 的原始 HTML、样式与运行脚本。构建只换入独立草稿批次，通过附加脚本把源文标注、编译模型和 T01 争点接入原有中央阅读区。无模拟模型意见被复制到宪法题包；原版文件保留作对照。

The workbench reuses Zhang's pinned original HTML, styles and scripts. Its generated draft batches carry actual model evidence, not the demonstration opinions. The added integration inserts evidence into the original reading pane.

## 草稿复核题包 / Draft review package

词项选区绑定到真实模型及固定版本原文。组织名称从实际身份模型读出；并列省略只标记有明文登记、可唯一且按序定位的片段。合并登记的动作和副词仍按原登记短语展示；未标记不代表未建模。

点选词项后，打开「我的复核」。题包材料与按争点导出的意见采用 Zhang T01 的 `review-points/1` 和 `review-point-record/1` 结构；草稿自有题号与版本，必须按演示模式校验，不可写入正式队列。表单只在当前页面暂存，刷新或关闭前请导出。验证侧须使用同时导出的题包材料，不把与正式题包的兼容性当作已实现。

Term spans refer to compiled models and pinned source text. Compound mappings stay together unless the source has separately established the components. Open **My review** after selecting a term. Draft questions and assessments use Zhang's T01 schemas and validate against the separately exported draft source packet in demo mode. They are not submitted to the official review queue. Export before refreshing or closing the page.

## 模型复核记录 / Model-level reviews

- 左上选择法律，左栏下按版别和条文展开。右上切换「法律模型」和「Norm 形式」，旁边可导出本条的两种对象。页面默认展示当前视图的全部卡片；一个高亮只打开自己的卡片，点击空白恢复全部。已有重叠保留为待复核提示，不把不同对象归并。
- 卡片复用 Zhang 的原生折叠组件与字段排版，默认收起；字段和记录均来自本项目。点卡片标题展开详情并显示该对象的判断分布，再点「复核此模型／复核此 Norm」打开右栏表单。手机也可从选中的高亮或卡片，通过右上「我的复核」进入同一表单。
- 右栏复核复用 Zhang 原表单和样式，但替换为当前对象、仓库自己的判断及问题类型，不接原整题评论的记录或提交。
- 卡片直接显示 Semantics 中登记的法律含义、范围、方法、假设和依据，不从 Lean 类型推写说明。解释字段按项目要求标为 AI 形式化说明，原文及法源不标。Lean 区位于最后，用代码格式显示已登记的映射声明和值；表达式的可点击 AI 溯源标记仍要求字段来源登记与编译值指纹相符。
- 卡片标题用原文引句。条文状态在标题与引文之间单行显示，优先使用条文自身窗口，否则沿用所属法律版别。卡片的版别和日期也合在一行。字段标签和 AI 标记保持同一行，字段内容可换行；电脑端选中高亮或卡片后，已打开的右侧面板同步切换对象。
- 效力按访问当日（中国时区）判断，不能用旧版被替代来判定规则已失效。沿编译后的 `.retained` 连续链向后查看当天窗口，向前查看生效日期；缺证据或有断档不推断。条文只有在独立核对的各款覆盖整个引文、且共享同一保留链时才采用该链。旧版所选版本的施行日不显示为规则生效日。
- 原文按款和项分行；各项从通过摘要核验的固定文本恢复，保留原有项号，不冒充新增模型映射。筛选模型后不再重复显示所选引文的大标题。
- 全部模型默认折叠；点高亮会展开对应的一张卡片。判断分布复用 Zhang 原版图表样式，仅汇总当前对象的真实人工复核。
- 意见按实际模型、法源版别、审阅人和修订号保存。选择其他词项时，如仍对应同一个模型，会看到同一份模型历史；记录保留最初选择的原文选区。只保存在本页。
- 问题类型使用 NormVerify 导出中已有的 `kind`、`layer`、`reportField`。按条输出保留 `formalizations` 和原生 `formalizationReviews`；`records` 是严格的 Zhang T01 互操作投影，不将新增字段塞进外部格式。
- 已登记 Norm 快照的原始结构化记录也单独导出；它们沿用实际版别、位置和存档指纹，不与 Semantics 合并成一条复核记录。没有独立可核原文的模型仍导出；题包明确标作仅基于库内引文，不计为独立原文核验完成。

Choose the statute in the dropdown, then the edition and article in the tree. Switch between legal models and stored Norm records beside the article export. All cards in the current view are listed collapsed by default; each highlight selects exactly one card, and clicking blank space restores the list. Existing overlapping anchors are flagged, not combined. Cards reuse Zhang's collapsible component and field layout with this project's own data. Expanding a card shows its own assessment distribution; its review button opens the right drawer. On mobile, the header button also opens the selected object's review. Each record retains the selected source span and its revision history. Native decisions and NormVerify issue kinds stay separate from strict Zhang T01 records. Compiled quotations without independently verified source text are explicitly labeled.

## Reproduce the generated sample

To refresh validity evidence after the registered edition windows change:

```sh
lake env lean scripts/ExportReviewEditionValidity.lean > build/review-edition-windows.json
python scripts/export_review_validity.py build/review-edition-windows.json docs/review/formalization-validity.json
python scripts/export_review_retention.py docs/review/formalization-retention.json
```

```sh
python scripts/export_review_comparison_examples.py --source-and-model-only --include-stored-norms --module CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.Organization --module CnLaw.Semantics.Constitution.StateInstitutions.LocalOrgans.AutonomousEconomyCulture --output build/site-review-evidence.json
python scripts/formalization_review.py build/site-review-evidence.json --source-ref 02b68f6d4340664c04a65e7fedee2ec1e07da579
python scripts/formalization_review.py build/site-review-evidence.json --source-ref 02b68f6d4340664c04a65e7fedee2ec1e07da579 --check
python scripts/build_site.py --check-links --output-dir build/site
```

Do not edit `formalization-preview.json` by hand. The Pages build consumes the checked-in sample without installing Lean. The targeted CI step reruns the compiled export and checks the snapshot byte-for-byte. The source pin identifies the model and corpus revision, not a review issue or a workflow run.

## 生成全库复核预览 / Build the complete registered catalogue

不指定 `--module` 时从仓库的 Semantics 模块清单收集已编译绑定。Norm 按正式登记、同版指纹匹配，不从 Semantics 造 Norm。可按需提供仓库固定版镜像 checkout；不把施行日期当版别。审阅专用大快照与 CI 的小样分开。

```sh
python scripts/export_review_comparison_examples.py --source-and-model-only --include-stored-norms --output build/review-all-models-and-norms.json
python scripts/formalization_review.py build/review-all-models-and-norms.json --source-ref <full-verified-source-commit> --output build/formalization-full-preview.json
python scripts/build_formalization_preview_site.py build/formalization-full-preview.json build/formalization-complete-review-site
```

Use `--mirror` on the second command to attach independently pinned national text when an exact registered edition and digest can be verified. The full site is a generated output, not a hand-edited data source.
