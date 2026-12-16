# 法律形式化复核数据导出 / Review evidence export

默认从仓库登记的全部普通 `Semantics` 模块发现**编译后的标记声明**。没有硬编码法条、模块名单、人工编写的 `Reading` 或题包清单。本工具组合三类现有证据：

| 证据 | 来源 | 如何展示 |
| --- | --- | --- |
| 解释、法源、模型类型与结果表达式 | `CnLawNormVerify/ReviewExport.lean` 从真实 Lean 环境读取 | 原文与实际读法并列，技术表达可展开，不引入新的解释 |
| 结构化映射、漏映射与 Norm 对照 | 枚举声明与现有 NormVerify 生成结论 | 按检测类型分组；无法定位和缺证是待核，不能标成错误 |
| 原始正文边界 | 版本、摘要核对后的原文与现有条文解析器 | 标出裸章/节标题是否被误收进上一条，**不冒充存档 Norm 已被污染** |

By default the exporter discovers compiled tagged declarations across the registered Semantics inventory. It consumes verified machine conclusions and checks pinned source boundaries. It makes no claim to detect every possible legal-model error.

```sh
python scripts/export_review_comparison_examples.py --html build/norm-semantics-review.html
python scripts/export_review_comparison_examples.py --html build/norm-semantics-review.html --check
```

结论报告过期时正常导出会调用现有生成器，不允许用手改 JSON 刷新；JSON 与 HTML 都只写入忽略的 `build/`，`--check` 按字节重算验证。默认模式需要能构建 NormVerify。诊断时可以用 `--module` 选择已有模块，也可以明确指定 `--source-and-model-only`；后者会显示未加载 Norm 结论，不冒称完成跨层检查。覆盖范围由真实检查决定，不把尚未实现的判断当作已检出或已通过。

The JSON is reproducibly generated under the ignored build directory; `--check` compares exact bytes. A source/model-only diagnostic is explicitly marked as omitting Norm conclusions. No packet identifiers, opinions or review approvals are created.

[真实宪法对照案例与来源](formalization-error-taxonomy.md) · [跟踪 Issue #2154](https://github.com/lean-cn-law/lean-cn-law/issues/2154)
