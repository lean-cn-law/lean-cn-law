## 《刑法》第264条 × 第270条：封缄物占有学说分歧与法定刑倒挂（#2803）

**核对日期**：2026-12-24 · **固定镜像版本**：`lexifina/china-law@8cfb75cfc5`（`cn_08_001` 施行日期 `2024-03-01`） · **关联议题**：[lean-cn-law#2803](https://github.com/lean-cn-law/lean-cn-law/issues/2803)

模块 `CnLaw.Findings.CriminalSealedContainerInversion` · 文件 [`CnLaw/Findings/CriminalSealedContainerInversion.lean`](../../../CnLaw/Findings/CriminalSealedContainerInversion.lean) · 命名空间 `CnLaw.Findings.CriminalSealedContainerInversion`。

本模块放于 `CnLaw/Findings/` 独立发现与反例层，不与在途开放 PR（`PropertyOffences/`）争用 `CnLaw/Semantics/Criminal/` 目录或 `data/semantic_coverage/` 登记键。

### 一、法源与效力边界

| 规范名称 | 定位与版本 | 核对方式 |
| --- | --- | --- |
| 《中华人民共和国刑法》（`cn_08_001`） | 第 264 条、第 270 条第 1 款与第 3 款、第 45 条（2023-12-29 修正，2024-03-01 施行） | 逐字核对仓内 `CnLawNational/N/Criminal/S001/Part001.lean` 与 `Part005.lean` |
| 《最高人民法院、最高人民检察院关于办理盗窃刑事案件适用法律若干问题的解释》（`法释〔2013〕8号`） | 第 1 条第 1 款（2013-03-08 通过，2013-04-02 公布，2013-04-04 施行） | 核对最高人民法院官网公布文本，在 `SourceText` 中暂以 `.pending "spp_spc_theft_interp_2013"` 标记 |
| 普通侵占罪（第 270 条）数额标准 | 无全国统一最高人民法院数额司法解释 | 参数化为 `EmbezzlementThresholds`（仅约束 `0 < largeFen < hugeFen`），不捏造法定数字；另注意涉企职务侵占罪（第 271 条，`法释〔2026〕6号`）系独立罪名，不在本模块范围 |

### 二、核心定理映射

| 主题 | 条件、结论与边界 | 定理 |
| --- | --- | --- |
| 盗窃罪省级标准严格递增 | `法释〔2013〕8号` 第 1 条幅度（1,000–3,000 元、30,000–100,000 元、300,000–500,000 元，整数分计）必满足 `0 < largeFen < hugeFen < extraHugeFen`。 | `theftThresholds_strictly_ordered` |
| 三值事实要件与程序门槛 | 第 270 条整体侵占与第 264 条启封取走内容物的四要件均按强克莱尼合取给出 `.established`、`.negated`、`.undetermined` 完整三态充要刻画（无明确否定且存在待核要件时返回 `.undetermined`，任一明确否定时直接返回 `.negated`）；第 270 条入罪后须被害人告诉（第 3 款），第 264 条为公诉。 | `art270WholeQualification_established_iff`、`art270WholeQualification_negated_iff`、`art270WholeQualification_undetermined_iff`、`art264ContentsQualification_established_iff`、`art264ContentsQualification_negated_iff`、`art264ContentsQualification_undetermined_iff`、`prosecutionProceeds_exact`、`strongKleene_mixed_witness` |
| 第 270 条法定刑封顶 | 对任意数额，第 270 条最高有期徒刑不超过 60 个月（5 年），不含无期徒刑，且入罪后 `complaintRequired = true`。 | `embezzlement_always_capped_at_60_months` |
| #2803 30 万元典型见证 | 对任意非负容器价值，当内容物为 30 万元（`30,000,000` 分）且按 `tt = (1000, 30000, 300000)` 元、`et = (10000, 100000)` 元示例门槛代入时：区分说（整体按侵占评价变体）下，整体侵吞得第 270 条数额巨大（24–60 个月，无无期徒刑，告诉才处理）；启封取走内容物得第 264 条数额特别巨大（120 个月以上至无期徒刑，公诉）。 | `issue2803_witness_300k_inversion` |
| 全称倒挂（数额巨大及以上） | 对任意合法省级盗窃标准 `tt`、任意合法侵占标准 `et`、任意非负容器价值及任意 `contentsFen ≥ tt.hugeFen`，区分说（整体按侵占评价变体）下整体法定刑上限严格低于启封取走内容物；且一旦整体达侵占入罪线，追诉程序由公诉倒挂为告诉才处理。 | `distinction_universal_inversion_at_huge_or_above` |
| 特别巨大档倍差倒挂 | 当 `contentsFen ≥ tt.extraHugeFen` 时，整体侵占最高刑（≤ 60 个月）不超过启封盗窃最低刑（120 个月）的一半，且后者可至无期徒刑、前者不可。 | `distinction_severe_floor_doubling_at_extraHuge` |
| 数额较大档倒挂 | 当 `tt.largeFen ≤ contentsFen < tt.hugeFen` 且整体未达侵占“数额巨大”时，整体上限（≤ 24 个月）严格低于启封盗窃上限（36 个月）。 | `distinction_large_tier_inversion` |
| 统一规则消除倒挂 | 统一采“整体归委托人占有说”（全按第 264 条）或“整体归受托人占有说”（全按第 270 条）时，对任意非负容器价值与任意门槛，整体行为法定刑上限、下限、无期徒刑适用及两罪均成立时的追诉程序均不轻于仅取内容物行为。 | `wholeBailor_no_inversion`、`wholeBailee_no_inversion` |
| 多解释分歧与双向非稳健性 | 依托 `CnLaw.Kernel.Interpretation` 将三项开放学说均标为 `doctrinalOpinion` / `admissibleOpen`：区分说变体与其余二说在 `validScenario` 上构成 `DisagreeOn`；两项统一占有说在“是否发生倒挂”上语义等价；“存在倒挂”与“绝无倒挂”二者均不构成三类开放学说上的 `RobustPropertyOn`。 | `disagree_distinction_vs_wholeBailor`、`disagree_distinction_vs_wholeBailee`、`wholeBailor_and_wholeBailee_agree_no_inversion`、`inversion_not_robust_across_doctrines`、`no_inversion_not_robust_across_doctrines` |

### 三、范围说明与待法学复核事项

- **不预设唯一现行法解**：本模块未将议题 #2803 标定为无条件的立法技术瑕疵，而是通过双向非稳健性证明将其定性为**依赖封缄物占有学说选择的条件性倒挂**，留待法学专家与维护者判断归类为待补解释空白还是立法技术瑕疵。
- **单位与边界说明**：全部金额以整数“分”计（1 元 = 100 分），有期徒刑以整数“月”计；负金额输入不在有效域 `validScenario` 内，在 `embezzlementProfile` / `theftProfile` 中返回 `.belowThreshold`。`fixedTermMaxMonths = none` 表示第 264 条条文本身未给出有期徒刑数字上限（一般上限受第 45 条“十五年以下”等条款约束）。
- **未纳入范围**：盗窃罪特殊入罪情形（多次、入户、携凶器、扒窃）、未遂/中止/自首等量刑情节、职务便利场景（第 271 条）、封缄物销毁毁坏情形（第 275 条）、各省对普通侵占罪的具体内部掌握标准，以及区分说内部“整体拿走亦破坏委托人对内容物占有因而定盗窃”之细分变体（该变体在二类行为上的定罪量刑结果与 `wholeBailorPossession` 一致）。
- **待法学复核**：
  1. 实务中封缄物“整体拒不退还”与“启封取走内容物”分别倾向适用何种占有学说，是否已有可援引的指导性案例或权威司法意见排除其中某一候选分支；
  2. 涉及单位受托保管、邮政/快递业务封缄物时，第 264 条与第 271 条、第 253 条的竞合边界；
  3. 拟议解释方向中，更宜统一按第 264 条评价还是统一按第 270 条（并同步明确普通侵占罪数额标准）评价。

### 四、验证记录

- `lake build CnLaw.Findings.CriminalSealedContainerInversion`：通过（0 错误、0 警告，Lean 4.36.0）。
- `#print axioms`：全部 25 条公开定理仅依赖 `{propext, Classical.choice, Quot.sound}` 的子集，零 `sorryAx`、零 `native_decide`、零自定义公理。
- 涉及模块位于 `CnLaw/Findings/`，不适用 `CnLaw/Semantics/` 变异检查脚本目标范围；已执行 `python scripts/preflight_pr.py --base origin/main`（见 PR / 交付报告）。
