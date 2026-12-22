# 一份核验结论在什么条件下可以沿用？

江门市人民医院的采购投诉中，三个技术参数各自有 4、3、4 个品牌被列为符合要求。三张名单只共同列出惠普。即使以后有三个品牌同时出现在三张名单上，还得核对每个品牌是否有**同一配置**同时满足三项。只看逐项数量，会把多份不同配置拼成一份不存在的见证。[江财采决〔2023〕7 号，投诉事项 4–6](https://www.jiangmen.gov.cn/bmpd/jmsczj/ztzl/fzjs/xzzf/content/post_2851446.html)给出了这个问题的现实背景。

[第 1–36 轮](../rounds/README.md)与[第 37–63 轮](../evidence/README.md)研究解释、证据与结论。这里用政府采购 S1–S7 检验其中三个可复用的数学判断。固定问题和事实域，先找出什么情形能推翻当前判断，再证明所选核查能排除全部这些情形，最后才比较代价。

|需要决定什么|已经证明的条件|最小反例或限制|
|---|---|---|
|一张核查表能否充分，能否更便宜|[统一判据](kernel/Combined637.lean#L20)同时处理异答状态、固定解释子族遗漏、旧凭据误放。把操作映射到各项任务，并限定允许的方案和费用。每个更便宜的允许方案都须有失败见证。|无差别拒绝能拦下所有失败，也会[误拒成功](kernel/Negative637.lean#L33)。|
|两种证据来源描述能否替换|[联合失效](kernel/Events637.lean#L71)要求角色约束相容，双方每个非空单次损失都可被对方某次损失包含。材料有限时，[所有极大损失](kernel/Front637.lean#L115)给出按此判据最小的表示。|同一原件的两份副本可能一起失效。对来源身份、实际故障过程的追问仍须回到原记录。|
|哪些新检查可以跳过|[先投影到当前可用编号](kernel/Scope637.lean#L50)，再保留旧检查无法保证的极小新行。若所有编号子集均准入，有限表有唯一的最小行族。|[退出证明](kernel/Guard637.lean#L49)缺一项就可能误放。编号没在反对意见里出现，仍可能在册。|

## 退出证明被撤销后，还能少查吗？

[从 A05 到 A06 的逐项复验](a06/README.md)把 S7 的缺证、补证和撤销放到同一份名册上，再用过期凭据重放。三步共 28 个组合次，利用旧通过条件把完整检查从 84 行次减到 28 行次。独立退出证明再减 4 行次。含工作台的离线计时未显示稳定提速。下方两条命令已覆盖这项扩展。

## 建议复核顺序

1. **看业务差异。** [七阶段案例、反事实和负对照](cases.md)给出原件链接、受控输入、计数单位及不允许作的推断。先看 S1 的交集，再看 S7 的 A06 和 A09。一个允许少查一行，一个恰好相反。
2. **看一般证明。** [命题、证明思路与成立条件](proofs.md)逐一连到 Lean 源码。[内核索引](kernel.tsv)按上下文列出 59 个主定理名、4 个反例名和 18 个适配实例名。相同名字在不同环境分别检查，共 92 个位置。
3. **看复用和去重。** [联合审计与复验](audit.md)说明 5,262 个历史定理位置怎样归为 5,228 个结构类，哪些陈述相同的证明应分别保留，以及 3 条历史依赖的归属修正。新内核单列。历史目录和冻结清单保留原样。

在仓库根目录执行下列命令。第一条仅需 Python 3.11+。第二条还需 Linux、Lean 4.36.0、C 工具链及[两套固定源码](audit.md)。两条均在独立目录运行。

~~~sh
python3 -I -B docs/research/interpretation-impact/synthesis/verify.py
python3 -I -B docs/research/interpretation-impact/synthesis/verify.py --proofs --jobs 4
~~~

## 接回多解释复用

这部分承接[多种解释与模型复用的讨论](https://github.com/lean-cn-law/lean-cn-law/discussions/2534)和[原跟踪稿](../tracking.md)。若接收方要跳过一次核验，请先记录以下四项。

- 同一争点下的版本、时点、主体、关系、许可解释和可补全事实。单独区分无可行状态、尚未找到见证、已有一个或多个可行答案。
- 每个可行状态下的联合输出。触发、直接措施、后续动作分别列出。答案、理由、出处和签认分别判定可否沿用。
- 覆盖当前材料的来源关系、失效预算和已证的编号退出。缺少原始证据时只报上下界或待核。
- 允许的操作、组合限制与成本，连同每条省略检查的依据、每个更便宜方案的反例。只需其中一项任务时使用对应定理。

本目录提供研究复验材料。[跨专题复核工程 #3504](https://github.com/lean-cn-law/lean-cn-law/pull/3504)独立维护。这里未变更正式法律模型、复核签认、工作流或站点。实案结果事先已知，仅作校准。未做独立盲测，未证明外部解释全集完整，未测得生产节省率。

### English summary

The procurement studies test when evidence may be reused across changes. A common configuration must witness all relevant conditions. Under stated menu and fault assumptions, the Lean proofs characterize sufficient checks, preservation of feasible outcomes under correlated failures, and the least family of new rows needed for prior passing plans. The replay separates public examples from controlled inputs. It does not certify source authenticity, legal completeness, sign-off transfer or production savings. See the [audit and reproduction guide](audit.md) for pinned inputs and the two commands above.

[Withdrawal and replay](a06/README.md) add 49 separately audited theorems and 112 matched readouts to the same verification entry point. The historical structural counts above stay fixed.
