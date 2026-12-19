# 来源、对照和勘误

[返回问题与复验命令](README.md) · [逐轮定理](guide.md) · [前 36 轮的上游代码及参考文献](../rounds/sources.md)

## 研究如何接到仓库

[maix00 的多解释提议](https://github.com/lean-cn-law/lean-cn-law/discussions/2534)提出先查能复用的解释，再找区分见证。[法律后果比较](https://github.com/lean-cn-law/lean-cn-law/discussions/2188)进一步追问，同一差异会影响哪些输出。[跟踪稿](../tracking.md)保留各项贡献及版本。本页只说明证据之间能怎样连接。

|相邻工作|在本研究中如何使用|不能由此推出|
|---|---|---|
|[物业通知的解释投影](https://github.com/lean-cn-law/lean-cn-law/pull/2741)、[物业费和受遗赠的业务输出](https://github.com/lean-cn-law/lean-cn-law/pull/2747)|先按主体、时间、事实和问题配对，再比较答案。核查同额时还要核取得条件和实际传参。|同金额代表同请求权，或同一题号保证旧签认可继承。|
|[迁移架构](https://github.com/lean-cn-law/lean-cn-law/issues/2343)、[语义层改写](https://github.com/lean-cn-law/lean-cn-law/pull/2242)、[最小区分见证](https://github.com/lean-cn-law/lean-cn-law/pull/2689)|分别核查词项、作用域、候选关系和输出。即使各开关的边际取值相同，联合许可仍可能不同。|同名、原文命中或分别存在见证就足以共同成立。|
|[忠实度与变异验证](https://github.com/lean-cn-law/lean-cn-law/issues/2252)、[LeanLawBench](https://github.com/lean-cn-law/lean-cn-law/issues/2000)|已有下游、补强断言和外部对照分列。原始配对材料不全的试验不并入这里的分母。|编译通过即可排除共同漏项，或合成穷举给出真实法学错误率。|
|[复核意见与版本](https://github.com/lean-cn-law/lean-cn-law/issues/1966)、[材料变化追踪](https://github.com/lean-cn-law/lean-cn-law/issues/2147)|结果、理由、出处和签认分别确定复用条件。多个证明来源撤回其一时，应先查剩余见证。|已经实现生产自动分发或完成真人复核。|

**适用范围。** 有关推定、拟制和初步证据的对照要求分别观察事实状态、程序效果与可反驳性。关于模糊性与裁量的对照要求区分授权选择、多解和材料不足。跨法组合、依赖变化与多见证撤回的研究提示我们保留共同事实键、版本和理由。这里把这些工作用作检验问题的来源。关联研究的另一份定理清单、实验行数和复核记录不累加到本目录。

## 怎样查原文和模型

- **退货问题。** [市场监管总局的办法](https://www.samr.gov.cn/zw/zfxxgk/fdzdgknr/fgs/art/2023/art_26ca8fe29e184edd899fa0a7a060d935.html)第七条第三项与第二十条第二款是主例的两个定位点。先对照[解释配方](lean/63/Cards63.lean)与[字符位置投影](lean/63/Tokens63.lean)，再看[完整答案的条件](lean/63/Master63.lean)。字符表只保留用于本题的标记。原文相同仍可有不同的修饰和合成方式。核验器不抓取网页，也不鉴定规范效力。
- **已有 Lean 模型。** [Internal61](lean/61/Internal61.lean) 直接导入[网购退货](../../../../CnLaw/Semantics/CivilCommercial/ConsumerProtection/OnlineReturns.lean)和[网拍保证金](../../../../CnLaw/Semantics/Procedural/CivilProcedure/OnlineAuctionDeposit.lean)。[Connect59](lean/59/Connect59.lean) 检查内核接口，[Lane60](lean/60/Lane60.lean) 引用本仓库的 [RulePair](../../../../CnLaw/Kernel/RulePair.lean)。研究配方和生产模块按各自陈述核对，没有把它们视为通用等价实现。
- **法源定位勘误。** 早期研究对请示答复的执行与援引曾误指第二十三条。正确位置为[法〔2023〕88 号第十五条](https://www.court.gov.cn/fabu/xiangqing/402522.html)，施行日为 2023 年 9 月 1 日。把提出请示的法院应当执行答复、能否作为裁判依据援引分作两项。另见[案例库规程第十九至二十一条](https://www.court.gov.cn/fabu/xiangqing/431662.html)。检索未命中、问题疑难复杂和由本院继续审理分别记录，不能仅凭第一项触发其余条件。
- **案例与预测。** 当问题从“一般规则是否允许考虑”改为“个案是否能再次计入”时，标签不可直接共用。评析者观点、处理结果和事前预测分列。没有同一问题标签的记录不判命中。本目录不给出独立盲测成绩。

## 怎样复查命题变化

|材料|应保留的比较|
|---|---|
|[第 42 轮题目](lean/42/Challenge.lean) · [另证](lean/42/Solution.lean) · [反向](lean/42/Reversed.lean)|来源到模型与模型到来源可分别证明各自陈述。把主语换掉会改变检验对象。|
|[第 45 轮题目](lean/45/Challenge.lean) · [另证](lean/45/Solution.lean) · [弱化](lean/45/Reversed.lean)|全称双向命题与仅保留其中一项的推论分开。|
|[第 60 轮题目](lean/60/Challenge60.lean) · [另证](lean/60/Solution60.lean) · [增加假设](lean/60/Drift60.lean)|额外设置 e 为真会排除本该检验的 e 为假分支。另有[一般题目](lean/60/ChallengeGeneral60.lean)和[独立写法](lean/60/SolutionGeneral60.lean)。|

第 8 轮的 [Cross.lean](../rounds/lean/08/Cross.lean#L113) 继续使用已公开的兼容写法。第 34 轮的[公开专项回归](https://github.com/lean-cn-law/lean-cn-law/pull/3025)与历史研究各自保留版本。相同源码只从一处读取，曾用同名的不同陈述分开核验。历史依赖图按当时的观察范围登记，不能用于断言完整的仓库依赖。

## 采用的方法和参考线索

以下按能帮助复查的问题选择。沿用[早期文献目录](../rounds/sources.md)中已有的工作。文献提供问题和方法，Lean 的实际依赖以源码为准。

|检查问题|参考线索与用途|
|---|---|
|独立实现是否会一起错？|[Knight 与 Leveson，多版本程序的独立性假设](https://doi.org/10.1109/TSE.1986.6312924)。第 38–39 轮显式给出共同故障和共同漏项，不按回答人数假设独立。|
|部分专家互相冲突怎么办？|[Felde 等，冲突的部分专家与属性探索](https://doi.org/10.1007/978-3-031-16663-1_5)。保留冲突和未观测状态，检查允许的补全。|
|怎样设计区分测试？|[Shangguan 与 Ge，析取矩阵测试数](https://doi.org/10.1109/TIT.2016.2614726)和[分离系统](https://people.maths.ox.ac.uk/~scott/Papers/separating.pdf)。恢复每条边与只发现一处遗漏的目标分开。|
|什么叫对问题足够完整？|[Amato 与 Scozzari，观察完备性](https://doi.org/10.1007/978-3-642-02261-6_9)。先固定输出，再比较抽象前后的可区分性。|
|遇到递归、例外和遮蔽时怎样停止？|[Tarski，不动点定理](https://msp.org/pjm/1955/5-2/pjm-v5-n2-p11-p.pdf)和[Dinesh 等，规则中的条件与例外](https://doi.org/10.1007/978-3-540-70525-3_10)。须另外验证单调性或具体的终止条件。|
|分组结果能否拼成共同解释？|[Yannakakis，无环数据库模式](https://dblp.org/rec/conf/vldb/Yannakakis81.html)和[相关性下的不完整论证框架](https://www.ijcai.org/proceedings/2021/27)。逐项非空不能保证存在共同见证。|

Lean 检查陈述及公理，Python 独立枚举有限表。历史搜索用到的求解器、敏感度分析和共享索引只在各自条件下提供线索。这里没有依赖通用张量下界、宣称计算加速，或用工具输出代替法源审查。
