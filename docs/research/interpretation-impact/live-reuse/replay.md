# 离线复验与证据范围

[研究问题](README.md) · [数学条件](proofs.md) · [输入清单](inputs/sources.json) · [总入口](replay.py)

## 环境和输入

在本研究稿对应的仓库根目录执行。使用 Linux、Python 3.12 标准库、Git 和已安装的 Lean 4.36.0。输入文件按原始字节核对，检出时请保留 LF。脚本不安装软件，不改工作树。它在临时目录设置独立的 `LEAN_PATH`，每个模块用两个 Lean 线程，默认最多三个模块并行。资源有限时可加 `--jobs 1`。

本研究分支的历史早于[人民陪审员模型修订](https://github.com/lean-cn-law/lean-cn-law/pull/4121)。若本地 Git 对象库已含下表的两份上游提交，可直接执行第一条命令。仅有本分支的浅克隆通常需要第二种方式。

```bash
python3 -I -B docs/research/interpretation-impact/live-reuse/replay.py
```

| 输入 | 确切版本及用途 |
|---|---|
| `AssessOld.lean` | [修订前的两项判断](https://github.com/lean-cn-law/lean-cn-law/blob/26b881b24cb685772820ca0b3b5adc10b2c44c04/CnLaw/Semantics/Constitutional/PeopleAssessors/RightsManagementAndGuarantees.lean#L409) |
| `AssessNew.lean` | [修订后的两项判断](https://github.com/lean-cn-law/lean-cn-law/blob/c1d988e2f469e6f444e2a3ed902277cdbcf36254/CnLaw/Semantics/Constitutional/PeopleAssessors/RightsManagementAndGuarantees.lean#L601) |
| `Organization.lean` | [同一合入提交的组织内核](https://github.com/lean-cn-law/lean-cn-law/blob/c1d988e2f469e6f444e2a3ed902277cdbcf36254/CnLaw/Kernel/Organization.lean) |

第二种方式从另一份已有完整上游历史的本地仓库读取三个文件。将 `UPSTREAM` 指向该仓库。也可在其他机器取出三份同名文件，复制到一个空目录后传入 `--source-dir`。不需要检出、合并或运行上游分支。

```bash
set -eu
: "${UPSTREAM:?请先将 UPSTREAM 设置为上游仓库的本地路径}"
inputs=$(mktemp -d)
old=26b881b24cb685772820ca0b3b5adc10b2c44c04
new=c1d988e2f469e6f444e2a3ed902277cdbcf36254
model=CnLaw/Semantics/Constitutional/PeopleAssessors/RightsManagementAndGuarantees.lean
git -C "$UPSTREAM" cat-file blob "$old:$model" > "$inputs/AssessOld.lean"
git -C "$UPSTREAM" cat-file blob "$new:$model" > "$inputs/AssessNew.lean"
git -C "$UPSTREAM" cat-file blob "$new:CnLaw/Kernel/Organization.lean" > "$inputs/Organization.lean"
python3 -I -B docs/research/interpretation-impact/live-reuse/replay.py --source-dir "$inputs"
```

两种方式都校验 Git 对象编号与 SHA-256。清单还列出沿用的源码、检查器模板、工具链和 17 份新增源码的摘要。摘要用于识别版本，不能代替对这些输入自身的审查。

## 复验读数

- 66 个模块包含两份检查器。修订前的原模型与更名后的副本放在独立环境中，`AliasMatch` 用定义相等检查所用的两个入口。`SocialTight` 仅在临时目录将原月窗的下界替换一次。未将受控变体写回原模型。
- [公理和依赖检查](audit.py)将具名定理与[清单](proofs.tsv)核对。共 130 条，128 条公开、2 条私有，19 条无公理依赖，其余只使用 `propext`、`Classical.choice`、`Quot.sound` 的子集。[选定的 46 对](inputs/paths.tsv)须能在证明体引用中到达，单独出现在类型中不算。这里只统计本目录具名定理，含辅助引理和具体见证。
- [逐行检查](checks.py)独立计算第 30 条 27 行、第 29 条 27 行及劳动合同 14 行。与 Lean 输出逐项比较，再检查 41 个目标的 533 个事件位置、64 个动作组合和 246 个许可位置。`H` 为挂起，`K` 为沿用，`D` 为获准转换，`C` 为请求。`previous_error` 只保留初稿选错时的动作。横线表示该行没有这种偏差。旧计划仍合法不保证仍然最省。
- [有限反例检查](finite.py)用前不动点求交独立核查两节点的 256 张规则表。16,384 次证书判定中有 8,000 次获准，忽略检查会有 7,168 次错误。计入允许修改的行集合后核对 73,984 组替换，按结构依赖累计 1,408 个位置，按可证明稳定性累计 1,152 个位置。
- [计时表](inputs/timing.tsv)保留 16 对历史读数，单位纳秒。`first` 为配对内的执行顺序。复算只核查历史时间差和统计量。它不会重新启动工作台、获取线上凭据或重测当前机器的性能。

若输入对象缺失、源码摘要变化、Lean 编译失败、定理清单或逐行读数不一致，命令以非零状态结束。具体模型的执行读数只作对照，一般证明不依赖这些读数。研究未覆盖生产环境的登记授权与撤销传播。
