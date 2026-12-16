---
name: lean-cn-law-pr-repair
description: "Author-side PR repair workflow for lean-cn-law. Detect reviews with VERDICT: CHANGES_REQUIRED, failing CI checks, merge conflicts or generated-file drift on your own open pull requests; reproduce each blocking finding, fix it at the root, re-verify on a Lean-capable server and push back to the same branch for re-review. Distinct from the read-only lean-cn-law-pr-review audit."
---

# `lean-cn-law-pr-repair` — 作者侧 PR 整改与送审轨道 / Author-Side PR Repair

本技能把 [`AGENTS.md`](../../../AGENTS.md) 第四条与 [`docs/maintainer-playbook.md`](../../../docs/maintainer-playbook.md) 中「独立审查—作者整改—复审收敛」的约定标准化，补齐 PR 生命周期中与 [`lean-cn-law-formalize`](../lean-cn-law-formalize/SKILL.md)（提 PR）、[`lean-cn-law-pr-review`](../lean-cn-law-pr-review/SKILL.md)（只读审查）并列的作者侧整改轨道：**收到审查意见或 CI 失败后，由作者在自己的 PR 分支上复现、根治、核验并推送送审**。提 PR 与修 PR 复用同一套实现与核验规范，区别只在入口与推送目标。

## 一、适用边界与安全预检（Author-Side / 可写）

1. **只改自己的 PR**：仅处理当前贡献者本人 fork/branch 上的开放 PR；其他作者的 PR 一律只读，不越权提交、不强推、不接管。
2. **本技能是作者轨道，不是审查轨道**：不代替独立审查者给出 `VERDICT: CONVERGED`；作者不得自行宣告收敛，只提交整改与复核请求。
3. **尊重 `Draft`**：可先按意见整改，但不要把尚未完成范围的 `Draft` 强行转为 `Ready for review`；审查者为 `Draft` 给出建议时，先整改再按作者判断转正。
4. **Stacked PR 合并安全**：若后续 PR 以当前分支为 `base`，**严禁**在合入时传 `--delete-branch`；先调整后续 PR 的 `base`，再处理当前分支。rebase 只作用于自己的分支。
5. **外部 Fork CI**：`action_required` 表示需维护者放行；作者不自行批准自己的工作流，留言说明整改已就绪并请求放行。
6. **热点隔离**：整改同样**严禁手改** `CnLaw.lean`、`CnLaw/AxiomAudit.lean`、`docs/{,en/}legal-mapping.md`、`docs/{,en/}STATUS.md`、`README*.md` 自动同步区、`site/{,en/}index.html` 与冻结归档；这些由生成脚本刷新。
7. **纯内核与其他铁律不因整改而放松**：零 `sorry` / `admit` / `native_decide` / 自定义 `axiom` / 顶层 `maxRecDepth`；反隐藏冲突、法律术语相对性、精确算术、专题零冲突隔离继续有效。

## 二、检测：把审查与失败转成待办队列

按固定来源收集，**按 review / comment 的 ID 去重**，避免重复整改同一条意见：

1. **审查结论**：`CHANGES_REQUESTED` 的 review 正文（通常是 `Independent PR Audit`，含命中的专项阻塞项与 `VERDICT: CHANGES_REQUIRED`；机器解析格式见 [`../lean-cn-law-pr-review/protocol.md`](../lean-cn-law-pr-review/protocol.md)）。
2. **逐行意见**：review comments（`pulls/<n>/comments`）。
3. **会话意见**：issue comments（`issues/<n>/comments`，PR 也走该端点）。
4. **CI 失败**：`gh pr checks <n>`，尤其是生成物不同步、链接/双语、Semantics/NormVerify、回归分片。
5. **分支状态**：合并冲突、`main` 前进导致 base 漂移、`bot/sync-*` 滚动 PR 的生成物过期。
6. **生成物漂移**：CI 提示 "Generated files are out of date" 时，按其补丁或重跑生成脚本处理，不手改。

```bash
gh pr view <n> -R lean-cn-law/lean-cn-law --json number,isDraft,headRefName,headRefOid,mergeable,statusCheckRollup,body
gh pr view <n> -R lean-cn-law/lean-cn-law --json reviews --jq '.reviews[] | {state,commit_id,body,submitted_at}'
gh api repos/lean-cn-law/lean-cn-law/pulls/<n>/comments --paginate
gh api repos/lean-cn-law/lean-cn-law/issues/<n>/comments --paginate
gh pr checks <n> -R lean-cn-law/lean-cn-law
```

可选的本地确定性前置（示例，环境相关，不提交进仓库）：`sync.py` 一类脚本定期拉取 `main`、fast-forward 干净的 PR worktree、轮询新 review/comment 并按 ID 去重，把「PR、branch、head、worktree、审查正文」写入 `todo.md`。若队列为空，只回复“无新增审查意见或修改要求”并结束，**不要**手工全量重扫或做无关探索。若因 API 限额跳过，记录 `rate limit`，下次继续。

## 三、分诊：这条意见现在还需要处理吗

- **对齐提交**：核对意见指向的 `commit_id` 与当前 `headRefOid`。若已有更新提交且无新阻塞项，把该条标记为已过期（stale），不要重复整改。
- **区分阻塞与建议**：审查报告列明的阻塞项、可复现的反例/死锁、双语不一致或必需门禁失败属于阻塞项；措辞建议、可选增强与 `Micro-RSI` 不阻塞，但应在回复中说明是否采纳。
- **范围与定性**：若意见要求改变公开发现定性、项目方向、稳定接口或涉及多种合法解释，**不得静默择一**；保留证据并在 PR 或对应 Issue 请人类维护者/法学维护者裁断，按 `needs-legal-review` / `needs-owner-decision` 处理。
- **失效条目**：已合入、已关闭、已被新提交覆盖的条目直接出队。

## 四、整改：先复现，再根治

1. **复现**：在**当前 HEAD** 上用最小 `example`、反例或脚本复现审查者指出的问题。注意审查者引用的行号可能已过期，按语义重新定位。
2. **根治而非绕过**：若问题来自共用抽取器、解析器或生成器，修上游并重跑同类输入，向前回传受影响编号、前后差异与未决问题；禁止用新增法定原文之外的前置条件、收窄输入域或弱化结论来“消掉”反例（反隐藏冲突铁律）。
3. **同步配套**：按需更新 `data/semantic_coverage/`、`docs/mapping/<dept>/` 与 `docs/en/mapping/<dept>/`、法源/解释绑定与回归测试；中英算例数字必须一致。
4. **生成物走脚本**：`build_skeleton.py`、`sync_registry.py`、`build_defect_ledger.py`、`build_site.py` 等生成的目标，只改上游并由脚本重新生成。
5. **改完自测**：在改动处用 Lean 单文件预检，确认无新告警与非标准公理依赖。

## 五、服务器核验（默认不在本机做重活）

Lean 全量构建与门禁通常较慢，**默认把改动同步到具备工具链的服务器工作树核验**（`<host>` / `<worktree>` 为环境中实际的主机与工作树；本地算力充足时也可在本地等价执行）。

```bash
# 只同步改动过的文件，避免覆盖服务器上的其他状态
tar -cf - <changed files> | ssh <host> 'cd <worktree> && tar -xf -'

# 单模块编译 + 公理审计 + 结构/专题门禁（在服务器上执行）
ssh <host> 'cd <worktree> && export PATH=/root/.elan/bin:$PATH && \
  lake env lean <Changed/Module.lean> && \
  lake build <CnLaw.Semantics.Dept.Module> && \
  python3 scripts/check_semantics_conformance.py --base <base-sha> && \
  python3 scripts/verify_all.py --stage topic --no-base && \
  python3 scripts/build_skeleton.py --check && \
  python3 scripts/semantic_coverage.py --law-id <law-id>'
```

- **公理审计**：用 `discover_public_theorems_by_module` 生成 `#print axioms` 清单，确认全部公开定理仅依赖 `{propext, Classical.choice, Quot.sound}`。
- **触及基建/全国库时**：追加 `python3 scripts/verify.py`、`python3 scripts/verify_national.py` 或对应 `verify_all.py` 阶段。
- **禁止只测一个点就宣称通过**：记录 base/head、执行的命令、结果与仍未验证项；跳过的检查必须显式标注为待核，不得当作已通过。CI 是最终准绳。

## 六、提交与推送（回到同一分支）

```bash
git status -sb
git add -- <explicit paths>        # 严禁 git add -A / git add .
git commit -m "fix(<topic>): <按审查意见整改的内容>"
git push <your-remote> HEAD:<same-branch>
```

- rebase 到最新 `main` 后如需强推，只用 `git push --force-with-lease`，并确认没有他人在同一分支提交；不要传 `--delete-branch`。
- 更新 PR 说明：列出「审查意见 → 对应改动（`file:line`）→ 核验结果 → 仍待核项」，附最新完整 HEAD。
- 不把未通过服务器核验的提交推上去冒充已修复；核验失败先修复或如实报告阻塞。

## 七、回复审查者与回填

在 PR 上逐条回应，保持客观、可核对，不催合并、不自评收敛：

```markdown
已按 `<review-sha>` 的审查意见整改（新 HEAD `<sha>`）：

- 阻塞项 `path/to/file.lean:123`：<复现的问题> → <改了什么> → <如何核验>
- 阻塞项 <双语/链接/门禁问题>：<改动与核对结果>
- 未采纳项：<理由与依据；或已转 needs-legal-review 请人类裁断>

服务器核验：`lake env lean` / 公理审计 / `verify_all.py --stage topic --no-base` / `build_skeleton.py --check` 均通过；<未做或仍待核项>。
请复核最新 HEAD。
```

- 若是误报或有意的 `constructiveLeave`，给出法源与理由，并按需提交人类维护者决定，不硬顶也不静默改口径。
- 完成后用 `--done <item-id>`（或等价的去重标记）出队；在下一轮复核前保留为「已修复、待复核」，不要标成 `VERDICT: CONVERGED`。

## 八、失败与限额处理

- **GitHub rate limit**：停止轮询、记录本次进度，下一轮继续，不改用手工全量搜索。
- **服务器核验失败**：定位到具体模块/门禁，修复后再推；无法在本轮解决的，如实报告阻塞与所需证据。
- **审查意见互相冲突**：保留双方证据，提交维护者/法学专家裁断，不擅自合并两种结论。

## 九、与其它技能的分工

| 场景 | 使用 |
|---|---|
| 首次选题、建模、全量核验并开新 PR | [`lean-cn-law-formalize`](../lean-cn-law-formalize/SKILL.md) |
| 只读独立审查他人或自己的 Ready PR | [`lean-cn-law-pr-review`](../lean-cn-law-pr-review/SKILL.md) |
| 收到审查/CI 失败后整改并重新送审 | **本技能** |
| 不知道先做什么 | [`lean-cn-law-start`](../lean-cn-law-start/SKILL.md) |

> 交付后对贡献者本人的价值回执按 [`contributor-feedback-loop.md`](../lean-cn-law-start/contributor-feedback-loop.md) 处理；回执只发给对话中的贡献者，不写入代码注释、commit message、PR 正文或评审结论。