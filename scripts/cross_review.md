# 多份公开初审意见交接

`cross_review.py` 接收 [review_exchange 导出的同批问题](../docs/review/README.md)和逐人逐题的公开初审标注。本地生成每题一行的 `results.jsonl` 和保留全部结构化标注的 `replay.json`。以原有 `review_exchange.py import` 生成试点页面可导入的待核备料。

## 用一条真实导出题回放

从仓库根目录在 PowerShell 运行以下命令。每次回放使用新目录。示例中的两份意见只是测试输入，用于触发分歧分支。

```powershell
$demo = 'build/cross-review-demo'
python scripts/review_exchange.py export --focus 劳动合同法 --kind premises --limit 1 -o "$demo/questions.jsonl"
@'
import json
from pathlib import Path
import sys

folder = Path(sys.argv[1])
question = json.loads((folder / "questions.jsonl").read_text(encoding="utf-8"))
common = dict(id=question["id"], key=question["key"], round=1, model="demo",
              prompt_version="example-v1", premises=[], arguments=[], counterexamples=[],
              objections=[], open_questions=[], sources=[])
rows = [
    dict(common, participant="a", role="source", model_snapshot="unknown",
         assessment="yes", reason="Simulated label A for replay."),
    dict(common, participant="b", role="counterexample", assessment="no",
         reason="Simulated label B for replay.", counterexamples=["Simulated counterexample."],
         objections=["Simulated objection."], open_questions=["Simulated open question."]),
]
with (folder / "annotations.jsonl").open("x", encoding="utf-8", newline="\n") as out:
    for row in rows:
        out.write(json.dumps(row, ensure_ascii=False) + "\n")
'@ | python - "$demo"
python scripts/cross_review.py "$demo/questions.jsonl" "$demo/annotations.jsonl" --participant a --participant b --round 1 -o "$demo/handoff"
python scripts/review_exchange.py import "$demo/questions.jsonl" "$demo/handoff/results.jsonl" --tool "交叉审查（自报）" -o "$demo/notes.json"
```

汇总结果为 `unknown`。在 `notes.json` 中可查看两份备料以及反例、异议和待核问题，人工字段应为 `choice=""`、`reason=""` 和 `finished=false`。`--tool` 以示例中的值运行，可复现汇总时执行的单题备料长度校验。

## 标注与汇总

- 输入使用 UTF-8 JSONL，每位匿名参与者对每道题提交一行。用重复的 `--participant` 声明完整名单，至少两位。标识使用小写 ASCII 字母、数字、下划线和连字符，以字母或数字开头。同题每个标识限一份。按名单顺序展示，各题沿用原导出顺序。
- 从原题复制 `id` 和 `key`。每行填写 `participant`、`role`、整数 `round`、`model`、`prompt_version`，并可填写 `model_snapshot`。模型可写提供方及实际模型 ID，快照未知可省略或填 `null`、`"unknown"`。把提示模板版本填入 `prompt_version`，如 `source-v1`。角色填公开的分工，同批 `round` 须与命令一致，默认 1。
- 从题目的 `choices` 选择 `assessment`，在 `reason` 写简明理由。用字符串列表提交可公开的 `premises`（适用前提）、`arguments`（可核对论据）、`counterexamples`（反例）、`objections`（异议）、`open_questions`（待核问题）和 `sources`（公开来源）。无内容填空列表。来源尽量写明规范全称、版本、条款和官方定位。名单缺项、同题重复参与、版本键不符、重复 JSON 字段和格式外字段均会报错。
- 判断不同、有反例、明确异议、未决问题、有意见选择 `unknown` 或缺公开来源时，汇总取 `unknown`。选择相同、均列出来源且没有上述待核事项时，汇总展示共同选择供复核。脚本按结构字段判断，法源效力、真伪、适用性及自由文本里未显式填报的分歧由人工核对。
- 备料将角色、理由和各列表中的换行显示为 `⏎`，让文字留在原归属行内。`replay.json` 保留原始字符串和换行。
- 汇总命令对照导出的问题编号、版本键和选项。原 `review_exchange.py import` 最终对照当前仓库核查完整题包及可用状态。原入口限制为单题备料 10,000 个 UTF-16 单元，整份导入文件最多 5 MB。过长请与提交者核对并缩短公开备料，批次过大可重新导出较小批次。工具不会截断意见。

## 回放与使用边界

保存原始两个输入、对应版本的仓库和 `replay.json`。回放记录包含格式版本、Python 版本、轮次、名单顺序、导入工具标签、两份原始输入和汇总 JSONL 的 SHA-256，以及按原输入顺序保留的标注。以相同参数写入另一个新目录可对比产物。摘要用于检查文件内容是否一致。参与者、角色、模型、快照和提示版本均为自报，摘要不提供签名、身份或独立性证明。

输入限可公开的材料及简明理由。避免私密案情、真实身份或账号、受限内容、完整私有提示和隐藏推理。首批工具只交接已完成的标注，由参与者自行分工，复核者在试点页面逐题决定是否采纳。公开台账沿用现有人工复核流程。
