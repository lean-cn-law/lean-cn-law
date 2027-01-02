# 涉外继承的财产分流、遗嘱方式与效力：涉外民事关系法律适用法第19、20、31—35条

[English](../../en/topics/procedural/foreign-succession.md) · [Lean 模型](../../../CnLaw/Semantics/Procedural/ForeignRelated/Succession.lean) · [映射分片](../../mapping/procedural/foreign-succession.md)

《中华人民共和国涉外民事关系法律适用法》（cn_03_022，2010-10-28 通过，2011-04-01 施行）第19、20、31–35条规定自然人国籍与经常居所地连接点、法定继承、遗嘱方式与效力、遗产管理及无人继承遗产归属的选法规则。对应模块 `CnLaw.Semantics.ForeignSuccession`。

## 法源与范围

- 《中华人民共和国涉外民事关系法律适用法》（cn_03_022，2011-04-01 施行）。
- 本页随覆盖补登记新增，模型代码未改动。
- 未纳入：遗嘱实质效力、遗产份额、个案最终选法及司法解释适用。

## 模型核到的边界

- **第19、20条**：国籍国法与经常居所地法的连接点选择；待查与认定不明分开，现居所不能证明在某国籍国确有经常居所。
- **第31、34、35条**：法定继承动产/不动产分别选法；遗产管理用所在地；无人继承遗产归属用死亡时所在地。
- **第32、33条**：遗嘱效力候选为两个时点的经常居所地法与国籍国法；遗嘱方式另可依行为地法。
- **方式评估**：任一项符合即成立；尚无符合项且有未决项待核；全部不符合才未命中。

## 待法学复核的问题

1. **“经常居所地”**：认定标准与多重经常居所。
2. **“最密切联系的国籍国”**：判断方法与举证。
3. **遗嘱方式与效力的区分**：行为地法与效力候选的界限。

## 范围与验证

- 本次 PR 仅将已有模块的定理登记到覆盖分片 `data/semantic_coverage/foreign-succession.json`，使该法未登记条文由 8 条减少至 2 条（第1、52条）。
- `python scripts/semantic_coverage.py --uncovered-articles --law-id cn_03_022 --json`：未登记条文仅余第 1、52 条。
- `python scripts/verify_all.py --stage topic --base origin/main`：通过。
- `python scripts/verify_all.py --stage checks --base origin/main`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：无新增或修改的 Semantics 模块。
