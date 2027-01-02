# 广播电视报刊出版及互联网信息服务提供者广泛宣传：英雄烈士保护法第19条

[English](../../en/topics/constitutional/heroes-martyrs-media-publicity.md) · [Lean 模型](../../../CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean) · [映射分片](../../mapping/constitutional/heroes-martyrs-media-publicity.md)

《英雄烈士保护法》第19条规定媒体及互联网信息服务提供者通过播放刊登作品、公益广告、专栏等方式广泛宣传。

## 法源与范围

- 《中华人民共和国英雄烈士保护法》（cn_02_045，2018-04-27 通过，2018-05-01 施行）。
- 与既有 `HeroesMartyrs` 模块不重复。
- 未纳入：宣传方式及广泛宣传的具体认定。

## 模型核到的边界

- **第19条**：通过所述方式 ∧ 广泛宣传英雄烈士事迹和精神。

## 算例与边界

- 两要件全部成立时成立；任一否定时否定；其余要件成立而部分未定时未定。

## 待法学复核的问题

1. **“广泛宣传”**：宣传程度与考核标准。
2. **“等方式”**：开放式列举。

## 范围与验证

- 模型证明的是第19条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Constitutional.HeroesMartyrs.MediaPublicity`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Constitutional/HeroesMartyrs/MediaPublicity.lean --check-downstream`：生成 6 个候选（6 有效、0 无效），拦截 6/6，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
