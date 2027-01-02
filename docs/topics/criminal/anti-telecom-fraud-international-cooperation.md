# 国际执法司法合作与跨境诈骗打击：反电信网络诈骗法第37条

[English](../../en/topics/criminal/anti-telecom-fraud-international-cooperation.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/InternationalCooperation.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-international-cooperation.md)

《反电信网络诈骗法》第37条规定：国务院公安部门等会同外交部门加强国际执法司法合作，与有关国家、地区、国际组织建立有效合作机制，通过开展国际警务合作等方式，提升在信息交流、调查取证、侦查抓捕、追赃挽损等方面的合作水平，有效打击遏制跨境电信网络诈骗活动。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：国际执法司法合作、合作机制、国际警务合作等认定。

## 模型核到的边界

- **第37条**：五要件合取（部门协同、国际合作、机制建设、合作水平提升、打击跨境诈骗）。

## 算例与边界

- 五要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“国际执法司法合作”**：范围与形式。
2. **“有效合作机制”**：标准。
3. **“跨境电信网络诈骗活动”**：认定。

## 范围与验证

- 模型证明的是第37条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.InternationalCooperation.lean --check-downstream`：生成 18 个候选（18 有效、0 无效），拦截 18/18，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
