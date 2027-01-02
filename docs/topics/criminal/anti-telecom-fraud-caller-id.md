# 主叫号码传送、线路出租与国际通信出入口规范：反电信网络诈骗法第13条

[English](../../en/topics/criminal/anti-telecom-fraud-caller-id.md) · [Lean 模型](../../../CnLaw/Semantics/Criminal/AntiTelecomFraud/CallerId.lean) · [映射分片](../../mapping/criminal/anti-telecom-fraud-caller-id.md)

《反电信网络诈骗法》第13条规定：电信业务经营者应当规范真实主叫号码传送和电信线路出租，对改号电话进行封堵拦截和溯源核查。电信业务经营者应当严格规范国际通信业务出入口局主叫号码传送，真实、准确向用户提示来电号码所属国家或者地区，对网内和网间虚假主叫、不规范主叫进行识别、拦截。

## 法源与范围

- [《中华人民共和国反电信网络诈骗法》](https://hunca.miit.gov.cn/zwgk/zcwj/flfg/art/2025/art_df01b37cd979448d8c025ceeb9373920.html)（cn_08_004，2022-09-02 通过，2022-12-01 施行）。
- 与既有 `AntiTelecomFraud` 模块不重复。
- 未纳入：“真实主叫号码传送”“电信线路出租”“改号电话”“国际通信业务出入口局”“虚假主叫、不规范主叫”的认定。

## 模型核到的边界

- **第13条第一款**：电信业务经营者 ∧ 规范主叫传送和线路出租 ∧ 封堵拦截和溯源核查改号电话。
- **第13条第二款**：电信业务经营者 ∧ 严格规范国际出入口主叫传送 ∧ 真实准确提示国家/地区 ∧ 识别拦截虚假和不规范主叫。

## 算例与边界

- 三要件、四要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“改号电话”**：认定。
2. **“国际通信业务出入口局”**：范围。
3. **“不规范主叫”**：标准。

## 范围与验证

- 模型证明的是第13条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 每个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Criminal.AntiTelecomFraud.CallerId.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
