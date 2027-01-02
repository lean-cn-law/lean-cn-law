# 公共体育场地设施开放办法、优惠与补助：体育法第84条

[English](../../en/topics/administrative/sports-public-venue-opening.md) · [Lean 模型](../../../CnLaw/Semantics/Administrative/Sports/PublicVenueOpening.lean) · [映射分片](../../mapping/administrative/sports-public-venue-opening.md)

《体育法》第84条规定：公共体育场地设施管理单位应当公开向社会开放的办法，并对未成年人、老年人、残疾人等实行优惠。免费和低收费开放的体育场地设施，按照有关规定享受补助。

## 法源与范围

- 《中华人民共和国体育法》（cn_04_025，2022-06-24 修订，2023-01-01 施行）。
- 与既有 `Sports` 模块不重复。
- 未纳入：开放办法、优惠对象与补助的具体认定。

## 模型核到的边界

- **第84条**：公开向社会开放的办法 ∧ 对未成年人、老年人、残疾人等实行优惠 ∧ 免费和低收费开放设施按照有关规定享受补助。

## 算例与边界

- 三要件合取：任一要件否定 → 否定；无任何要件被明确否定而有未定 → 未定；全部成立 → 成立。

## 待法学复核的问题

1. **“公开向社会开放的办法”**：公开形式与内容。
2. **“优惠”**：优惠幅度与凭证。

## 范围与验证

- 模型证明的是第84条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Administrative.Sports.PublicVenueOpening`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 模型给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`），二者合起来穷尽三值。
- `python scripts/semantic_mutation_check.py --file CnLaw.Semantics.Administrative.Sports.PublicVenueOpening.lean --check-downstream`：生成 12 个候选（12 有效、0 无效），拦截 12/12，存活 0 个。
- 公开定理的 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
