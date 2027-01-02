## 《行政强制法》第 18 条第（九）项与第 24 条第 1 款：当事人不到场时的交付死锁（`CnLaw/Semantics/Administrative/Enforcement/SeizureDelivery.lean`）

语料依据（`lexifina/china-law@8cfb75cf`，全国骨架 `cn_04_057`，2012-01-01 施行）：

- 第 18 条第（四）项：「通知当事人到场」；
- 第 18 条第（八）项：「现场笔录由当事人和行政执法人员签名或者盖章，当事人拒绝的，在笔录中予以注明」；
- 第 18 条第（九）项：「当事人不到场的，邀请见证人到场，由见证人和行政执法人员在现场笔录上签名或者盖章」；
- 第 24 条第 1 款：「应当履行本法第十八条规定的程序，制作并**当场交付**查封、扣押决定书和清单」；
- 第 24 条第 3 款：「查封、扣押清单一式二份，由当事人和行政机关分别保存」。

第 18 条第（九）项明文预设当事人可以不到场；第 24 条第 1、3 款却把交付对象写作当事人、并要求当事人保存一份清单。
本模块只核验这一处衔接，不判断个案应否查封、见证人资格、笔录记载真伪，也不涉及第 25 条期限与第 28 条解除。

| 法定条款项 / 核验目的 | Lean 4 建模符号 | 核心证明定理 |
|---|---|---|
| 第 18 条第（四）（七）（八）（九）项：到场时核对当事人签名或拒绝注明；不到场时核对见证人到场并签名，两分支互斥 | `Attendance`, `attendances`, `attendancesMapping`, `Scene`, `art18Compliant` | `art18_absent_witness`, `art18_present_signed_or_noted` |
| 第 24 条第 1、3 款字面读法：交付对象为当事人，故以当事人到场受领为前提；清单一式二份各执一份 | `literalComplete`, `literalModel` | `absent_literal_deadlock`, `no_absent_literal_completion` |
| 体系读法：第 24 条第 1 款要求「履行本法第十八条规定的程序」，故交付随第（九）项缺席程序调整，见证人受领或留置、当事人份额由行政机关留存 | `systematicComplete`, `systematicModel`, `witnessScene` | `witness_scene_completes` |
| 字面读法并非空真：当事人到场时存在同时满足第 18 条与第 24 条字面读法的现场 | `literalComplete` | `literal_satisfiable_when_present` |
| 两读法在同一适用域（当事人不到场且第 18 条合规）给出相反结果；当事人到场时一致 | `DisagreeOn`, `literalComplete`, `systematicComplete` | `readings_disagree_on_absence`, `readings_agree_when_present` |
| 候选修法：受领人不限于当事人并允许行政机关留存当事人份额后，缺席场景可完成 | `systematicComplete` | `patch_removes_deadlock` |
| 两项并列解释候选（字面、体系）均标记 `unverified`，不进入现行规则集 | `literalCandidate`, `systematicCandidate`, `deliveryCandidatesModel` | `candidates_pending` |

**为什么不是「送达规则兜底」**：本法第 38 条只对**行政强制执行**的催告书、执行决定书写明「直接送达，拒绝接收或无法直接送达的依照民事诉讼法送达」；
第 24 条写的是「当场交付」，且第 31 条对冻结决定书另用「三日内向当事人交付」的表述，可见立法者对「当场」与「期限内」作了区分。
本法文本内没有为查封、扣押决定书另设替代送达或留置规则。

**建模边界**：`Scene` 中的 `deliveredToParty` 只记录「受领人是否为当事人本人」这一事实，`copiesToParty`/`copiesToAgency` 只记录双方各自保存的份数；
「见证人受领」「留置」不是原文用语，只在 `systematicModel` 的 `conclusion` 与 `scopeNote` 中作为体系解释候选说明，不冒充现行规则。
`literalModel` 把「交付当事人」显式假设为需当事人到场受领，该假设写在 `assumptions` 中，供复核者检验。
本模块不认定该现象属于 `legislativeDefect`、`interpretiveGap` 还是 `constructiveLeave`，留交法学复核。

## 查重与覆盖说明

- 统一缺陷账本中 `7f8dabcd0186` 与 `924d7395c5c3` 是同一条线索的两份机器描述（《行政强制法》第 18、24 条，均为 `has_lean_proof: false`），
  本模块即对该线索的首次形式化，不重复既有证明。
- `CnLaw/Semantics/Administrative/Enforcement/` 既有三个模块分别覆盖第 19、20 条（紧急当场实施）、第 39、40 条（中止执行）与第 50–52、69 条（代履行），
  与第 18、24 条的现场交付程序不重叠。
- 账本中 `2735073bec5c`（第 65 条第（二）项「致使转移」）属另一争点，本模块不涉及。
- 既有 `CnLaw/Semantics/Administrative/AdministrativePenalty/*` 覆盖《行政处罚法》，本模块覆盖《行政强制法》，法源不同。

## 复验

```sh
lake env lean CnLaw/Semantics/Administrative/Enforcement/SeizureDelivery.lean
python scripts/semantic_coverage.py --law-id cn_04_057
python scripts/verify_all.py --stage topic
python scripts/check_semantics_conformance.py --base <base>
```
