# 反家庭暴力法总则（第1–6条）：章批次

[English](../../en/topics/social/domestic-violence-general-provisions.md) · [Lean 模型](../../../CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean) · [映射分片](../../mapping/social/domestic-violence-general-provisions.md)

《反家庭暴力法》第一章总则按章合批覆盖第1至6条，共15个模型，包括立法目的、家庭暴力定义、家庭成员互助与共同责任、禁止任何形式家暴、政府机构职责、经费保障、工作原则及宣传教育职责。

## 法源与范围

- 《中华人民共和国反家庭暴力法》（cn_06_023，2015-12-27 通过，2016-03-01 施行）。
- 与既有 `DomesticViolence.*`、`FamilyViolence.*`、`ProtectionOrders.*` 及在途第8–12条 PR 不重复；本批覆盖 6 条、15 个模型。
- 未纳入：第7–38条；其中第8–12条已有在途 PR，其余第19、22、27、29、32、35–38条留待后续批次。

## 模型核到的边界

- **第1条**：四项立法目的全部成立方成立。
- **第2条**：家庭成员之间、列举及类似方式、身体精神等侵害三要件；要件不全视为未触发。
- **第3条**：家庭成员互助互爱和睦及义务；国家、社会、家庭共同责任；禁止任何形式家暴。
- **第4条**：县级以上政府妇儿工作机构职责；列举主体依法做好工作；各级政府必要经费保障。
- **第5条**：预防为主与教育矫治惩处相结合；尊重受害人真实意愿与保护隐私；特定群体且遭受家暴时给予特殊保护。
- **第6条**：国家宣传教育；工会共青团妇联残联各自范围组织；媒体宣传；学校幼儿园教育。

## 算例与边界

- 合取模型各项全部成立时成立；任一项否定时否定；任一项未定时未定。
- 条件模型在主体或触发事实否定时视为未触发（成立），主体成立而义务未履行时否定，事实未定时未定。第5条第3款须同时满足特定群体身份与遭受家暴事实，任一项否定或未定时不得认定已触发。

## 待法学复核的问题

1. **第2条“等方式”**：家庭暴力侵害方式与身体精神侵害的外延。
2. **第3条第2款共同责任**：国家、社会、家庭之间责任分工。
3. **第4条机构职责**：妇儿工作机构及有关部门的具体职权边界。
4. **第5条第3款特定群体**：特殊保护措施与认定标准。

## 范围与验证

- 模型证明的是第1–6条所写条件在给定事实输入下的逻辑后果；要件与事实的认定由外部核定，不代替个案裁判。
- `lake build CnLaw.Semantics.Social.DomesticViolence.GeneralProvisions`：通过。
- `python scripts/check_semantics_conformance.py --base origin/main`：本模块 0 项架构问题。
- 15 个模型均给出 `.established` 与 `.negated` 双充要刻画（`*_negated_iff`）。
- `python scripts/semantic_mutation_check.py --file CnLaw/Semantics/Social/DomesticViolence/GeneralProvisions.lean --check-downstream`：生成 24 个候选（24 有效、0 无效），拦截 24/24，存活 0 个。
- 公开定理 `#print axioms` 仅使用 `propext`、`Classical.choice`、`Quot.sound`。
