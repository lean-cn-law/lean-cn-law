## 宪法第67、89、124条：职权归属、授权凭据和主任任期

本批采用1982年12月4日通过、2018年3月11日修正的宪法文本。2018年修正案第52条新增监察委员会一节，并调整法院条款编号。[宪法全文](https://www.cac.gov.cn/2018-03/22/c_1122572643.htm) · [修正案](https://www.cac.gov.cn/2018-03/11/c_1122521245.htm)

| 条项 | 可复用声明 | 调用者须另核的事实 |
| --- | --- | --- |
| 第67条第1、4项 | `holdsArt67Function_iff` 核对行使机关；`statutoryInterpretation_iff` 区分解释法律与解释宪法、监督宪法实施。 | 具体文件的程序、施行日期与法律效力。 |
| 第89条第18项 | `assessArt89Grant` 按决定编号、授予者、受领者和请求机关核验并保留内核理由；`art89AdjustmentEvidence` 接受内核针对特定事项、地域和日期核定的调整或暂停结果，核对授予机关与国务院身份。`art89OtherPower_established_iff` 刻画正面证据条件。 | 输入的授权决定和适用事实须有依据；缺证时保留待定。可用其他经核定的授权路径提供证据。 |
| 第124条 | `amendmentDateBoundary`、`courtRenumbering` 核对两版首款地址；`nationalTerm_iff`、`localTerm_iff` 将主任每届任期与本级人大届期相联。国家主任另受连续两届上限约束。 | 任职记录、连续届数、人大任期及具体监察措施的法源。通过本条任期条件只说明符合这一项条件。 |

公开模块为 `CnLaw.Semantics.Constitutional.Constitution.InstitutionalPowers` 和 `CnLaw.Semantics.Constitutional.Constitution.SupervisionCommissions`。抽取对照单独运行 `lake build CnLawNormVerify.ConstitutionSemantics CnLawNormVerify.SupervisionCommissionHistory`。
