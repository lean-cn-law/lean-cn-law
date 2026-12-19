## 外国国家豁免法管辖豁免及其例外（第3条至第12条）

《中华人民共和国外国国家豁免法》 · cn_02_052 · 2023-09-01 通过（主席令第五号系公布令号，非条号依据） · 2024-01-01 施行 · 核对 2026-12-18

模块 `CnLaw.Semantics.Constitutional.ForeignStateImmunity.JurisdictionalImmunity` · 命名空间 `CnLaw.Semantics.Constitutional.ForeignStateImmunity.JurisdictionalImmunity`

| 条款 | 条件与边界 | 证明 |
| --- | --- | --- |
| 3 | 管辖豁免为一般原则，「本法另有规定的除外」为外部事实：无例外时豁免确立，落入例外时不成立，未核定例外时豁免未定，不推定为已丧失。 | `generalImmunity_no_exception`, `generalImmunity_boundary` |
| 4 | 明示接受管辖五种方式（国际条约、书面协议、向法院提交书面文件、通过外交渠道提交书面文件、其他明示方式）并列析取，任一确立即不享有管辖豁免；第（五）项为开放兜底，以单一外部事实表示，不编码为封闭枚举。 | `expressAcceptance_established_iff`, `expressAcceptance_boundary` |
| 5 | 四种视为接受管辖情形（原告起诉、就实体问题答辩或反诉、第三人参加诉讼、因同一法律关系或事实被反诉）析取。第2款挽救规则：有第（二）项情形但答辩前不知可主张豁免事实的，不转化为不享豁免（返回未定，留待法院认定），不静默抹去第2款。 | `impliedAcceptance_item2_saved`, `impliedAcceptance_item2_no_save`, `impliedAcceptance_established_iff` |
| 6 | 三种不视为接受情形（仅为主张豁免而应诉答辩、代表出庭作证、同意适用中国法律）析取，与第5条并列独立判断。同为答辩须区分「就实体问题」（第5条）与「仅为主张豁免」（第6条），术语按条限定、不抽象为单一全局谓词，也不相互抵消。 | `notAcceptance_established_iff`, `notAcceptance_all_negated` |
| 7 | 商业活动例外须同时满足：行为系非行使主权权力的商业活动，且在境内发生或域外发生但在境内产生直接影响；主权权力行为不落入本例外。地域要素为析取，商业活动定义与地域要素为合取；未定按强克莱尼语义传播，不预判性质与目的的认定。 | `commercialActivity_sovereign_not_exception`, `commercialActivity_in_china_no_save`, `commercialActivity_direct_effect`, `commercialActivity_undetermined_nonSovereign` |
| 8 | 劳动或劳务合同全部或部分在境内履行的，就该合同诉讼不享有豁免；落入主权职能、豁免人员、国籍无常居所或另有协议等除外时不落入本例外。镜像引文在「（三）……国籍，」处截断，第（三）项完整内容与第（四）项另有协议据镜像结构化字段与外交部官网全文保留为外部事实，未虚构引文字句。 | `employmentContract_no_exclusion`, `employmentContract_any_exclusion`, `employmentContract_outside_china` |
| 9 | 外国国家在境内行为造成人身伤害、死亡或动产不动产损失的赔偿诉讼，不享有管辖豁免；前提不成立时本条不适用，返回未定，不编码为结论否定。 | `tortCompensationException_status` |
| 10 | 三类财产事项诉讼（境内不动产权益义务、赠与遗赠继承或无人继承权益义务、信托破产清算中权益义务）并列析取，任一确立即不享有豁免。 | `propertyMatters_established_iff`, `propertyMatters_boundary` |
| 11 | 两类知识产权事项诉讼（确定受我国法律保护的知识产权归属及相关权益、在境内侵害此类知识产权及相关权益）并列析取。 | `ipRights_established_iff` |
| 12 | 仲裁司法审查例外：「提交仲裁」（书面协议与国际投资条约等书面同意，析取）与「需要法院审查的事项」（含第（四）项开放兜底）为合取，两者均确立才不享有豁免，任一否定则不落入本例外。仲裁裁决实体是非不在本模型管辖。 | `arbitrationReview_established_iff`, `arbitrationReview_treaty_consent`, `arbitrationReview_no_review_matter`, `arbitrationReview_undetermined_review` |

所引原文逐字核对仓库固定镜像逐条规范层（CnLawNational.N/Constitutional/S052）与外交部官网全文，全法 23 条。第3条一般原则、第4至12条各项管辖豁免例外均独立建模；第13条以下司法强制措施豁免由既有 `state-property-immunity` 专题覆盖（merged PR #1822），本专题不与之重复。事实未定时按强克莱尼三值语义传播，未定只在可能影响结果时污染结果。信源状态：法大大睿契 MCP 实测订阅到期，改用官方原文与仓库镜像双向核对。待法学复核：第5条第2款挽救成立的合理时间与证明责任、第7条「直接影响」与性质目的的法院裁量、第8条镜像引文截断与官方全文的差异登记、第12条「其他法定审查事项」的兜底边界。
