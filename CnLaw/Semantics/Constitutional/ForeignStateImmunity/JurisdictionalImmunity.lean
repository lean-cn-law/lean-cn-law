import CnLaw.Kernel.LegalModel.Attributes
import CnLaw.Kernel.Organization

/-!
# 《中华人民共和国外国国家豁免法》第3条至第12条 · 管辖豁免及其例外

2023-09-01 第十四届全国人大常委会第五次会议通过，2024-01-01 施行，
全法 23 条。原文逐字核对仓库固定镜像的逐条规范层
（CnLawNational.N.Constitutional.S052）与外交部官网全文，双向一致。

本专题只核十处：第3条管辖豁免一般原则及「本法另有规定的除外」；
第4条明示接受管辖的五种方式；第5条四种视为接受管辖情形与第2款
答辩前不知豁免事实的挽救；第6条三种不视为接受情形；第7条商业
活动例外（地域内或域外直接影响）与商业活动定义；第8条劳动合同
例外及其除外；第9条侵权赔偿例外；第10条财产事项例外；第11条
知识产权例外；第12条仲裁裁决司法审查例外。第13条以下司法强制
措施豁免由既有 state-property-immunity 专题覆盖，不在本模型内。

事实未定时按强克莱尼三值语义传播：析取任一确立即确立、合取任一
否定即否定，未定只在可能影响结果时污染结果。条文只对特定主体或
对象给出结论的，前提是明示入参，前提不成立时返回未定（本条不适用），
不编码为结论否定。「视为接受」与「不视为接受」并列建模、不相互抵消：
第5条与第6条是两套独立判断，各自在映射文档注明适用条件，不抽象为
单一全局谓词。开放列举（第4条「其他明示方式」、第12条「法律规定的
其他事项」）以单一外部事实表示是否已认定落入，不编码为封闭枚举。
第8条镜像引文在「（三）……国籍，」处截断，本模型对除外情形只按
镜像引文可见内容建模，并以外部事实保留其余除外与官方全文披露的
差异，绝不虚构镜像中不存在的引文字句。
-/

namespace CnLaw.Semantics.Constitutional.ForeignStateImmunity.JurisdictionalImmunity
open CnLaw CnLaw.Organization

/-- 第3条管辖豁免一般原则：外国国家及其财产在我国法院享有管辖
豁免，本法另有规定的除外。「另有规定」是外部事实：被否定（无
例外）时豁免确立，被确立（落入本法例外）时豁免不成立，未定时
豁免未定。不把「未核定是否落入例外」当作豁免已被否定。 -/
@[legal_model] def generalImmunity :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 3, "1"⟩,
        "外国国家及其财产在中华人民共和国的法院享有管辖豁免，本法另有规定的除外。"⟩
     methods := [.literal]
     conclusion := "外国国家及其财产在我国法院享有管辖豁免；本法另有规定（例外成立）时该豁免不成立。"
     scopeNote := "只核第3条一般原则及「本法另有规定的除外」；具体例外由第4至12条等规定，是否落入例外为外部事实；未核定是否落入例外时豁免未定，不推定为已丧失。"
     externalFacts := ["是否已认定落入本法规定的管辖豁免例外"] },
   fun statutoryException => statutoryException.not⟩

theorem generalImmunity_no_exception (a : FactStatus) :
    generalImmunity.expected a = a.not := by
  cases a <;> rfl

theorem generalImmunity_boundary :
    generalImmunity.expected .negated = .established ∧
      generalImmunity.expected .established = .negated ∧
        generalImmunity.expected .undetermined = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第4条明示接受管辖：外国国家通过国际条约、书面协议、向法院
提交书面文件、通过外交渠道提交书面文件或者其他明示方式之一接受
管辖的，就该事项不享有管辖豁免。五种方式为并列析取，任一确立
即不享有豁免；「其他明示方式」为开放兜底，以单一外部事实表示
是否已认定存在，不枚举无限方式。 -/
@[legal_model] def expressAcceptance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 4, "1"⟩,
        "外国国家通过下列方式之一明示就特定事项或者案件接受中华人民共和国的法院管辖的，对于就该事项或者案件提起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免：（一）国际条约；（二）书面协议；（三）向处理案件的中华人民共和国的法院提交书面文件；（四）通过外交渠道等方式向中华人民共和国提交书面文件；（五）其他明示接受中华人民共和国的法院管辖的方式。"⟩
     methods := [.literal]
     conclusion := "外国国家以条约、书面协议、向法院提交书面文件、外交渠道书面文件或其它明示方式之一接受管辖的，就该事项不享有管辖豁免。"
     scopeNote := "只核第4条明示接受管辖的五种方式及其法律效果；第（五）项为开放兜底，具体其它方式由外部认定；是否构成明示接受须依书面证据核定。"
     externalFacts := ["是否依国际条约明示接受", "是否依书面协议明示接受", "是否向法院提交书面文件明示接受", "是否通过外交渠道提交书面文件明示接受", "是否存在其他明示接受方式"] },
   fun treaty writtenAgreement courtFiling diplomaticFiling otherExpress =>
     (((treaty.or writtenAgreement).or courtFiling).or diplomaticFiling).or otherExpress⟩

theorem expressAcceptance_established_iff (a b c d e : FactStatus) :
    expressAcceptance.expected a b c d e = .established ↔
      a = .established ∨ b = .established ∨ c = .established ∨
        d = .established ∨ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

theorem expressAcceptance_boundary :
    expressAcceptance.expected .negated .negated .negated .negated
      .negated = .negated ∧
      expressAcceptance.expected .negated .negated .negated .negated
      .established = .established ∧
      expressAcceptance.expected .undetermined .negated .negated .negated
      .negated = .undetermined := by
  exact ⟨rfl, rfl, rfl⟩

/-- 第5条视为接受管辖：作为原告起诉、作为被告就实体问题答辩或
提出反诉、作为第三人参加诉讼、因同一法律关系或事实被反诉，四种
情形之一视为接受管辖。第2款挽救规则：有第（二）项情形但能证明
答辩前不可能知道有可主张豁免事实的，可在合理时间内主张豁免；
本模型将第（二）项拆为「答辩或反诉」与「答辩前不知豁免事实」两个
入参，不知事实时第（二）项不转化为不享豁免（返回未定，留待法院
认定挽救是否成立），不静默抹去第2款。 -/
@[legal_model] def impliedAcceptance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 5, "1"⟩,
        "外国国家有下列情形之一的，视为就特定事项或者案件接受中华人民共和国的法院管辖：（一）作为原告向中华人民共和国的法院提起诉讼；（二）作为被告参加中华人民共和国的法院受理的诉讼，并就案件实体问题答辩或者提出反诉；（三）作为第三人参加中华人民共和国的法院受理的诉讼；（四）在中华人民共和国的法院作为原告提起诉讼或者作为第三人提出诉讼请求时，由于与该起诉或者该诉讼请求相同的法律关系或者事实被提起反诉。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_02_052", "2024-01-01", 5, "2"⟩,
       "外国国家有前款第二项规定的情形，但能够证明其作出上述答辩之前不可能知道有可主张豁免的事实的，可以在知道或者应当知道该事实后的合理时间内主张管辖豁免。"⟩,
       .relatedProvision, "第2款为第（二）项的挽救规则，答辩前不知豁免事实时可主张豁免，故第（二）项单独不决定豁免丧失。"⟩]
     conclusion := "作为原告起诉、就实体问题答辩或反诉、作为第三人参加诉讼、因同一法律关系或事实被反诉，视为接受管辖；答辩前不知可主张豁免事实的，第（二）项不转化为不享豁免。"
     scopeNote := "只核第5条四种视为接受情形与第2款挽救规则；挽救是否成立（合理时间、证明责任）由法院认定，本模型在不知事实时返回未定，不预判；「就实体问题」答辩才属第（二）项，纯主张豁免的应诉依第6条另判。"
     externalFacts := ["是否作为原告起诉", "是否作为被告就实体问题答辩或提出反诉", "是否答辩前不可能知道有可主张豁免的事实（第2款挽救）", "是否作为第三人参加诉讼", "是否因同一法律关系或事实被反诉"] },
   fun asPlaintiff answeredOnMerits unawareBeforeAnswer asThirdParty relatedCounterclaim =>
     let item2 : FactStatus := answeredOnMerits.and unawareBeforeAnswer.not
     ((asPlaintiff.or item2).or asThirdParty).or relatedCounterclaim⟩

theorem impliedAcceptance_item2_saved :
    impliedAcceptance.expected .negated .established .established .negated
      .negated = .negated := by
  decide

theorem impliedAcceptance_item2_no_save :
    impliedAcceptance.expected .negated .established .negated .negated
      .negated = .established := by
  decide

theorem impliedAcceptance_established_iff (a b c d e : FactStatus) :
    impliedAcceptance.expected a b c d e = .established ↔
      a = .established ∨
      (b = .established ∧ c = .negated) ∨
      d = .established ∨ e = .established := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> decide

/-- 第6条不视为接受管辖：仅为主张豁免而应诉答辩、代表出庭作证、
同意适用中国法律，三种情形不视为接受管辖。这是与第5条并列的独立
判断（术语相对性）：同为「答辩」，第5条要求「就实体问题答辩」，
第6条「仅为主张豁免而应诉答辩」不构成接受，二者不相互抵消。 -/
@[legal_model] def notAcceptance :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 6, "1"⟩,
        "外国国家有下列情形之一的，不视为接受中华人民共和国的法院管辖：（一）仅为主张豁免而应诉答辩；（二）外国国家的代表在中华人民共和国的法院出庭作证；（三）同意在特定事项或者案件中适用中华人民共和国的法律。"⟩
     methods := [.literal]
     conclusion := "仅为主张豁免而应诉答辩、代表出庭作证、同意适用中国法律，三种情形不视为接受我国法院管辖。"
     scopeNote := "只核第6条三种不视为接受情形；与第5条视为接受并列判断，同为答辩须区分「就实体问题」与「仅为主张豁免」；本模型不将不视为接受编码为管辖豁免必然成立，豁免最终依第3条与各项例外综合判断。"
     externalFacts := ["是否仅为主张豁免而应诉答辩", "是否外国国家代表出庭作证", "是否同意在特定事项或案件中适用中国法律"] },
   fun immunityOnlyAnswer testify consentChineseLaw =>
     (immunityOnlyAnswer.or testify).or consentChineseLaw⟩

theorem notAcceptance_established_iff (a b c : FactStatus) :
    notAcceptance.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem notAcceptance_all_negated :
    notAcceptance.expected .negated .negated .negated = .negated := by
  decide

/-- 第7条商业活动例外：外国国家与其他国家组织或个人进行的商业
活动，在我国领域内发生，或虽在领域外但在我国领域内产生直接影响的，
就该商业活动引起的诉讼不享有管辖豁免。地域要素为「领域内发生」
或「域外但境内直接影响」的析取。第2款「非行使主权权力」为商业
活动的定义要素，主权权力行为不属商业活动。 -/
@[legal_model] def commercialActivityException :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 7, "1"⟩,
        "外国国家与包括中华人民共和国在内的其他国家的组织或者个人进行的商业活动，在中华人民共和国领域内发生，或者虽然发生在中华人民共和国领域外但在中华人民共和国领域内产生直接影响的，对于该商业活动引起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免。"⟩
     methods := [.literal]
     supporting := [⟨⟨⟨.registered "cn_02_052", "2024-01-01", 7, "2"⟩,
       "本法所称商业活动是指非行使主权权力的关于货物或者服务的交易、投资、借贷以及其他商业性质的行为。中华人民共和国的法院在认定一项行为是否属于商业活动时，应当综合考虑该行为的性质和目的。"⟩,
       .relatedProvision, "第2款界定商业活动为非行使主权权力的行为，主权权力行为不落入本例外。"⟩]
     conclusion := "商业活动在我国领域内发生，或域外发生但在境内产生直接影响的，就该活动引起的诉讼不享有管辖豁免；行使主权权力的行为不属商业活动。"
     scopeNote := "只核第7条商业活动例外的地域要素与商业活动定义；「性质与目的」的综合认定、「直接影响」的判断属法院裁量，为外部事实；本模型不预判某行为是否商业活动，仅按已核定入参传播。"
     externalFacts := ["所核行为是否为非行使主权权力的商业活动", "商业活动是否在中华人民共和国领域内发生", "商业活动虽在领域外发生但是否在境内产生直接影响"] },
   fun commercialInChina directEffectInChina nonSovereign =>
     match nonSovereign with
     | .established => commercialInChina.or directEffectInChina
     | .negated => .negated
     | .undetermined =>
       match commercialInChina.or directEffectInChina with
       | .negated => .negated
       | _ => .undetermined⟩

theorem commercialActivity_sovereign_not_exception :
    commercialActivityException.expected .established .established
      .negated = .negated := by
  decide

theorem commercialActivity_in_china_no_save :
    commercialActivityException.expected .established .negated
      .established = .established := by
  decide

theorem commercialActivity_direct_effect :
    commercialActivityException.expected .negated .established
      .established = .established := by
  decide

theorem commercialActivity_undetermined_nonSovereign :
    commercialActivityException.expected .established .negated
      .undetermined = .undetermined := by
  decide

/-- 第8条劳动合同例外：外国国家为获得个人劳动或劳务签订的合同
全部或部分在我国领域内履行的，就该合同引起的诉讼不享有管辖豁免；
但为履行主权权力特定职能、提供者为外交领事等享有豁免人员、
提供者起诉时具该国国籍且境内无常居所、或另有协议的，属除外。
镜像引文在「（三）……国籍，」处截断，本模型按镜像可见的三项除外
及结构化字段所载第（三）项完整内容建模，不虚构引文字句。 -/
@[legal_model] def employmentContractException :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus →
      FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 8, "1"⟩,
        "外国国家为获得个人提供的劳动或者劳务而签订的合同全部或者部分在中华人民共和国领域内履行的，对于因该合同引起的诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免，但有下列情形之一的除外：（一）获得个人提供的劳动或者劳务是为了履行该外国国家行使主权权力的特定职能；（二）提供劳动或者劳务的个人是外交代表、领事官员、享有豁免的国际组织驻华代表机构工作人员或者其他享有相关豁免的人员；（三）提供劳动或者劳务的个人在提起诉讼时具有该外国国家的国籍，"⟩
     methods := [.literal]
     conclusion := "劳动或劳务合同全部或部分在我国领域内履行的，就该合同诉讼不享有管辖豁免；落入主权职能、豁免人员、国籍无常居所或另有协议等除外情形的，不落入本例外。"
     scopeNote := "只核第8条劳动合同例外及其除外；镜像引文在「（三）……国籍，」处截断，第（三）项完整内容与第（四）项另有协议据镜像结构化字段与外交部官网全文保留为外部事实；合同是否境内履行、是否落入除外均为外部事实，本模型不预判。"
     externalFacts := ["劳动或劳务合同是否全部或部分在我国领域内履行", "获得劳动或劳务是否为履行主权权力特定职能", "提供者是否为外交领事等享有豁免人员", "提供者起诉时是否具有该国国籍且境内无常居所", "该外国国家与我国是否另有协议"] },
   fun performedInChina sovereignFunction privilegedProvider nationalWithoutResidence
       separateAgreement =>
     match performedInChina with
     | .established =>
       let anyExclusion := (((sovereignFunction.or privilegedProvider).or
         nationalWithoutResidence).or separateAgreement)
       anyExclusion.not
     | _ => .undetermined⟩

theorem employmentContract_no_exclusion :
    employmentContractException.expected .established .negated .negated
      .negated .negated = .established := by
  decide

theorem employmentContract_any_exclusion :
    employmentContractException.expected .established .established .negated
      .negated .negated = .negated ∧
      employmentContractException.expected .established .negated .negated
      .established .negated = .negated := by
  exact ⟨rfl, rfl⟩

theorem employmentContract_outside_china :
    employmentContractException.expected .negated .negated .negated
      .negated .negated = .undetermined := by
  decide

/-- 第9条人身伤害与财产损害例外：外国国家在我国领域内的相关行为
造成人身伤害、死亡或者动产、不动产损失引起的赔偿诉讼，不享有管辖
豁免。损害发生在境内为本条前提，前提不成立时本条不适用返回未定。 -/
@[legal_model] def tortCompensationException :
    LegalModel (FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 9, "1"⟩,
        "对于外国国家在中华人民共和国领域内的相关行为造成人身伤害、死亡或者造成动产、不动产损失引起的赔偿诉讼，该外国国家在中华人民共和国的法院不享有管辖豁免。"⟩
     methods := [.literal]
     conclusion := "外国国家在境内行为造成人身伤害、死亡或动产不动产损失的赔偿诉讼，不享有管辖豁免。"
     scopeNote := "只核第9条侵权赔偿例外；行为是否在境内、是否造成所列损害、诉讼是否为赔偿诉讼均为外部事实；域外行为或其他诉讼类型不在本模型内。"
     externalFacts := ["引起诉讼的行为是否发生在中华人民共和国领域内并造成人身伤害、死亡或动产不动产损失"] },
   fun inChinaDamage => inChinaDamage⟩

theorem tortCompensationException_status (a : FactStatus) :
    tortCompensationException.expected a = a := by
  cases a <;> rfl

/-- 第10条财产事项例外：对境内不动产权益、赠与遗赠继承及无人继承
权益、信托破产清算中涉及该外国国家的权益义务三类诉讼，不享有管辖
豁免。三类为并列析取，任一确立即不享有豁免。 -/
@[legal_model] def propertyMattersException :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 10, "1"⟩,
        "对于下列财产事项的诉讼，外国国家在中华人民共和国的法院不享有管辖豁免：（一）该外国国家对位于中华人民共和国领域内的不动产的任何权益或者义务；（二）该外国国家对动产、不动产的赠与、遗赠、继承或者因无人继承而产生的任何权益或者义务；（三）在管理信托财产、破产财产或者进行法人、非法人组织清算时涉及该外国国家的权益或者义务。"⟩
     methods := [.literal]
     conclusion := "境内不动产权益、赠与遗赠继承或无人继承权益、信托破产清算权益义务三类财产事项诉讼，不享有管辖豁免。"
     scopeNote := "只核第10条三类财产事项例外；具体权益义务归属与诉讼标的是否落入三类为外部事实；本模型不预判财产所在地或继承事实。"
     externalFacts := ["是否属境内不动产权益义务诉讼", "是否属赠与遗赠继承或无人继承权益义务诉讼", "是否属信托破产清算中涉及该外国国家的权益义务诉讼"] },
   fun realEstate giftInheritance trustBankruptcy =>
     (realEstate.or giftInheritance).or trustBankruptcy⟩

theorem propertyMatters_established_iff (a b c : FactStatus) :
    propertyMattersException.expected a b c = .established ↔
      a = .established ∨ b = .established ∨ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem propertyMatters_boundary :
    propertyMattersException.expected .negated .negated .negated = .negated ∧
      propertyMattersException.expected .undetermined .negated .established
        = .established := by
  exact ⟨rfl, rfl⟩

/-- 第11条知识产权例外：确定外国国家受我国法律保护的知识产权归属
及相关权益、外国国家在境内侵害受我国法律保护的知识产权及相关权益
两类诉讼，不享有管辖豁免。两类为并列析取。 -/
@[legal_model] def ipRightsException :
    LegalModel (FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 11, "1"⟩,
        "对于下列知识产权事项的诉讼，外国国家在中华人民共和国的法院不享有管辖豁免：（一）确定该外国国家受中华人民共和国法律保护的知识产权归属及相关权益；（二）该外国国家在中华人民共和国领域内侵害受中华人民共和国法律保护的知识产权及相关权益。"⟩
     methods := [.literal]
     conclusion := "确定受我国法律保护的知识产权归属及相关权益、在境内侵害此类知识产权及相关权益两类诉讼，不享有管辖豁免。"
     scopeNote := "只核第11条两类知识产权事项例外；知识产权是否受我国法律保护、侵害是否在境内均为外部事实；本模型不预判权属或侵权成立与否。"
     externalFacts := ["是否属确定受我国法律保护的知识产权归属及相关权益诉讼", "是否属在境内侵害受我国法律保护的知识产权及相关权益诉讼"] },
   fun ownership infringement => ownership.or infringement⟩

theorem ipRights_established_iff (a b : FactStatus) :
    ipRightsException.expected a b = .established ↔
      a = .established ∨ b = .established := by
  cases a <;> cases b <;> decide

/-- 第12条仲裁司法审查例外：商业活动争议依书面协议提交仲裁，或
外国国家通过国际投资条约等书面形式同意将投资争端提交仲裁的，对
需要法院审查的仲裁协议效力、裁决承认执行、裁决撤销及法律规定的
其他审查事项，不享有管辖豁免。提交仲裁（书面协议或投资条约书面
同意，析取）与「需要法院审查的事项」（含「其他」开放兜底）为合取
关系；两者均需确立才不享有豁免，任一否定则不落入本例外。 -/
@[legal_model] def arbitrationReviewException :
    LegalModel (FactStatus → FactStatus → FactStatus → FactStatus) :=
  ⟨{ source := ⟨⟨.registered "cn_02_052", "2024-01-01", 12, "1"⟩,
        "外国国家与包括中华人民共和国在内的其他国家的组织或者个人之间的商业活动产生的争议，根据书面协议被提交仲裁的，或者外国国家通过国际投资条约等书面形式同意将其与包括中华人民共和国在内的其他国家的组织或者个人产生的投资争端提交仲裁的，对于需要法院审查的下列事项，该外国国家在中华人民共和国的法院不享有管辖豁免：（一）仲裁协议的效力；（二）仲裁裁决的承认和执行；（三）仲裁裁决的撤销；（四）法律规定的其他由中华人民共和国的法院对仲裁进行审查的事项。"⟩
     methods := [.literal]
     conclusion := "依书面协议或国际投资条约书面同意将争议提交仲裁的，对仲裁协议效力、裁决承认执行、裁决撤销及其他法定司法审查事项，不享有管辖豁免。"
     scopeNote := "只核第12条仲裁司法审查例外；提交仲裁的书面依据与是否属需要法院审查的事项为外部事实；第（四）项为开放兜底，以单一外部事实表示；仲裁裁决实体是非本案管辖，本模型不预判裁决效力或执行结果。"
     externalFacts := ["争议是否依书面协议提交仲裁", "外国国家是否通过国际投资条约等书面形式同意提交仲裁", "事项是否属需要法院审查的仲裁协议效力、裁决承认执行、撤销或其他法定事项"] },
   fun writtenArbitrationAgreement investmentTreatyConsent courtReviewMatter =>
     (writtenArbitrationAgreement.or investmentTreatyConsent).and courtReviewMatter⟩

theorem arbitrationReview_established_iff (a b c : FactStatus) :
    arbitrationReviewException.expected a b c = .established ↔
      (a = .established ∨ b = .established) ∧ c = .established := by
  cases a <;> cases b <;> cases c <;> decide

theorem arbitrationReview_treaty_consent :
    arbitrationReviewException.expected .negated .established
      .established = .established := by
  decide

theorem arbitrationReview_no_review_matter :
    arbitrationReviewException.expected .established .negated
      .negated = .negated := by
  decide

theorem arbitrationReview_undetermined_review :
    arbitrationReviewException.expected .established .negated
      .undetermined = .undetermined := by
  decide

end CnLaw.Semantics.Constitutional.ForeignStateImmunity.JurisdictionalImmunity
